module

public import SigmaModel.Statements.Del.Refinement
public import SigmaModel.Proofs.Compact.Increment.Closed.CompactEnergyIncrement
public import SigmaModel.Proofs.Stiff.TerminalInput.Increment
public import SigmaModel.Proofs.Del.LocalIncrement.Level
public import SigmaModel.Proofs.Del.LocalIncrement.Pieces

/-!
# `DelLocalIncrement`: the localized quadratic increment (P2:L4476–4480)

The energy of a level is a quadratic form of an exponentially decaying kernel, plus a remainder
and the bond penalty. Both fields are clamped outside a window of width of order `1/h`; this
changes the energy increment by an exponentially small amount (locality of increments), after
which all chords are small and `l.cpt.changes` bounds the remainder by `h^(3/5)`. The quadratic
increment is bounded by Cauchy–Schwarz against the gradient distance of the interpolants, and
the penalties of the changed bonds vanish. No strip estimate is needed.
-/

public section

namespace SigmaModel

open Compact Stiff Del

namespace DelLocalIncrement

/-- The increment of one level of energy under a change of radius `ρ`. -/
private theorem level_increment {C a Bk κ η B rad τ : ℝ} (hC : 1 ≤ C) (ha : 0 < a)
    (hBk : 0 < Bk) (hκ : 0 < κ) (hη : 0 < η) (hB : 0 < B) (hτ : 0 < τ) (s₀ : ℕ) :
    ∃ A τ₁ : ℝ, 0 ≤ A ∧ 0 < τ₁ ∧ τ₁ ≤ τ ∧
    ∀ (h : ℝ) (ρ S N : ℕ) [NeZero N], Scales rad h ρ S → s₀ ≤ S → 2*s₀+4 ≤ ρ →
      2000*(ρ+s₀+1) ≤ N →
      ∀ (U : Config (Site N N) 3 → ℝ) (K : Matrix (Site N N) (Site N N) ℝ),
        IsRegularEnergy τ C a U → IsScalarHessian U K →
        (∀ x y, |K x y| ≤ Bk * Real.exp (-(2*κ)*siteDist x y)) →
        IncrementMatch true τ C η s₀ U U →
      ∀ (o : Site N N) (q q' p p' : Spins N 3),
        q ∈ chart τ → q' ∈ chart τ →
        (∀ x ∉ Compact.ball o ρ, q x = q' x) →
        (∀ x ∈ Compact.ball o (ρ+S+1), p x = q x) →
        (∀ x ∈ Compact.ball o (ρ+S+1), p' x = q' x) →
        (∀ x ∉ Compact.ball o ρ, p x = p' x) →
        (∀ e, chord p e ≤ B * h^(9/10 : ℝ)) → (∀ e, chord p' e ≤ B * h^(9/10 : ℝ)) →
        B * h^(9/10 : ℝ) < τ₁/8 →
        |(U q' - U q) - (spinQuadratic K p' - spinQuadratic K p)| ≤ A * h^(3/5 : ℝ) := by
  obtain ⟨Bc, ηc, τ₀, -, hηc, hτ₀, -, hinc⟩ :=
    CompactEnergyIncrement.proof 3 le_rfl C a Bk κ η (by linarith) ha hBk hκ hη
  obtain ⟨B', hB', hinc⟩ := hinc B hB
  have hC0 : 0 ≤ C := by linarith
  set A₁ := C * (2*rad+3)^2 * (6/η^3) with hA₁
  set A₂ := B' * ((rad+1)^3 + 1/ηc) with hA₂
  refine ⟨max (A₁ + A₂) 0, min τ₀ τ, le_max_right _ _, lt_min hτ₀ hτ, min_le_right _ _, ?_⟩
  intro h ρ S N _ sc hsS hsρ hN U K hreg hscal hK hmatch o q q' p p' hq hq' hag hp hp' hpp
    hcp hcp' hsmall
  have hτ₁0 : 0 < min τ₀ τ := lt_min hτ₀ hτ
  have hsub : chart (n := 3) (R := N) (min τ₀ τ) ⊆ chart τ :=
    fun s hs e => (hs e).trans_le (min_le_right _ _)
  have hchart (s : Spins N 3) (hs : ∀ e, chord s e ≤ B * h^(9/10 : ℝ)) :
      s ∈ chart (min τ₀ τ/8) ∧ s ∈ chart τ := by
    refine ⟨fun e => (hs e).trans_lt hsmall, fun e => (hs e).trans_lt (hsmall.trans_le ?_)⟩
    linarith only [min_le_right τ₀ τ, hτ₁0]
  have hpc := hchart p hcp
  have hpc' := hchart p' hcp'
  have hloc : |(U q' - U q) - (U p' - U p)| ≤ A₁ * h^(3/5 : ℝ) := by
    have h1 := TerminalHistoryInput.incrementMatch_identity (U := U) (U' := U) hmatch
      (Compact.ball o ρ) (s := S) hsS (q₀ := q) (q₁ := q') (v₀ := p) (v₁ := p')
      hq hq' hpc.2 hpc'.2 hag hpp
      (fun x hx => (hp x (mem_ball_mono (neighbourhood_ball_subset o ρ S hx) (by omega))).symm)
      (fun x hx => (hp' x (mem_ball_mono (neighbourhood_ball_subset o ρ S hx) (by omega))).symm)
    exact h1.trans (sc.locality_error o hC0 hη)
  have hrem : |remainder K U p' - remainder K U p| ≤ A₂ * h^(3/5 : ℝ) := by
    have hreg₁ : IsRegularEnergy (min τ₀ τ) C a U := by
      obtain ⟨c1, c2, c3, c4⟩ := hreg
      refine ⟨c1.mono ?_, fun g s hs => c2 g s (hsub hs),
        fun s hs => c3 s (hsub hs), fun s hs s' hs' => c4 s (hsub hs) s' (hsub hs')⟩
      rintro u ⟨h0, hu⟩
      exact ⟨h0, hsub hu⟩
    have hmatch₁ : IncrementMatch true (min τ₀ τ) C η s₀ U U := by
      intro A A' s hs' m hm q₀ q₁ v₀ v₁ c0 c1 c2 c3
      exact hmatch A A' s hs' m hm q₀ q₁ v₀ v₁ (hsub c0) (hsub c1) (hsub c2) (hsub c3)
    have hK' (x y : Site N N) : |K x y| ≤ Bk * Real.exp (-2 * κ * siteDist x y) :=
      (hK x y).trans_eq (by ring_nf)
    have h3l (y : Site N N) (hy : y ∉ Compact.ball o (3*ρ)) : p y = p' y :=
      hpp y fun h => hy (mem_ball_mono h (by omega))
    have h1 := (hinc (min τ₀ τ) hτ₁0 (min_le_left _ _) s₀ N U K hreg₁ hscal hK' hmatch₁ ρ
      sc.two_le_ρ hN o p p' hpc.1 hpc'.1 h3l).2 hsρ (h^(9/10 : ℝ))
      (Real.rpow_nonneg sc.pos.le _) (fun e _ _ => ⟨hcp e, hcp' e⟩)
    exact h1.trans (sc.remainder_error hB'.le hηc)
  have he : (U q' - U q) - (spinQuadratic K p' - spinQuadratic K p) =
      ((U q' - U q) - (U p' - U p)) + (remainder K U p' - remainder K U p) := by
    unfold remainder
    ring
  have h35 : 0 ≤ h^(3/5 : ℝ) := Real.rpow_nonneg sc.pos.le _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hloc hrem).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) h35

/-- The smallness conditions on the spacing. -/
private theorem spacing {B e : ℝ} (hB : 0 < B) (he : 0 < e) (s₀ : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      h ≤ 1/10 ∧ 2*(s₀:ℝ)+4 ≤ 1/h ∧ B * h^(9/10 : ℝ) ≤ e := by
  set ε := e/B with hε
  have hε0 : 0 < ε := div_pos he hB
  refine ⟨min (1/10) (min (ε^2) (1/(2*(s₀:ℝ)+4))),
    lt_min (by norm_num) (lt_min (pow_pos hε0 2) (by positivity)), fun h hh hhh => ?_⟩
  have h10 : h ≤ 1/10 := hhh.trans (min_le_left _ _)
  have h1 : h ≤ ε^2 := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : h ≤ 1/(2*(s₀:ℝ)+4) := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨h10, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ hh, mul_comm]
    exact h2
  · have h3 : h^(9/10 : ℝ) ≤ h^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh (h10.trans (by norm_num)) (by norm_num)
    have h4 : h^(1/2 : ℝ) ≤ ε := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left hε0.le]
      exact h1
    refine (mul_le_mul_of_nonneg_left (h3.trans h4) hB.le).trans_eq ?_
    rw [hε]; field_simp

/-- The sizes of the torus and of the windows at these scales. -/
private theorem sizes {rad h : ℝ} {ρ S s₀ N : ℕ} (sc : Scales rad h ρ S)
    (hs₀ : 2*(s₀:ℝ)+4 ≤ 1/h) (hN : 100000*(rad+5)/h < N) :
    2*s₀+4 ≤ ρ ∧ s₀ ≤ S ∧ 2000*(ρ+s₀+1) ≤ N ∧ 4*(ρ+S+1)+4 ≤ N ∧
      ρ+S+1 ≤ Nat.ceil (100*(rad+10)/h) := by
  have h0s : (0:ℝ) ≤ s₀ := Nat.cast_nonneg _
  have hXside : 100000*(rad/h + 5*(1/h)) < (N:ℝ) := by
    have h1 : 100000*(rad/h + 5*(1/h)) = 100000*(rad+5)/h := by ring
    rw [h1]; exact hN
  have hinv0 := sc.ten_le_inv
  have hrad0 := sc.inv_le
  have hρu := sc.upperρ
  have hSu := sc.upperS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (2*(s₀:ℝ)+4) ≤ ρ := hs₀.trans (hrad0.trans sc.lowerρ)
    exact_mod_cast this
  · have : (s₀:ℝ) ≤ S := by linarith only [sc.lowerS, hs₀, h0s]
    exact_mod_cast this
  · have h2 : (2000:ℝ)*(ρ+s₀+1) ≤ N := by
      linarith only [hXside, hρu, hs₀, hinv0, hrad0, h0s]
    exact_mod_cast h2
  · have h2 : (4:ℝ)*((ρ:ℝ)+S+1)+4 ≤ N := by
      linarith only [hXside, hρu, hSu, hinv0, hrad0]
    exact_mod_cast h2
  · have h1 : (ρ:ℝ)+S+1 ≤ 100*(rad+10)/h := by
      have h4 : 100*(rad+10)/h = 100*(rad/h) + 1000*(1/h) := by ring
      linarith only [h4, hρu, hSu, hinv0, hrad0]
    have h2 : ((ρ+S+1 : ℕ) : ℝ) ≤ Nat.ceil (100*(rad+10)/h) := by
      push_cast
      exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2

end DelLocalIncrement

open DelLocalIncrement in
/-- D2, the localized quadratic increment (P2:L4476–4480). -/
theorem DelLocalIncrement.proof : DelLocalIncrement.Stmt := by
  intro L r hr rad B hrad hB
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hη : 0 < r.η := hr.2.2.2.2.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hδ : 0 < r.t.δ := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB0 : 0 < B := by linarith
  obtain ⟨C, a, Bk, κ, hC, ha, hBk, hκ, hlevel⟩ := level_data r hr
  obtain ⟨A, τ₁, hA, hτ₁, hτle, hinc⟩ :=
    level_increment (rad := rad) hC ha hBk hκ hη hB0 hτ r.s₀
  obtain ⟨A', hA', hquad⟩ := quadratic_le (Bk := Bk) (rad := rad) (B := B) hκ
  obtain ⟨h₀, hh₀, hsp⟩ := spacing hB0
    (lt_min (show 0 < τ₁/16 by positivity) (Real.sqrt_pos.mpr hδ)) r.s₀
  refine ⟨A + A' + 1, h₀, by positivity, hh₀, ?_⟩
  intro H β R hs D hD i h hh hhh hside o q q' hq hq' hag v w hchord hEv hEw
  have hne := (r.schedule H β R).levelNeZero hs false i
  obtain ⟨h10, hinv, hce⟩ := hsp h hh hhh
  obtain ⟨K, hreg, hscal, hsym, hrow, hK, hmatch⟩ := hlevel H β R hs D hD i _ rfl
  have hc0 : 0 ≤ B * h^(9/10 : ℝ) := mul_nonneg hB0.le (Real.rpow_nonneg hh.le _)
  have hcτ : B * h^(9/10 : ℝ) < τ₁/8 := by
    linarith only [hce.trans (min_le_left _ _), hτ₁]
  have hcδ : (B * h^(9/10 : ℝ))^2 ≤ r.t.δ := by
    have h2 := pow_le_pow_left₀ hc0 (hce.trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt hδ.le] at h2
  obtain ⟨ρ, S, sc⟩ : ∃ ρ S : ℕ, Scales rad h ρ S :=
    ⟨Nat.ceil (rad/h), Nat.ceil (1/h), hh, h10, hrad, Nat.le_ceil _,
      (Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)).le, Nat.le_ceil _,
      (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hρ : Nat.ceil (rad/h) ≤ ρ := Nat.ceil_le.mpr sc.lowerρ
  obtain ⟨hsρ, hsS, hR1, hR2, hWwin⟩ := sizes sc hinv hside
  have hag' : ∀ x ∉ Compact.ball o ρ, q x = q' x :=
    fun x hx => hag x fun h => hx (mem_ball_mono h hρ)
  have hbq := fun e he => (hchord e (mem_ball_mono (x := Prod.fst e) he hWwin)).1
  have hbq' := fun e he => (hchord e (mem_ball_mono (x := Prod.fst e) he hWwin)).2
  have hS0 := sc.S_pos
  obtain ⟨p, p', hp, hp', hpp, hcp, hcp'⟩ := exists_clamped o (ρ := ρ) (W := ρ+S+1)
    (by omega) hR2 q q' hag' hc0 hbq hbq'
  have h1 := hinc h ρ S _ sc hsS hsρ hR1 ((D.laws false).U i) K hreg hscal hK hmatch o q q'
    p p' hq hq' hag' hp hp' hpp hcp hcp' hcτ
  have h2 := hquad h ρ S _ sc K hsym hrow hK o q q' p p' hag' hp hp' hpp hEv hEw
  have hpen : r.t.V q' = r.t.V q :=
    penalty_unchanged r.t hδ o (ρ := ρ) (W := ρ+S+1) (by omega) q q' hag' hcδ hbq hbq'
  change |((D.laws false).U i q' + r.t.V q') - ((D.laws false).U i q + r.t.V q)| ≤
    (A + A' + 1) * (Real.sqrt (gradDistanceSq (2*rad+6) (Del.affineField h o q)
      (Del.affineField h o q')) + h^(3/5 : ℝ))
  rw [hpen, add_sub_add_right_eq_sub]
  have h35 : 0 ≤ h^(3/5 : ℝ) := Real.rpow_nonneg hh.le _
  have hsq := Real.sqrt_nonneg
    (gradDistanceSq (2*rad+6) (Del.affineField h o q) (Del.affineField h o q'))
  have h3 := abs_add_le (((D.laws false).U i q' - (D.laws false).U i q) -
    (spinQuadratic K p' - spinQuadratic K p)) (spinQuadratic K p' - spinQuadratic K p)
  rw [sub_add_cancel] at h3
  refine (h3.trans (add_le_add h1 h2)).trans ?_
  nlinarith only [mul_nonneg hA hsq, mul_nonneg hA' h35, h35, hsq]

end SigmaModel
