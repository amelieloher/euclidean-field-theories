module

public import YMFlow.M2.Proofs.Polynomials.Lattice
public import YMFlow.M2.Proofs.Polynomials.Consts
public import YMFlow.Lib.Series.Series03

/-!
# Polynomials, helper: the premises of l.hsequation for local polynomials (Step 1, 09:264)

x.polybridge `FeLoc`: `F_e ≤ C(1+ρ)^d e^{-ν' r_e} ‖f‖_{loc}`, `r_e` the distance of `e` from the anchors. With
`ρ = 2(log β)^{2D+7}`, `(1+ρ)^d ≤ 3^d (log β)^{(2D+7)d} ≤ K(ε')β^{ε'}`, and the sum of `e^{-ν' r_e}` over the links is at
most `3·4·ptSum ν'` (at most three anchors). For the links with `|e - o'| > (log β)^5` and anchors within `b(log β)^4` of
`o'`, `r_e ≥ (log β)^5/2`, and `(log β)^k e^{-ν'(log β)^5/4} ≤ K(v) β^{-v}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ}

theorem sum_filter_free_le {b : ℕ} {L : ℕ+} (p : FreeT b L → Prop) [DecidablePred p] (g : Link (Torus L) → ℝ)
    (hg : ∀ e, 0 ≤ g e) : ∑ e ∈ Finset.univ.filter p, g e.1 ≤ ∑ e, g e :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hg e.1).trans (YMFlow.Lib.Series.sum_free_le g hg)

/-- `(1 + 2L^{2D+7})^d ≤ 3^d L^{(2D+7)d}` for `L ≥ 1`. -/
theorem one_add_rho_pow_le {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (d : ℕ) :
    (1 + 2 * L ^ (2 * D + 7)) ^ d ≤ 3 ^ d * L ^ ((2 * D + 7) * d) := by
  have h1 : 1 ≤ L ^ (2 * D + 7) := Real.one_le_rpow hL (by linarith)
  rw [Real.rpow_mul_natCast (by linarith), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) d

/-- **The two premises of l.hsequation for a local polynomial** (`w = 0`). -/
theorem fe_poly (hPB : M2.PolyBridge.Stmt N) (b : ℕ) {ν c₀ C₀ : ℝ} (d : ℕ) (hν : 0 < ν) (hc₀ : 0 < c₀)
    {M : ℝ} (hM : 0 ≤ M) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (Cf Cfar : ℝ → ℝ) (A₁ : ℝ), ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
      (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
      (Yset : Finset (Pt (Torus Lf))) (o' : Pt (Torus Lf)) (β : ℝ),
      (Lf : ℕ) = b * Lc → CovPSDT N Γ → (∀ e e', Γ e e' = Γ e' e) →
      (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) →
      (∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) → P.DegLE d →
      polyLocNorm (posAllT b Lc Lf) Yset ν P ≤ ENNReal.ofReal M → Yset.Nonempty → Yset.card ≤ 3 →
      (∀ y ∈ Yset, (pdist y o' : ℝ) ≤ b * Real.log β ^ 4) → A₁ ≤ β →
      (∀ ε' : ℝ, 0 < ε' → ∑ e : FreeT b Lf,
          FeSup b Γ J (PolyBridge.polyFn P d) (2 * Real.log β ^ (2 * D + 7)) e.1 ≤
            ENNReal.ofReal (Cf ε' * β ^ (-0 + ε'))) ∧
      (∀ v : ℝ, ∑ e ∈ Finset.univ.filter (fun e : FreeT b Lf => Real.log β ^ 5 < (pdist e.1.1 o' : ℝ)),
          FeSup b Γ J (PolyBridge.polyFn P d) (2 * Real.log β ^ (2 * D + 7)) e.1 ≤
            ENNReal.ofReal (Cfar v * β ^ (-v))) := by
  obtain ⟨ν', C, hν', hC, hFe⟩ := hPB.2.2.2.2.2.2.2.2 b ν c₀ C₀ d hν hc₀
  set a : ℝ := (2 * D + 7) * d with ha_def
  have ha : 0 ≤ a := by positivity
  set k : ℕ := Nat.ceil a
  have hlog := fun (ε' : ℝ) (h : 0 < ε') => YMFlow.Lib.Misc.log_rpow_le ha h
  have hcub := fun (v : ℝ) => cubic_exp_le (a := ν' / 4) (w := max v 0) (by positivity) (le_max_right _ _) k
  set Kf : ℝ → ℝ := fun ε' => if h : 0 < ε' then Classical.choose (hlog ε' h) else 0
  set Kfar : ℝ → ℝ := fun v => Classical.choose (hcub v)
  set P3 : ℝ := 3 * (4 * YMFlow.Lib.LatticeSym.ptSum ν')
  set P3' : ℝ := 3 * (4 * YMFlow.Lib.LatticeSym.ptSum (ν' / 2))
  refine ⟨fun ε' => C * M * P3 * 3 ^ d * Kf ε', fun v => C * M * P3' * 3 ^ d * Kfar v,
    Real.exp (max 1 (2 * b)), fun Lc Lf Γ J P Yset o' β h hS hsym hΓ hJ hP hPn hY hY3 hYo hβ => ?_⟩
  have hβ1 : 1 ≤ β := (Real.one_le_exp (by positivity)).trans hβ
  have hβ0 : 0 < β := by linarith
  have hLb : max 1 (2 * (b : ℝ)) ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
  have hL1 : 1 ≤ Real.log β := (le_max_left _ _).trans hLb
  have hL0 : 0 ≤ Real.log β := by linarith
  have hρ0 : 0 ≤ 2 * Real.log β ^ (2 * D + 7) := by positivity
  set X : Link (Torus Lf) → ℝ := fun e =>
    C * (3 ^ d * Real.log β ^ a) * Real.exp (-(ν' * (posDistTo Yset e.1 : ℝ))) * M with hX
  have hX0 : ∀ e, 0 ≤ X e := fun e => by positivity
  have hFeX : ∀ e : FreeT b Lf, FeSup b Γ J (PolyBridge.polyFn P d) (2 * Real.log β ^ (2 * D + 7)) e.1 ≤
      ENNReal.ofReal (X e.1) := by
    intro e
    refine (hFe Lc Lf Γ J P Yset h hS hsym hΓ hJ hP _ hρ0 e.1 e.2).trans ?_
    simp only [hX]
    rw [ENNReal.ofReal_mul (p := C * (3 ^ d * Real.log β ^ a) * Real.exp (-(ν' * (posDistTo Yset e.1.1 : ℝ))))
      (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hPn
    have := one_add_rho_pow_le hL1 hD d
    have hC0 := hC.le
    gcongr
  have hcard : (Yset.card : ℝ) ≤ 3 := by exact_mod_cast hY3
  have hsumE : ∀ κ : ℝ, 0 < κ → ∑ e : Link (Torus Lf), Real.exp (-(κ * (posDistTo Yset e.1 : ℝ))) ≤
      3 * (4 * YMFlow.Lib.LatticeSym.ptSum κ) := fun κ hκ => by
    have hp : 0 ≤ 4 * YMFlow.Lib.LatticeSym.ptSum κ :=
      (Finset.sum_nonneg (fun y _ => (Real.exp_pos _).le)).trans
        (YMFlow.Lib.LatticeSym.sum_link_le Lf hκ (0 : Pt (Torus Lf)))
    exact (sum_exp_posDistTo_le hY hκ).trans (mul_le_mul_of_nonneg_right hcard hp)
  refine ⟨fun ε' hε' => ?_, fun v => ?_⟩
  · have hK := Classical.choose_spec (hlog ε' hε')
    have hKf : Kf ε' = Classical.choose (hlog ε' hε') := by simp only [Kf, dif_pos hε']
    refine (Finset.sum_le_sum fun e _ => hFeX e).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hX0 e.1]
    refine ENNReal.ofReal_le_ofReal ((YMFlow.Lib.Series.sum_free_le X hX0).trans ?_)
    have hs : ∑ e, X e = C * (3 ^ d * Real.log β ^ a) * M *
        ∑ e : Link (Torus Lf), Real.exp (-(ν' * (posDistTo Yset e.1 : ℝ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by simp only [hX]; ring
    beta_reduce
    rw [hs, hKf, neg_zero, zero_add]
    have h1 := hK.2 β hβ1
    have h2 := hsumE ν' hν'
    have hP3 : 0 ≤ P3 := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans h2
    calc C * (3 ^ d * Real.log β ^ a) * M * ∑ e : Link (Torus Lf), Real.exp (-(ν' * (posDistTo Yset e.1 : ℝ)))
        ≤ C * (3 ^ d * (Classical.choose (hlog ε' hε') * β ^ ε')) * M * P3 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (by positivity)) hC.le) hM) h2
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
          have := hK.1
          positivity
      _ = _ := by ring
  · have hK := Classical.choose_spec (hcub v)
    have hfar : ∀ e ∈ Finset.univ.filter (fun e : FreeT b Lf => Real.log β ^ 5 < (pdist e.1.1 o' : ℝ)),
        X e.1 ≤ C * (3 ^ d * Real.log β ^ a) * M * Real.exp (-(ν' / 4 * Real.log β ^ 5)) *
          Real.exp (-(ν' / 2 * (posDistTo Yset e.1.1 : ℝ))) := by
      intro e he
      have he' := (Finset.mem_filter.1 he).2
      obtain ⟨y, hy, hyd⟩ := exists_posDistTo hY e.1.1
      have ht := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps e.1.1 y o'
      have ht' : (pdist e.1.1 o' : ℝ) ≤ (pdist e.1.1 y : ℝ) + (pdist y o' : ℝ) := by exact_mod_cast ht
      have hyo := hYo y hy
      have hb4 : (b : ℝ) * Real.log β ^ 4 ≤ Real.log β ^ 5 / 2 := by
        have : (2 * b : ℝ) ≤ Real.log β := (le_max_right _ _).trans hLb
        have h4 : 0 ≤ Real.log β ^ 4 := by positivity
        nlinarith
      have hr : Real.log β ^ 5 / 2 ≤ (posDistTo Yset e.1.1 : ℝ) := by rw [hyd]; linarith
      have hexp : Real.exp (-(ν' * (posDistTo Yset e.1.1 : ℝ))) ≤
          Real.exp (-(ν' / 4 * Real.log β ^ 5)) * Real.exp (-(ν' / 2 * (posDistTo Yset e.1.1 : ℝ))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      simp only [hX]
      have hC0 := hC.le
      calc C * (3 ^ d * Real.log β ^ a) * Real.exp (-(ν' * (posDistTo Yset e.1.1 : ℝ))) * M
          ≤ C * (3 ^ d * Real.log β ^ a) * (Real.exp (-(ν' / 4 * Real.log β ^ 5)) *
              Real.exp (-(ν' / 2 * (posDistTo Yset e.1.1 : ℝ)))) * M := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun e _ => hFeX e).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hX0 e.1]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum hfar).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_filter_free_le _ (fun e => Real.exp (-(ν' / 2 *
      (posDistTo Yset e.1 : ℝ)))) fun e => (Real.exp_pos _).le) (by positivity)).trans ?_
    have h2 := hsumE (ν' / 2) (by positivity)
    have hP3 : 0 ≤ P3' := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans h2
    -- `L^a e^{-ν'L^5/4} ≤ L^k e^{-ν'L³/4} ≤ K e^{-max(v,0)L} ≤ K β^{-v}`
    have hLa : Real.log β ^ a ≤ Real.log β ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil a)
    have hL53 : Real.log β ^ 3 ≤ Real.log β ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
    have hE : Real.exp (-(ν' / 4 * Real.log β ^ 5)) ≤ Real.exp (-(ν' / 4 * Real.log β ^ 3)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hcubL := hK.2 (Real.log β) hL1
    have hv : Real.exp (-(max v 0 * Real.log β)) ≤ β ^ (-v) := by
      rw [Real.rpow_def_of_pos hβ0]
      exact Real.exp_le_exp.2 (by nlinarith [le_max_left v 0])
    have hmain : Real.log β ^ a * Real.exp (-(ν' / 4 * Real.log β ^ 5)) ≤ Kfar v * β ^ (-v) := by
      calc Real.log β ^ a * Real.exp (-(ν' / 4 * Real.log β ^ 5))
          ≤ Real.log β ^ k * Real.exp (-(ν' / 4 * Real.log β ^ 3)) :=
            mul_le_mul hLa hE (Real.exp_pos _).le (by positivity)
        _ ≤ Kfar v * Real.exp (-(max v 0 * Real.log β)) := hcubL
        _ ≤ Kfar v * β ^ (-v) := mul_le_mul_of_nonneg_left hv hK.1
    have hC0 := hC.le
    calc C * (3 ^ d * Real.log β ^ a) * M * Real.exp (-(ν' / 4 * Real.log β ^ 5)) *
          ∑ e : Link (Torus Lf), Real.exp (-(ν' / 2 * (posDistTo Yset e.1 : ℝ)))
        ≤ C * 3 ^ d * M * (Real.log β ^ a * Real.exp (-(ν' / 4 * Real.log β ^ 5))) * P3' := by
          have : C * (3 ^ d * Real.log β ^ a) * M * Real.exp (-(ν' / 4 * Real.log β ^ 5)) =
              C * 3 ^ d * M * (Real.log β ^ a * Real.exp (-(ν' / 4 * Real.log β ^ 5))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ C * 3 ^ d * M * (Kfar v * β ^ (-v)) * P3' := by gcongr
      _ = _ := by ring

end YMFlow.M2.Proofs.Polynomials
