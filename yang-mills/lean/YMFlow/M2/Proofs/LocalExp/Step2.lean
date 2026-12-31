module

public import YMFlow.M2.Proofs.LocalExp.Step3
public import YMFlow.M2.Proofs.LocalExp.PolyZero
public import YMFlow.M2.Proofs.LocalExp.Obs
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# p.local, Step 2 (12:333-344)

`|E_m[F] - T_0| ≤ Cβ_m^{-q-7/4}`, `T_0 = Σ_{j≤n} s^j E_m[P_{0,j}(B_m)]`. On the good event
`F(U_m) = F(exp(sB_m))` and Taylor's formula at `0` gives the error `C(s(log β_m)^9)^{n+1}`; on its
complement both sides are at most a power of `β_m` and (e.bmoments) applies.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

/-- Taylor's formula for `s ↦ F(exp(sA))` with the polynomials `P_{0,j}` (12:338-340). -/
theorem taylor_P0 {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (n : ℕ) : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (A : Field ℤ (Lie N)) (s M : ℝ), {e | A e ≠ 0}.Finite → 0 ≤ s → (∀ e, ‖A e‖ ≤ M) → s * M ≤ ρ →
        |F (expField (s • A)) - ∑ j ∈ range (n + 1), s ^ j * (P0 F j).eval A| ≤ C * (s * M) ^ (n + 1) := by
  obtain ⟨ρ, hρ, C, h⟩ := YMFlow.Lib.Taylor.taylor_line (chart F X 1) n
    (ContDiffAt.of_le (hCk 1) (by exact_mod_cast le_top))
  refine ⟨ρ, |C|, hρ, abs_nonneg C, fun A s M hA hs hM hsM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((0 : Pt ℤ), 0))
  have hn : ‖fun f : X => s • A f.1‖ ≤ s * M := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun f => ?_
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hM _) hs
  have h1 := h (fun f : X => s • A f.1) (hn.trans hsM)
  have e1 : chart F X 1 (fun f : X => s • A f.1) = F (expField (s • A)) := by
    refine hDep _ _ fun e he => ?_
    have he' : e ∈ X := Finset.mem_coe.1 he
    simp [expMul, expField, extendZero, he']
  have e2 : ∀ j, ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j (chart F X 1) 0 (fun _ => fun f : X => s • A f.1) =
      s ^ j * (P0 F j).eval A := fun j => by
    rw [P0_eval hDep hCk j hA]
    have := (iteratedFDeriv ℝ j (chart F X 1) 0).map_smul_univ (fun _ => s) (fun _ => fun f : X => A f.1)
    rw [prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [show (fun _ : Fin j => fun f : X => s • A f.1) = fun _ => s • fun f : X => A f.1 from rfl, this]
    ring
  rw [e1, sum_congr rfl fun j _ => e2 j] at h1
  refine h1.trans ?_
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity) (abs_nonneg C)

/-- The thresholds of Step 2: for large `β` the cube contains `X` and `(log β)^9 β^{-1/2}` is small. -/
theorem thresholds2 (X : Finset (Link ℤ)) {ρ : ℝ} (hρ : 0 < ρ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β →
    (∀ e ∈ X, InBox ⌈Real.log β ^ 6⌉₊ e) ∧ β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 9 ≤ ρ ∧
      Real.log β ^ 9 < Real.sqrt β := by
  obtain ⟨C, hC, h⟩ := log_pow_le 9 (r := 1 / 4) (by norm_num)
  set R : ℕ := X.sup fun e => pdist e.1 0 with hR
  set ρ' := min ρ (1 / 2) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by norm_num)
  refine ⟨max 1 (max (Real.exp (R + 1)) ((C / ρ') ^ 4)), le_max_left _ _, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hβR : Real.exp (R + 1) ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβC : (C / ρ') ^ 4 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hl : (R : ℝ) + 1 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβR
  have hl1 : 1 ≤ Real.log β := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have h1 : Real.log β ^ 9 ≤ C * β ^ (1 / 4 : ℝ) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) 9).trans (h β hβ1)
  have hq : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβ0 _
  have h2 : C / ρ' ≤ β ^ (1 / 4 : ℝ) := by
    have : ((C / ρ') ^ 4) ^ (1 / 4 : ℝ) ≤ β ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hβC (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have h3 : β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 9 ≤ ρ' := by
    have e : β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 4 : ℝ) * β ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; norm_num
    have hh : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ0 _
    rw [div_le_iff₀ hρ'0] at h2
    calc _ ≤ β ^ (-(1 / 2 : ℝ)) * (C * β ^ (1 / 4 : ℝ)) := by gcongr
      _ ≤ β ^ (-(1 / 2 : ℝ)) * (β ^ (1 / 4 : ℝ) * ρ' * β ^ (1 / 4 : ℝ)) := by gcongr
      _ = ρ' * (β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 4 : ℝ) * β ^ (1 / 4 : ℝ)) := by ring
      _ = ρ' := by rw [e, mul_one]
  refine ⟨fun e he => ?_, h3.trans (min_le_left _ _), ?_⟩
  · by_contra hbox
    have h4 := YMFlow.Lib.LatticeSym.le_pdist_of_not_inBox hbox
    have h5 : pdist e.1 0 ≤ R := Finset.le_sup (f := fun e : Link ℤ => pdist e.1 0) he
    have h6 : (⌈Real.log β ^ 6⌉₊ : ℝ) ≤ R := by exact_mod_cast h4.trans h5
    have h7 := Nat.le_ceil (Real.log β ^ 6)
    linarith [le_self_pow₀ hl1 (show 6 ≠ 0 by norm_num)]
  · have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ0
    have h4 := h3.trans (min_le_right _ _)
    rw [rpow_neg_half hβ0.le, Real.sqrt_inv, inv_mul_le_iff₀ hs] at h4
    linarith

/-- `β^{-q-2} (√β)^{2(q+2)} = 1`, in the form used off the good event. -/
theorem one_le_rpow_mul (q : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    1 ≤ β ^ (-((q : ℝ) + 2)) * (1 + 2 * Real.sqrt β) ^ (2 * (q + 2)) := by
  have hβ0 : 0 < β := by linarith
  have hs := Real.sqrt_nonneg β
  have e : β ^ (-((q : ℝ) + 2)) * Real.sqrt β ^ (2 * (q + 2)) = 1 := by
    rw [pow_mul, Real.sq_sqrt hβ0.le, ← Real.rpow_natCast, ← Real.rpow_add hβ0]
    push_cast; rw [neg_add_cancel, Real.rpow_zero]
  calc (1 : ℝ) = β ^ (-((q : ℝ) + 2)) * Real.sqrt β ^ (2 * (q + 2)) := e.symm
    _ ≤ _ := by gcongr; linarith

/-- The size of the integrand of Step 2 off the good event. -/
theorem off_event {n : ℕ} {p : ℕ → ℝ} {f s B C₀ x : ℝ} (hf : |f| ≤ B) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : 0 ≤ x) (hp : ∀ j ≤ n, |p j| ≤ C₀ * (1 + x) ^ n) :
    |f - ∑ j ∈ range (n + 1), s ^ j * p j| ≤ (B + (n + 1) * C₀) * (1 + x) ^ n := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hf
  have h1 : |∑ j ∈ range (n + 1), s ^ j * p j| ≤ (n + 1) * (C₀ * (1 + x) ^ n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
      (le_of_eq (by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; rfl)))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs hs1)).trans
      (hp j (by simpa [Nat.lt_succ_iff] using hj))
  have h2 : B ≤ B * (1 + x) ^ n := le_mul_of_one_le_right hB (one_le_pow₀ (by linarith))
  refine (abs_sub _ _).trans ?_
  nlinarith

/-- `E_m[F] - T_0` as the expectation of one function. -/
theorem step2_eq {K : Construction N ε} {n : ℕ} (Fd : PertFlow K n) (H : HaarChart N) {c₁ : ℝ}
    (hc₁ : LogRadius N c₁) {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) (Fl : Flow K) (m : ℕ) (h : Fl.Def m) :
    expM Fl m h F - Tsum H Fd F Fl c₁ X₀ m 0 h =
      ∫ U, (torusObs (Fl.side m) F U - ∑ j ∈ range (n + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ j *
        (P0 F j).eval (Bfield (Fl.βs m) c₁ X₀ (cubeRadius Fl m) U)) ∂(Fl.law m h) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hint := (prob_integrable hN hc₁ F X hDep hCk Fl m h).2
  have hintP : ∀ j ∈ range (n + 1), Integrable (fun U => (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ j *
      (P0 F j).eval (Bfield (Fl.βs m) c₁ X₀ (cubeRadius Fl m) U)) (Fl.law m h) := fun j _ =>
    (EB_integrable Fl hc₁ hX₀ m m h (P0_good F X hDep hCk j)).const_mul _
  rw [integral_sub hint (integrable_finsetSum _ hintP), integral_finsetSum _ hintP]
  simp only [integral_const_mul]
  rfl

theorem on_num {Ct A E x : ℝ} {n D : ℕ} (h : Ct ≤ A) (hA : 0 ≤ A) (hE : 0 ≤ E) (hx : 0 ≤ x)
    (hD : n + 1 ≤ D) : Ct * (E * x ^ (n + 1)) ≤ A * E * (1 + x) ^ D := by
  have h3 : x ^ (n + 1) ≤ (1 + x) ^ D :=
    (pow_le_pow_left₀ hx (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hD)
  calc Ct * (E * x ^ (n + 1)) ≤ A * (E * (1 + x) ^ D) := by gcongr
    _ = _ := by ring

theorem off_num {b A E y : ℝ} {n r : ℕ} (h : b ≤ A) (hA : 0 ≤ A) (hy : 0 ≤ y)
    (hE : 1 ≤ E * (1 + y) ^ r) : b * (1 + y) ^ n ≤ A * E * (1 + y) ^ (n + r) := by
  calc _ ≤ A * (1 + y) ^ n * 1 := by rw [mul_one]; gcongr
    _ ≤ A * (1 + y) ^ n * (E * (1 + y) ^ r) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **Step 2** (12:333-344). -/
theorem step2 (K : Construction N ε) (q n : ℕ) (hn : n = 2 * q + 3) (Fd : PertFlow K n) (H : HaarChart N)
    {c₁ : ℝ} (hc₁ : LogRadius N c₁) (hTl : Tail.Stmt N ε K) (hTG : TreeGauge.Stmt N) {F : Field ℤ (SU N) → ℝ}
    {X : Finset (Link ℤ)} (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hinv : GaugeInv F) {ν C₀ : ℝ} (hν : 0 < ν)
    (hP : PBound K H Fd F ν C₀) : ∃ A₂ B₀ : ℝ, 0 ≤ A₂ ∧ ∀ X₀ : Lie N, ‖X₀‖ = 1 →
      ∀ (Fl : Flow K) (m : ℕ) (h : Fl.Def m), B₀ ≤ Fl.βs m →
        |expM Fl m h F - Tsum H Fd F Fl c₁ X₀ m 0 h| ≤ A₂ * Fl.βs m ^ (-((q : ℝ) + 7 / 4)) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨B, hB⟩ := exists_bound hN hc₁ F X hDep hCk
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  obtain ⟨ρ, Ct, hρ, hCt, hT⟩ := taylor_P0 hDep hCk n
  obtain ⟨Bt, hBt, hth⟩ := thresholds2 X hρ
  obtain ⟨c, Bg, hc, hBg, hS⟩ := good_event K hc₁ hTl hTG
  set D := n + 2 * (q + 2) with hD
  obtain ⟨Cm, hCm, hmom⟩ := moment D hc
  obtain ⟨Cl, hCl, hl⟩ := log_pow_le (9 * (D + 1)) (r := 1 / 4) (by norm_num)
  set A := Ct + (B + (n + 1) * |C₀|) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * Cm * Cl, max Bt Bg, by positivity, ?_⟩
  intro X₀ hX₀ Fl m h hβ
  set β := Fl.βs m with hβdef
  obtain ⟨hbox, hsρ, hLβ⟩ := hth β ((le_max_left _ _).trans hβ)
  have hβ1 : 1 ≤ β := hBt.trans ((le_max_left _ _).trans hβ)
  have hβ0 : 0 < β := by linarith
  have hβe : Real.exp 2 ≤ β := hBg.trans ((le_max_right _ _).trans hβ)
  have hL : 2 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβe
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m h
  obtain ⟨S, hSm, hSb, hSq⟩ := hS X₀ hX₀ Fl m m h ((le_max_right _ _).trans hβ) (by linarith) le_rfl
  set s := β ^ (-(1 / 2 : ℝ)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hβ0.le _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
  set E := β ^ (-((q : ℝ) + 2)) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg hβ0.le _
  have hsE : s ^ (n + 1) = E := by
    rw [hs, hE, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; congr 1; rw [hn]; push_cast; ring
  let Bf := fun U : Field (Torus (Fl.side m)) (SU N) => Bfield β c₁ X₀ (cubeRadius Fl m) U
  have hgood : ∀ j ≤ n, Good (P0 F j) n := fun j hj => (P0_good F X hDep hCk j).mono hj
  have hP0 : ∀ j ≤ n, ZPoly.wnorm ν (P0 F j) ≤ ENNReal.ofReal |C₀| := fun j hj =>
    (hP m 0 j hj).2.2.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [step2_eq Fd H hc₁ hDep hCk hX₀ Fl m h]
  have hon : ∀ U ∈ S, |torusObs (Fl.side m) F U - ∑ j ∈ range (n + 1), s ^ j * (P0 F j).eval (Bf U)| ≤
      A * E * (1 + Real.log β ^ 9) ^ D := fun U hU => by
    have h1 := YMFlow.Lib.Taylor.G_periodic_eq hc₁ hDep hinv hbox hβ0 hX₀ hLβ U (hSb U hU)
    rw [← Real.sqrt_inv, ← rpow_neg_half hβ0.le] at h1
    replace h1 : torusObs (Fl.side m) F U = F (expField (s • Bf U)) := h1
    have h2 := hT (Bf U) s (Real.log β ^ 9) (bfield_finite β c₁ X₀ _ U) hs0 (hSb U hU) hsρ
    rw [← h1, mul_pow, hsE] at h2
    exact h2.trans (on_num (by rw [hA]; linarith [(by positivity : 0 ≤ B + (n + 1) * |C₀|)]) hA0 hE0
      (by positivity) (by omega))
  have hoff : ∀ U, U ∉ S → |torusObs (Fl.side m) F U - ∑ j ∈ range (n + 1), s ^ j * (P0 F j).eval (Bf U)| ≤
      A * E * (1 + 2 * Real.sqrt β) ^ D := fun U _ => by
    have hx : 0 ≤ 2 * Real.sqrt β := by positivity
    have h1 := off_event (n := n) (p := fun j => (P0 F j).eval (Bf U)) (hB (periodic (Fl.side m) U)) hs0 hs1
      hx (fun j hj => abs_zeval_le (hgood j hj).1 (hgood j hj).2.1 hν.le (abs_nonneg _)
        (hP0 j hj) (bfield_finite β c₁ X₀ _ U) (YMFlow.Lib.Haar.norm_Bfield_le hc₁ hX₀ _ U))
    exact h1.trans (off_num (by rw [hA]; linarith) hA0 hx (one_le_rpow_mul q hβ1))
  refine (hmom (Fl.law m h) hSm (α := β) (L := Real.log β) (by linarith) hβ1
    (by rw [Real.exp_log hβ0]) (by positivity) hSq hon hoff).trans ?_
  have h5 := hl β hβ1
  have h6 : Real.log β ^ (9 * (D + 1)) ≤ Cl * β ^ (1 / 4 : ℝ) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans h5
  calc A * E * Cm * Real.log β ^ (9 * (D + 1)) ≤ A * E * Cm * (Cl * β ^ (1 / 4 : ℝ)) := by gcongr
    _ = A * Cm * Cl * (β ^ (1 / 4 : ℝ) * E) := by ring
    _ = _ := by rw [hE, ← Real.rpow_add hβ0]; ring_nf

end YMFlow.M2.Proofs.LocalExp
