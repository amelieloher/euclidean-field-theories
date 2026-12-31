module

public import YMFlow.M3.Proofs.Kernels.ExtApp

/-!
# l.kernels, helper: the cut-off radial symbols and their pieces

`χ̃(k) = χ(4|k|²)`, `g(k) = e^{-|k|²}`. The pieces `χ̃(1-g)|k|^{-2}` (in `S⁰`), `χ̃(1-g)|k|^{-4}` (in `S⁻²`), zero for
`|k| ≥ 1`, and the rapidly decaying `(1-χ̃)g|k|^{-2j}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

lemma isSy_one_sub_gauss : IsSy 2 fun k : Dir → ℝ => 1 - Real.exp (-esq k) := by
  have hc : ContDiff ℝ ∞ fun k : Dir → ℝ => 1 - Real.exp (-esq k) :=
    contDiff_const.sub contDiff_esq.neg.exp
  refine isSy_two_of_vanish hc (by simp [esq]) (IsLocalMin.fderiv_eq_zero
    (Filter.Eventually.of_forall fun k => ?_))
  simp only [esq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, neg_zero, Real.exp_zero, sub_self]
  have := Real.exp_le_one_iff.2 (neg_nonpos.2 (Lib.Misc.esq_nonneg k))
  simp only [esq] at this
  linarith

lemma contDiff_chiT {χ : ℝ → ℝ} (hχ : IsCutoff χ) : ContDiff ℝ ∞ (chiT χ) :=
  hχ.1.comp (contDiff_const.mul contDiff_esq)

lemma isSy_chiT {χ : ℝ → ℝ} (hχ : IsCutoff χ) : IsSy 0 (chiT χ) := isSy_zero_of_contDiff (contDiff_chiT hχ)

lemma chiT_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : 1 ≤ enorm4 k) : chiT χ k = 0 := by
  refine hχ.2.2.2 _ ?_
  have h : esq k = enorm4 k ^ 2 := by rw [enorm4, Real.sq_sqrt (Lib.Misc.esq_nonneg k)]
  rw [h]; nlinarith

lemma chiT_eq_one {χ : ℝ → ℝ} (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : ‖k‖ ≤ 1 / 4) : chiT χ k = 1 := by
  refine hχ.2.2.1 _ (by have := Lib.Misc.esq_nonneg k; positivity) ?_
  have h1 := Lib.Poly.esq_le k
  have h2 : ‖k‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
  nlinarith

/-- `χ̃(1-g)|k|^{-2}`. -/
def sig1 (χ : ℝ → ℝ) (k : Dir → ℝ) : ℂ := ((chiT χ k * ((1 - Real.exp (-esq k)) * (esq k)⁻¹) : ℝ) : ℂ)

/-- `χ̃(1-g)|k|^{-4}`. -/
def sig2 (χ : ℝ → ℝ) (k : Dir → ℝ) : ℂ :=
  ((chiT χ k * ((1 - Real.exp (-esq k)) * ((esq k)⁻¹ * (esq k)⁻¹)) : ℝ) : ℂ)

lemma isSy_sig1 {χ : ℝ → ℝ} (hχ : IsCutoff χ) : IsSy (-((0 : ℕ) : ℝ)) (sig1 χ) := by
  have h := ((isSy_chiT hχ).mul (isSy_one_sub_gauss.mul isSy_inv_esqR)).clm Complex.ofRealCLM
  rw [show (0 : ℝ) + (2 + -2) = -((0 : ℕ) : ℝ) by norm_num] at h
  exact h

lemma isSy_sig2 {χ : ℝ → ℝ} (hχ : IsCutoff χ) : IsSy (-((2 : ℕ) : ℝ)) (sig2 χ) := by
  have h := ((isSy_chiT hχ).mul (isSy_one_sub_gauss.mul (isSy_inv_esqR.mul isSy_inv_esqR))).clm
    Complex.ofRealCLM
  rw [show (0 : ℝ) + (2 + (-2 + -2)) = -((2 : ℕ) : ℝ) by norm_num] at h
  exact h

lemma sig1_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : 1 ≤ enorm4 k) : sig1 χ k = 0 := by
  simp [sig1, chiT_eq_zero hχ hk]

lemma sig2_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {k : Dir → ℝ} (hk : 1 ≤ enorm4 k) : sig2 χ k = 0 := by
  simp [sig2, chiT_eq_zero hχ hk]

/-- `(1-χ̃)g|k|^{-2}` and `(1-χ̃)g|k|^{-4}`. -/
def phiS (χ : ℝ → ℝ) (j : ℕ) (k : Dir → ℝ) : ℂ :=
  (((1 - chiT χ k) * (Real.exp (-esq k) * ((esq k)⁻¹) ^ j) : ℝ) : ℂ)

/-- `χ̃` in the class `S^{0,0}` at infinity (in the variable `k`). -/
lemma isCl_chiT {χ : ℝ → ℝ} (hχ : IsCutoff χ) : IsCl 0 0 (chiT χ) := by
  have hc := contDiff_chiT hχ
  refine ⟨hc.contDiffOn, fun q => ?_⟩
  obtain ⟨B, hB0, hB⟩ := exists_bound_ball hc q
  refine ⟨B, fun k hk => ?_⟩
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le (by norm_num) hk
  rw [iteratedFDerivWithin_Uo q (mem_Uo hk)]
  rcases le_or_gt ‖k‖ 1 with h1 | h1
  · refine (hB k h1).trans ?_
    simp only [wt, pow_zero, mul_one, zero_sub]
    have : (1 : ℝ) ≤ ‖k‖ ^ (-(q : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk0 h1 (by simp)
    nlinarith
  · have hz : chiT χ =ᶠ[nhds k] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with v hv
      exact chiT_eq_zero hχ ((le_of_lt hv).trans (Lib.Poly.norm_le_enorm4 v))
    rw [Lib.Taylor.iteratedFDeriv_eq_zero_of_eventually hz, norm_zero]
    exact mul_nonneg hB0 (wt_nonneg _ _ _)

lemma isCl_exp_neg_esq (s : ℝ) : IsCl s 0 fun k => Real.exp (-esq k) := by
  have h := (((isCl_gau (s / 4)).mul (isCl_gau (s / 4))).mul (isCl_gau (s / 4))).mul (isCl_gau (s / 4))
  rw [show s / 4 + s / 4 + s / 4 + s / 4 = s by ring] at h
  refine h.congr fun k _ => ?_
  simp only [gau, ← Real.exp_add]
  congr 1; ring

lemma isCl_inv_esq_pow (j : ℕ) : IsCl (-(2 * j : ℝ)) 0 fun k => ((esq k)⁻¹) ^ j := by
  induction j with
  | zero => simpa using isCl_const (1 : ℝ)
  | succ j ih =>
    have h := ih.mul isCl_inv_esq
    rw [show -(2 * (j : ℝ)) + -2 = -(2 * ((j + 1 : ℕ) : ℝ)) by push_cast; ring] at h
    refine h.congr fun k _ => ?_
    simp only [pow_succ]

lemma isCl_phiS {χ : ℝ → ℝ} (hχ : IsCutoff χ) (j : ℕ) (s : ℝ) : IsCl s 0 (phiS χ j) := by
  have h := (((isCl_const (1 : ℝ)).sub (isCl_chiT hχ)).mul
    ((isCl_exp_neg_esq (s + 2 * j)).mul (isCl_inv_esq_pow j))).clm Complex.ofRealCLM
  rw [show (0 : ℝ) + (s + 2 * j + -(2 * j)) = s by ring] at h
  exact h

lemma rapid_phiS {χ : ℝ → ℝ} (hχ : IsCutoff χ) (j : ℕ) : Rapid (phiS χ j) :=
  rapid_of_isCl (isCl_phiS hχ j) fun k hk => by
    simp [phiS, chiT_eq_one hχ hk.le]

end YMFlow.M3.Proofs.Kernels
