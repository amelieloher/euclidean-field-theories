module

public import Phi44Eps.Statements.S16.Dependence
public import Phi44Eps.Proofs.S17.TestVectors.Heat
public import Phi44Eps.Proofs.S17.TestVectors.Jensen
import Phi44Eps.Proofs.S16.Slopes.Schur

/-!
# The basic estimate for the test vectors

Paper `paper/phi44eps.tex`, lines 6939–6949. All bounds of Lemma 17.2 follow from one estimate (`lintegral_testForm_le`): for `u'(h_ρ) = E_{R,h}[𝒦 u(h_s) | h_ρ]`,
`E_{R,h}[∑ₓ (1 + ς_{ρ,x₀}(h_ρ) + ς_{ρ,x}(h_ρ) + ℓ'^{-α} Γ̄_{κ'}^{ρ,h_ρ}(x)) u'(x)²] ≤ C ℳ(u)²`. The bounds with the weight `w = ς_{ρ,x₀}^{1/2}` follow pointwise from `2ab ≤ a² + b²`, in place of the
inequality of Cauchy and Schwarz at line 6947.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.TestVector

open NoiseLayer

variable {M : ObsModel}

/-- The bound of the mean size at a shorter length, for one model (Lemma 16.2(i) with `m = 1`). -/
@[expose] def SizeBound (C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop :=
  ∀ ρ s : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ Rmax → ∀ (k : M.Fld) (x : TorusSite M.N),
    Integrable (fun q => M.size ρ x q) (M.obsLaw ρ (.ofReal s) k) ∧ ∫ q, M.size ρ x q ∂M.obsLaw ρ (.ofReal s) k ≤ C * (1 + (ρ / s) ^ ((3 - M.α) / 2) * M.size s x k)

/-- The bound of Lemma 16.13, for one model. -/
@[expose] def RowBound (C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop :=
  ∀ ρ s R : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ R → R ≤ Rmax → ∀ κ : ℝ, 0 < κ → ∀ (k : M.Fld) (x : TorusSite M.N),
    Integrable (fun q => M.rowResponse ρ q κ x) (M.obsLaw ρ (.ofReal s) k) ∧
    ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k ≤ M.length (.ofReal R) κ ^ M.α + C * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x k) ^ (1 / 6 : ℝ)

theorem size_nonneg {s : ℝ} (hs : 0 ≤ s) (x : TorusSite M.N) (k : M.Fld) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_obsSize hs x k)

theorem rowResponse_nonneg (hM : M.IsAdmissible) {ρ κ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ) (k : M.Fld) (x : TorusSite M.N) : 0 ≤ M.rowResponse ρ k κ x :=
  Finset.sum_nonneg fun y _ => (responseSchur M hM ρ k hρ κ hκ).2.1 x y

/-- The weight `1 + ς_{ρ,x₀} + ς_{ρ,x} + ℓ'^{-α} Γ̄(x)`. -/
@[expose] noncomputable def testWeight (M : ObsModel) (ρ κ ℓ : ℝ) (x₀ x : TorusSite M.N) (k : M.Fld) : ℝ := 1 + M.size ρ x₀ k + M.size ρ x k + M.rowResponse ρ k κ x / ℓ ^ M.α

/-- The form `∑ₓ (1 + ς_{ρ,x₀} + ς_{ρ,x} + ℓ'^{-α} Γ̄(x)) U(x)²`. -/
@[expose] noncomputable def testForm (M : ObsModel) (ρ κ ℓ : ℝ) (x₀ : TorusSite M.N) (k U : M.Fld) : ℝ := ∑ x, testWeight M ρ κ ℓ x₀ x k * U x ^ 2

theorem testWeight_nonneg (hM : M.IsAdmissible) {ρ κ ℓ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ) (hℓ : 0 < ℓ) (x₀ x : TorusSite M.N) (k : M.Fld) : 0 ≤ testWeight M ρ κ ℓ x₀ x k := by
  have hρ0 : 0 ≤ ρ := by linarith [hM.s₀_pos]
  have h1 := size_nonneg hρ0 x₀ k
  have h2 := size_nonneg hρ0 x k
  have h3 := rowResponse_nonneg hM hρ hκ k x
  unfold testWeight
  positivity

/-- `T^{1/6} ≤ 1 + T`. -/
private theorem sixth_le {T : ℝ} (hT : 0 ≤ T) : T ^ (1 / 6 : ℝ) ≤ 1 + T := by
  rcases le_total T 1 with h | h
  · linarith [Real.rpow_le_one hT h (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

/-- The mean of the weight under `E_{s,k}` (lines 6941–6943). -/
private theorem integral_testWeight_le (hM : M.IsAdmissible) {C₁ C₂ Rmax : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hsize : SizeBound C₁ M Rmax) (hrow : RowBound C₂ M Rmax) {ρ s T κ : ℝ}
    (hρ : 4 * M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsT : s ≤ T) (hT : T ≤ Rmax) (hκ : 0 < κ) (hℓ : 0 < M.length (.ofReal T) κ) (hℓρ : M.length (.ofReal T) κ ≤ ρ) (x₀ x : TorusSite M.N) (k : M.Fld) :
    ∫⁻ q, .ofReal (testWeight M ρ κ (M.length (.ofReal T) κ) x₀ x q) ∂M.obsLaw ρ (.ofReal s) k ≤
      .ofReal ((2 + 2 * C₁ + C₂) * (1 + (ρ / M.length (.ofReal T) κ) ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2) * (M.size s x k + M.size s x₀ k))) := by
  set ℓ := M.length (.ofReal T) κ with hℓdef
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := hρ0.trans_le hρs
  have hα : 0 < M.α := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_nonneg]
  have hP := isProbabilityMeasure_obsLaw hM ρ (.ofReal s) k
  obtain ⟨i1, b1⟩ := hsize ρ s hρ hρs (hsT.trans hT) k x₀
  obtain ⟨i2, b2⟩ := hsize ρ s hρ hρs (hsT.trans hT) k x
  obtain ⟨i3, b3⟩ := hrow ρ s T hρ hρs hsT hT κ hκ k x
  have hi : Integrable (testWeight M ρ κ ℓ x₀ x) (M.obsLaw ρ (.ofReal s) k) := (((integrable_const 1).add i1).add i2).add (i3.div_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun q => testWeight_nonneg hM hρ hκ hℓ x₀ x q)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ q, testWeight M ρ κ ℓ x₀ x q ∂M.obsLaw ρ (.ofReal s) k =
      1 + ∫ q, M.size ρ x₀ q ∂M.obsLaw ρ (.ofReal s) k + ∫ q, M.size ρ x q ∂M.obsLaw ρ (.ofReal s) k + (∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k) / ℓ ^ M.α := by
    have a1 : ∫ q, 1 + M.size ρ x₀ q ∂M.obsLaw ρ (.ofReal s) k = 1 + ∫ q, M.size ρ x₀ q ∂M.obsLaw ρ (.ofReal s) k := by
      rw [integral_add (integrable_const 1) i1]
      simp
    have a2 : ∫ q, 1 + M.size ρ x₀ q + M.size ρ x q ∂M.obsLaw ρ (.ofReal s) k = _ := integral_add ((integrable_const 1).add i1) i2
    refine (integral_add (((integrable_const 1).add i1).add i2) (i3.div_const _)).trans ?_
    rw [← a1, ← a2, ← integral_div]
    rfl
  rw [e]
  have hX : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  have ht : 1 ≤ ρ / ℓ := (one_le_div hℓ).2 hℓρ
  have ht0 : 0 < ρ / ℓ := one_pos.trans_le ht
  set q := (ρ / s) ^ ((3 - M.α) / 2) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  set W := (ρ / ℓ) ^ (6 * M.α) with hW
  have hW1 : 1 ≤ W := Real.one_le_rpow ht (by positivity)
  have ha := size_nonneg hs0.le x k
  have ha₀ := size_nonneg hs0.le x₀ k
  set a := M.size s x k
  set a₀ := M.size s x₀ k
  have h1 : (∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k) / ℓ ^ M.α ≤ 1 + C₂ * (1 + W * (q * a)) := by
    rw [div_le_iff₀ hX]
    refine b3.trans ?_
    have e1 : ρ ^ M.α = (ρ / ℓ) ^ M.α * ℓ ^ M.α := by rw [Real.div_rpow hρ0.le hℓ.le, div_mul_cancel₀ _ hX.ne']
    have e2 : (ρ / ℓ) ^ M.α * (q * a) ^ (1 / 6 : ℝ) = (W * (q * a)) ^ (1 / 6 : ℝ) := by
      rw [hW, Real.mul_rpow (x := (ρ / ℓ) ^ (6 * M.α)) (by positivity) (by positivity), ← Real.rpow_mul ht0.le]
      congr 2
      ring
    have h2 := sixth_le (T := W * (q * a)) (by positivity)
    rw [← e2] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₂ hX.le)
    rw [e1]
    linarith
  have h2 : q * a ≤ W * (q * a) := le_mul_of_one_le_left (by positivity) hW1
  have h3 : q * a₀ ≤ W * (q * a₀) := le_mul_of_one_le_left (by positivity) hW1
  have h4 := mul_le_mul_of_nonneg_left h2 hC₁
  have h5 := mul_le_mul_of_nonneg_left h3 hC₁
  have h6 : 0 ≤ W * (q * a) := by positivity
  have h7 : 0 ≤ W * (q * a₀) := by positivity
  have h8 := mul_nonneg hC₁ h6
  have h9 := mul_nonneg hC₁ h7
  have h10 := mul_nonneg hC₂ h7
  nlinarith [b1, b2, h1]

theorem one_le_heatConst : 1 ≤ heatConst := by
  have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 3 * Real.exp (1 / 2))
  unfold heatConst
  linarith

/-- **The basic estimate** (lines 6941–6949). -/
theorem lintegral_testForm_le (hM : M.IsAdmissible) {C₁ C₂ Rmax : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hsize : SizeBound C₁ M Rmax) (hrow : RowBound C₂ M Rmax) (hs₀ : 1 ≤ M.s₀)
    {ρ r s R T κ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hρr : ρ ≤ r) (hrs : r ≤ s) (hsR : s ≤ R) (hRT : R ≤ T) (hT : T ≤ Rmax) (hρR : ρ < R) (hκ : 0 < κ) (hℓ : 0 < M.length (.ofReal T) κ)
    (hℓρ : M.length (.ofReal T) κ ≤ ρ) (h : M.Fld) (x₀ : TorusSite M.N) {u : M.Fld → M.Fld} (hu : Measurable u) :
    ∫⁻ k, .ofReal (testForm M ρ κ (M.length (.ofReal T) κ) x₀ k (coarseMean M (gapKernel M ρ r) s ρ R h u k)) ∂M.obsLaw ρ (.ofReal R) h ≤
      .ofReal ((2 + 2 * C₁ + C₂) * heatConst) * M.testSq R h x₀ (M.length (.ofReal T) κ) ρ s u := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hρs := hρr.trans hrs
  have hs0 : 0 < s := hρ0.trans_le hρs
  have hR0 : 0 < R := hρ0.trans hρR
  have hA := gapKernel_nonneg (M := M) hρ0.le hρr
  have hint (x : TorusSite M.N) : Integrable (testWeight M ρ κ (M.length (.ofReal T) κ) x₀ x) (M.obsLaw ρ (.ofReal R) h) := by
    have hP := isProbabilityMeasure_obsLaw hM ρ (.ofReal R) h
    have hR := hRT.trans hT
    exact (((integrable_const 1).add (hsize ρ R hρ hρR.le hR h x₀).1).add (hsize ρ R hρ hρR.le hR h x).1).add ((hrow ρ R T hρ hρR.le hRT hT κ hκ h x).1.div_const _)
  set ℓ := M.length (.ofReal T) κ with hℓdef
  set D := 2 + 2 * C₁ + C₂ with hD
  have hD0 : 0 ≤ D := by positivity
  have key := lintegral_coarseMean_le (h := h) hM hρ0 hρs hsR hρR hA (sum_gapKernel M ρ r) hu (g := fun x k => .ofReal (testWeight M ρ κ ℓ x₀ x k))
    (fun x => (hint x).aestronglyMeasurable.aemeasurable.ennreal_ofReal) fun x k => integral_testWeight_le hM hC₁ hC₂ hsize hrow hρ hρs (hsR.trans hRT) hT hκ hℓ hℓρ x₀ x k
  refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) (key.trans ?_)
  · rw [testForm, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (testWeight_nonneg hM hρ hκ hℓ x₀ x k) (sq_nonneg _)]
    exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_mul (testWeight_nonneg hM hρ hκ hℓ x₀ x k)
  · rw [ObsModel.testSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    have hq0 : 0 ≤ (ρ / ℓ) ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2) := by positivity
    set q := (ρ / ℓ) ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2)
    have ha (x : TorusSite M.N) := size_nonneg hs0.le x k
    have hb (x : TorusSite M.N) : 0 ≤ D * (1 + q * (M.size s x k + M.size s x₀ k)) := by
      have := ha x
      have := ha x₀
      positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg hD0 heatConst_pos.le), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (mul_nonneg hD0 heatConst_pos.le) (mul_nonneg (sq_nonneg _) (by have := ha y; have := ha x₀; positivity))]
    refine Finset.sum_le_sum fun y _ => ?_
    have e1 : ∑ x, ENNReal.ofReal (gapKernel M ρ r x y) * .ofReal (D * (1 + q * (M.size s x k + M.size s x₀ k))) =
        .ofReal (∑ x, gapKernel M ρ r x y * (D * (1 + q * (M.size s x k + M.size s x₀ k)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hA x y) (hb x)]
      exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hA x y)).symm
    rw [e1, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : ∑ x, gapKernel M ρ r x y * (D * (1 + q * (M.size s x k + M.size s x₀ k))) =
        D * ((1 + q * M.size s x₀ k) * ∑ x, gapKernel M ρ r x y + q * ∑ x, gapKernel M ρ r x y * M.size s x k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h1 := mul_le_mul_of_nonneg_left (sum_gapKernel_mul_size_le (M := M) hρ0.le hρr hrs (by linarith) k y) hq0
    have h2 : (1 + q * M.size s x₀ k) * 1 ≤ (1 + q * M.size s x₀ k) * heatConst := mul_le_mul_of_nonneg_left one_le_heatConst (by have := ha x₀; positivity)
    rw [e2, sum_gapKernel_left, show D * heatConst * (u k y ^ 2 * (1 + q * (M.size s y k + M.size s x₀ k))) = u k y ^ 2 * (D * (heatConst * (1 + q * (M.size s y k + M.size s x₀ k)))) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD0) (sq_nonneg _)
    linarith

end Phi44Eps.Proofs.TestVector
