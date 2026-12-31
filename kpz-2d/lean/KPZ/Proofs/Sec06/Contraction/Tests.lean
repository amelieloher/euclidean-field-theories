module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Sec05.Trial.Transfer

/-! Linearity and bounded periodic tests for the free transfer. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Contraction

private theorem transfer_const_mul {l : ℝ≥0∞} {n : ℕ} (r t c : ℝ)
    (f : (Fin n → Plane) → ℝ) :
    freeTransfer l r t (fun X => c * f X) = fun X => c * freeTransfer l r t f X := by
  funext Z
  by_cases h : r < t
  · simp only [freeTransfer, ite_eq_left h]
    simp_rw [show ∀ x y, x * (c*y) = c*(x*y) by intro x y; ring, integral_const_mul]
  · simp only [freeTransfer, ite_eq_right h]

public theorem transfer_bounded {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    Measurable (freeTransfer l r t f) ∧ ∀ X, |freeTransfer l r t f X| ≤ M := by
  let k := Trial.transferKernel l n
  let : IsMarkovKernel k := Trial.transferKernel_markov (zero_lt_one.trans_le hl) hlt n
  have he : freeTransfer l r t f = fun X => ∫ Y, f Y ∂k ((r,t),X) :=
    funext fun _ => (Trial.transferKernel_integral hr f hf _).symm
  rw [he]
  refine ⟨hf.stronglyMeasurable.integral_kernel.measurable.comp
      (measurable_const.prodMk measurable_id), fun X => ?_⟩
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := k ((r,t),X))
      (f := f) (C := M) (ae_of_all _ fun Y => (Real.norm_eq_abs _).trans_le (hM Y)))

public theorem transfer_one {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (n : ℕ) :
    freeTransfer l r t (fun _ : Fin n → Plane => 1) = fun _ => 1 := by
  let := Trial.transferKernel_markov (zero_lt_one.trans_le hl) hlt n
  funext X
  rw [← Trial.transferKernel_integral hr _ measurable_const, integral_const, probReal_univ, one_smul]

public theorem transfer_lifts {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hp : IsPeriodicTest l f) {M : ℝ} (hM : 0 < M) (hb : ∀ X, |f X| ≤ M)
    (Z : Fin n → Plane) :
    let a := fun β : Fin n → lattice l => (∏ i, heatKernel 2 (Z i + β i) /
      periodize l (heatKernel 2) (Z i)) * freeTransfer ⊤ r 2 f (fun i => Z i + β i)
    Summable a ∧ freeTransfer l r 2 f Z = ∑' β, a β := by
  intro a
  let g := fun X => M⁻¹ * f X
  have hg : Measurable g := hf.const_mul _
  have hgp : IsPeriodicTest l g := fun β hb X => congrArg (M⁻¹ * ·) (hp β hb X)
  have hgb (X : Fin n → Plane) : |g X| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le), ← div_eq_inv_mul, div_le_iff₀ hM, one_mul]
    exact hb X
  have he : (fun X => M * g X) = f := by
    funext X
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have h := (Foundations.freePositionTransfer l hl n r r 2 hr le_rfl hr₂ g hg hgp hgb).2.2.2.2.2.2 hlt Z
  have hA (β : Fin n → lattice l) :
      a β = M * ((∏ i, heatKernel 2 (Z i + β i) /
        periodize l (heatKernel 2) (Z i)) * freeTransfer ⊤ r 2 g (fun i => Z i + β i)) := by
    dsimp only [a]
    conv_lhs => rw [← he, transfer_const_mul]
    ring
  constructor
  · exact (h.1.mul_left M).congr (fun β => (hA β).symm)
  · simp_rw [hA]
    rw [tsum_mul_left, ← h.2, ← he, transfer_const_mul]

end KPZ.Contraction
