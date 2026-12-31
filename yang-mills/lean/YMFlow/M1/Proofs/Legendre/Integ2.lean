module

public import YMFlow.M1.Proofs.Legendre.Integ
public import YMFlow.M1.Proofs.Legendre.Meas
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Series.Series03

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace YMFlow.M1.Legendre

open YMFlow

variable {η : ℝ} {K : Kern}

theorem hsq_eq_zero {k : Dir → ℝ} (h : hvec k = 0) : hsq k = 0 := by
  simp [hsq, h]

theorem entry_bound (S : Setup η K) (k : Dir → ℝ) (i j : Dir) :
    ‖K.transInv k i j‖ ≤ η⁻¹ * (hsq k)⁻¹ := by
  by_cases hk : hvec k = 0
  · simp [Kern.transInv, transInvMat, hk, hsq_eq_zero hk]
  · obtain ⟨-, -, -, -, h0, h1⟩ := S.pointwise hk
    have hpos : 0 < hsq k := Lib.Misc.hsq_pos_of_ne hk
    exact entry_le (c := η⁻¹ * (hsq k)⁻¹) (by have := S.pos; positivity) h0 h1 i j

theorem integrable_entry (S : Setup η K) (L : Facts.LaplacianStmt) (i j : Dir) :
    IntegrableOn (fun k => K.transInv k i j) kbox := by
  refine Integrable.mono' ((L.2.2.1).const_mul η⁻¹)
    (measurable_transInv_apply S.wnorm i j).aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
  exact entry_bound S k i j

theorem form_bound (C : Matrix Dir Dir ℂ) {c B : ℝ} (hc : ∀ i j, ‖C i j‖ ≤ c) (x : Dir → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ B) : ‖star x ⬝ᵥ (C *ᵥ x)‖ ≤ 16 * (c * B ^ 2) := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hx 0)
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hc 0 0)
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i : Dir, ‖star (x i) * ∑ j, C i j * x j‖ ≤ 4 * (c * B ^ 2) := by
    intro i
    rw [norm_mul]
    refine le_trans (mul_le_mul (by simpa using hx i) (norm_sum_le _ _) (norm_nonneg _) hB) ?_
    have : ∀ j : Dir, ‖C i j * x j‖ ≤ c * B := fun j => by
      rw [norm_mul]; exact mul_le_mul (hc i j) (hx j) (norm_nonneg _) hc0
    calc B * ∑ j, ‖C i j * x j‖ ≤ B * ∑ j : Dir, c * B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => this j) hB
      _ = 4 * (c * B ^ 2) := by simp; ring
  calc ∑ i : Dir, ‖star (x i) * ∑ j, C i j * x j‖ ≤ ∑ i : Dir, 4 * (c * B ^ 2) :=
        Finset.sum_le_sum fun i _ => this i
    _ = 16 * (c * B ^ 2) := by simp; ring

theorem continuous_fourierField {f : Field ℤ ℝ} (hf : IsTestField f) (i : Dir) :
    Continuous fun k => fourierField f k i := by
  unfold fourierField
  refine continuous_tsum (u := fun x : Pt ℤ => |f (x, i)|) (fun x => ?_)
    (Lib.Series.testField_summable hf i) (fun x k => ?_)
  · exact continuous_const.mul (continuous_ewave x).star
  · rw [norm_mul, norm_star, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_fourierField_le {f : Field ℤ ℝ} (hf : IsTestField f) (k : Dir → ℝ) (i : Dir) :
    ‖fourierField f k i‖ ≤ ∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)| := by
  have h1 : ‖fourierField f k i‖ ≤ ∑' x : Pt ℤ, |f (x, i)| := by
    unfold fourierField
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (Lib.Series.testField_summable hf i).congr fun x => by simp [norm_ewave]
    · refine le_of_eq (tsum_congr fun x => ?_)
      simp [norm_ewave]
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun j : Dir => ∑' x : Pt ℤ, |f (x, j)|)
    (fun j _ => tsum_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)

theorem measurable_form {C : (Dir → ℝ) → Matrix Dir Dir ℂ} (hC : ∀ i j, Measurable fun k => C k i j)
    {x : (Dir → ℝ) → Dir → ℂ} (hx : ∀ i, Measurable fun k => x k i) :
    Measurable fun k => star (x k) ⬝ᵥ (C k *ᵥ x k) := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.mul (continuous_star.measurable.comp (hx i)) ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (hC i j).mul (hx j)

theorem integrable_form (S : Setup η K) (L : Facts.LaplacianStmt) {f : Field ℤ ℝ} (hf : IsTestField f) :
    IntegrableOn (fun k => star (fourierField f k) ⬝ᵥ (K.transInv k *ᵥ fourierField f k)) kbox := by
  have hm : Measurable fun k => star (fourierField f k) ⬝ᵥ (K.transInv k *ᵥ fourierField f k) :=
    measurable_form (measurable_transInv_apply S.wnorm)
      fun i => (continuous_fourierField hf i).measurable
  refine Integrable.mono' ((L.2.2.1).const_mul (16 * (η⁻¹ * (∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)|) ^ 2)))
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
  have := form_bound (K.transInv k) (c := η⁻¹ * (hsq k)⁻¹) (entry_bound S k) (fourierField f k)
    (norm_fourierField_le hf k)
  refine this.trans (le_of_eq ?_)
  ring

end YMFlow.M1.Legendre
