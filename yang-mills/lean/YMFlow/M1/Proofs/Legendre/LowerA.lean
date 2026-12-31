module

public import YMFlow.M1.Proofs.Legendre.Integ2
public import YMFlow.M1.Proofs.Legendre.Upper
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Torus.Torus01

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate Classical

namespace YMFlow.M1.Legendre

open YMFlow

variable {η : ℝ} {K : Kern}

/-- The cut-off `C f̂ 1_{|h|² > δ}` of the proof. -/
def gδ (K : Kern) (f : Field ℤ ℝ) (δ : ℝ) (k : Dir → ℝ) : Dir → ℂ :=
  if k ∈ kbox ∧ δ < hsq k then K.transInv k *ᵥ fourierField f k else 0

theorem hsq_neg (k : Dir → ℝ) : hsq (-k) = hsq k := by
  unfold hsq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hvec_neg]
  exact Complex.normSq_conj _

theorem neg_mem_kbox {k : Dir → ℝ} : -k ∈ kbox ↔ k ∈ kbox := by
  have := congrArg (k ∈ ·) kbox_symm
  simpa using this

theorem fourierField_neg (f : Field ℤ ℝ) (k : Dir → ℝ) (i : Dir) :
    fourierField f (-k) i = conj (fourierField f k i) := by
  unfold fourierField
  rw [Complex.conj_tsum]
  refine tsum_congr fun x => ?_
  simp [Lib.Torus.ewave_neg_left]

theorem gδ_neg (S : Setup η K) (f : Field ℤ ℝ) (δ : ℝ) (k : Dir → ℝ) (i : Dir) :
    gδ K f δ (-k) i = conj (gδ K f δ k i) := by
  unfold gδ
  by_cases h : k ∈ kbox ∧ δ < hsq k
  · have h' : -k ∈ kbox ∧ δ < hsq (-k) := by rw [hsq_neg, neg_mem_kbox]; exact h
    rw [if_pos h, if_pos h', S.neg k]
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, fourierField_neg]
  · have h' : ¬(-k ∈ kbox ∧ δ < hsq (-k)) := by rw [hsq_neg, neg_mem_kbox]; exact h
    rw [if_neg h, if_neg h']
    simp

theorem gδ_bound (S : Setup η K) {f : Field ℤ ℝ} (hf : IsTestField f) {δ : ℝ} (hδ : 0 < δ)
    (k : Dir → ℝ) (i : Dir) :
    ‖gδ K f δ k i‖ ≤ 4 * (η⁻¹ * δ⁻¹ * ∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)|) := by
  have hB : 0 ≤ ∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)| :=
    Finset.sum_nonneg fun j _ => tsum_nonneg fun _ => abs_nonneg _
  have hη := S.pos
  unfold gδ
  split_ifs with h
  · simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have hc : η⁻¹ * (hsq k)⁻¹ ≤ η⁻¹ * δ⁻¹ := by
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hδ h.2.le) (by positivity)
    have : ∀ j : Dir, ‖K.transInv k i j * fourierField f k j‖ ≤
        η⁻¹ * δ⁻¹ * ∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)| := fun j => by
      rw [norm_mul]
      exact mul_le_mul ((entry_bound S k i j).trans hc) (norm_fourierField_le hf k j)
        (norm_nonneg _) (by positivity)
    calc ∑ j : Dir, ‖K.transInv k i j * fourierField f k j‖
        ≤ ∑ j : Dir, η⁻¹ * δ⁻¹ * ∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)| :=
          Finset.sum_le_sum fun j _ => this j
      _ = 4 * (η⁻¹ * δ⁻¹ * ∑ j : Dir, ∑' x : Pt ℤ, |f (x, j)|) := by simp
  · simp only [Pi.zero_apply, norm_zero]
    positivity

theorem measurable_hsq : Measurable hsq := by
  have : Continuous hsq := by
    unfold hsq
    refine continuous_finsetSum _ fun i _ => ?_
    exact Complex.continuous_normSq.comp ((continuous_apply i).comp Lib.Misc.continuous_hvec)
  exact this.measurable

theorem measurable_gδ (S : Setup η K) {f : Field ℤ ℝ} (hf : IsTestField f) (δ : ℝ) (i : Dir) :
    Measurable fun k => gδ K f δ k i := by
  have hset : MeasurableSet {k : Dir → ℝ | k ∈ kbox ∧ δ < hsq k} :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const measurable_hsq)
  have h1 : Measurable fun k => (K.transInv k *ᵥ fourierField f k) i := by
    simp only [mulVec, dotProduct]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_transInv_apply S.wnorm i j).mul (continuous_fourierField hf j).measurable
  have h2 : Measurable fun k => if k ∈ kbox ∧ δ < hsq k then
      (K.transInv k *ᵥ fourierField f k) i else (0 : ℂ) := Measurable.ite hset h1 measurable_const
  have e : (fun k => gδ K f δ k i) = fun k => if k ∈ kbox ∧ δ < hsq k then
      (K.transInv k *ᵥ fourierField f k) i else (0 : ℂ) := by
    funext k
    unfold gδ
    split_ifs <;> simp
  rw [e]
  exact h2

end YMFlow.M1.Legendre
