module

public import Phi44.Statements.S1011.PoissonSlices
public import Phi44.Proofs.S1011.Slices.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Extending the slice formula by periodicity

For a diagonal slice a shift of the transverse coordinate by π shifts
the normal parameter by π. In the Poisson formula this pushes the
representing measure forward by `r ↦ -r` (paper, line 3165).
-/

noncomputable section

open MeasureTheory Set Filter

namespace Phi44.Proofs.Poisson

private theorem poisson_kernel_half_period (r t : ℝ) :
    poissonSliceKernel (-r) t = poissonSliceKernel r (t + Real.pi) := by
  simp only [poissonSliceKernel, Real.cos_add_pi, neg_sq]
  congr 1
  ring

private theorem shift_poisson_half_period {F : ℝ → ℝ} (h : IsPoissonSlice F False) :
    IsPoissonSlice (fun t => F (t + Real.pi)) False := by
  obtain ⟨ν, hfin, hsupp, _, hF⟩ := h
  let : IsFiniteMeasure ν := hfin
  let ν' := ν.map (fun r : ℝ => -r)
  have hn : Measurable (fun r : ℝ => -r) := measurable_neg
  refine ⟨ν', Measure.isFiniteMeasure_map ν _, ?_, False.elim, ?_⟩
  · rw [Measure.map_apply hn measurableSet_Ioo.compl]
    convert hsupp using 2
    ext r
    simp only [mem_preimage, mem_compl_iff, mem_Ioo]
    constructor <;> intro h hh <;> apply h <;> constructor <;> linarith [hh.1, hh.2]
  · have ht := (measurePreserving_add_right volume Real.pi).quasiMeasurePreserving.ae hF
    filter_upwards [ht] with t ht
    have hm : Measurable (fun r => poissonSliceKernel r t) := by unfold poissonSliceKernel; fun_prop
    have hi := (integrable_map_measure (μ := ν) hm.aestronglyMeasurable hn.aemeasurable).2
    have he (r : ℝ) : (fun r => poissonSliceKernel r t) (-r) = poissonSliceKernel r (t + Real.pi) :=
      poisson_kernel_half_period r t
    refine ⟨hi (ht.1.congr (ae_of_all _ fun r => (he r).symm)), ?_⟩
    rw [integral_map hn.aemeasurable hm.aestronglyMeasurable]
    simpa only [he] using ht.2

private theorem poisson_shift_periodic {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi)) :
    Function.Periodic (fun α => IsPoissonSlice (fun t => F (t + α)) False) Real.pi := by
  intro α
  apply propext
  constructor
  · intro h
    have h' := shift_poisson_half_period h
    convert h' using 1
    funext t
    have ht : t + Real.pi + (α + Real.pi) = (t + α) + 2 * Real.pi := by ring
    rw [ht, hF]
  · intro h
    have h' := shift_poisson_half_period h
    convert h' using 1
    funext t
    ring_nf

/-- Translating the normal parameter by an integer multiple of π preserves the
diagonal slice property. -/
public theorem poisson_shift_diagonal {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi)) (n : ℤ) :
    IsPoissonSlice (fun t => F (t + (n : ℝ) * Real.pi)) False ↔ IsPoissonSlice F False := by
  rw [← zsmul_eq_mul]
  have h := (poisson_shift_periodic hF).zsmul n 0
  exact Iff.of_eq (by simpa only [zero_add, add_zero] using h)

private def doubleFirst (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 * q 0, q 1, q 2]

private theorem doubleFirst_quasi : Measure.QuasiMeasurePreserving doubleFirst volume volume := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  have hdet : A.det = 2 := by simp [A, Matrix.det_diagonal, Fin.prod_univ_three]
  have hA : doubleFirst = Matrix.toLin' A := by
    funext q i
    rw [Matrix.toLin'_apply]
    fin_cases i <;> simp [doubleFirst, A, Matrix.mulVec_diagonal]
  rw [hA]
  refine ⟨(continuous_pi fun i => ?_).measurable, ?_⟩
  · rw [← hA]
    fin_cases i <;> simp [doubleFirst] <;> fun_prop
  · rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num)]
    exact Measure.smul_absolutelyContinuous

/-- An almost-everywhere diagonal assertion in the doubled coordinate
remains almost everywhere in the original coordinates. -/
public theorem ae_diagonal_undouble {P : (Fin 3 → ℝ) → Prop} (h : ∀ᵐ u ∂volume, P u) :
    ∀ᵐ q : Fin 3 → ℝ, P ![2 * q 0, q 1, q 2] := doubleFirst_quasi.ae h

end Phi44.Proofs.Poisson
