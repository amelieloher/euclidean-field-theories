module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four-copy rotation for quartic Gibbs measures

The last rotated coordinate has its sign reversed so the mixed quartic
term in the log density has a positive coefficient.
-/

open MeasureTheory Finset

namespace Phi44.Proofs.GHS

variable {ι : Type*}

private noncomputable def rotate4 (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(v 0 + v 1 + v 2 - v 3) / 2, (v 0 + v 1 - v 2 + v 3) / 2,
    (v 0 - v 1 + v 2 + v 3) / 2, (v 0 - v 1 - v 2 - v 3) / 2]

private noncomputable def unrotate4 (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(v 0 + v 1 + v 2 + v 3) / 2, (v 0 + v 1 - v 2 - v 3) / 2,
    (v 0 - v 1 + v 2 - v 3) / 2, (-v 0 + v 1 + v 2 - v 3) / 2]

private theorem unrotate4_rotate4 (v : Fin 4 → ℝ) : unrotate4 (rotate4 v) = v := by
  funext i
  fin_cases i <;> simp [rotate4, unrotate4] <;> ring

private theorem rotate4_unrotate4 (v : Fin 4 → ℝ) : rotate4 (unrotate4 v) = v := by
  funext i
  fin_cases i <;> simp [rotate4, unrotate4] <;> ring

/-- Apply the four-copy rotation separately at every site. -/
public noncomputable def rotate : ((Fin 4 × ι) → ℝ) ≃ₗ[ℝ] ((Fin 4 × ι) → ℝ) where
  toFun x p := rotate4 (fun i => x (i, p.2)) p.1
  invFun x p := unrotate4 (fun i => x (i, p.2)) p.1
  left_inv x := by
    funext p
    exact congrFun (unrotate4_rotate4 (fun i => x (i, p.2))) p.1
  right_inv x := by
    funext p
    exact congrFun (rotate4_unrotate4 (fun i => x (i, p.2))) p.1
  map_add' x y := by
    funext ⟨i, j⟩
    fin_cases i <;> simp [rotate4] <;> ring
  map_smul' c x := by
    funext ⟨i, j⟩
    fin_cases i <;> simp [rotate4] <;> ring

/-- The uniform external field acts only on the first rotated coordinate. -/
public theorem rotate_sum (z : (Fin 4 × ι) → ℝ) (x : ι) :
    ∑ i : Fin 4, rotate z (i, x) = 2 * z (0, x) := by
  simp [Fin.sum_univ_four, rotate, rotate4]
  ring

/-- Pair interactions and diagonal quadratic terms are invariant under the rotation. -/
public theorem rotate_pair (z : (Fin 4 × ι) → ℝ) (x y : ι) :
    ∑ i : Fin 4, rotate z (i, x) * rotate z (i, y) = ∑ i : Fin 4, z (i, x) * z (i, y) := by
  simp [Fin.sum_univ_four, rotate, rotate4]
  ring

/-- Single-site quartic identity. Only the product of all four coordinates
changes sign under an individual coordinate reflection. -/
public theorem rotate_quartic (z : (Fin 4 × ι) → ℝ) (x : ι) :
    ∑ i : Fin 4, rotate z (i, x) ^ 4 =
      (z (0, x) ^ 4 + z (1, x) ^ 4 + z (2, x) ^ 4 + z (3, x) ^ 4) / 4 +
      (3 / 2 : ℝ) *
        (z (0, x) ^ 2 * z (1, x) ^ 2 + z (0, x) ^ 2 * z (2, x) ^ 2 +
          z (0, x) ^ 2 * z (3, x) ^ 2 + z (1, x) ^ 2 * z (2, x) ^ 2 +
          z (1, x) ^ 2 * z (3, x) ^ 2 + z (2, x) ^ 2 * z (3, x) ^ 2) -
      6 * (z (0, x) * z (1, x) * z (2, x) * z (3, x)) := by
  simp [Fin.sum_univ_four, rotate, rotate4]
  ring

/-- The signed three-coordinate observable expressed in the original copies. -/
public theorem unrotate_observable (z : (Fin 4 × ι) → ℝ) (x y w : ι) :
    (rotate.symm z) (1, x) * (rotate.symm z) (2, y) * (rotate.symm z) (3, w) =
      ((z (0, x) + z (1, x) - z (2, x) - z (3, x)) / 2) *
      ((z (0, y) - z (1, y) + z (2, y) - z (3, y)) / 2) *
      ((-z (0, w) + z (1, w) + z (2, w) - z (3, w)) / 2) := by simp [rotate, unrotate4]

/-- Change from the product index to an iterated product. -/
@[expose] public def curry : ((Fin 4 × ι) → ℝ) ≃ᵐ (Fin 4 → ι → ℝ) where
  toFun z i x := z (i, x)
  invFun z p := z p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun i =>
    Measurable.of_eval fun x => measurable_pi_apply (i, x)
  measurable_invFun := Measurable.of_eval fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

public theorem curry_symm_preserving [Fintype ι] : MeasurePreserving (curry (ι := ι)).symm := by
  refine ⟨curry.symm.measurable, ?_⟩
  change Measure.map curry.symm volume = Measure.pi (fun _ : Fin 4 × ι => (volume : Measure ℝ))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply curry.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : curry.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin 4 => Set.univ.pi fun x : ι => s (i, x)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h i x => h (i, x), fun h p => h p.1 p.2⟩
  rw [he, volume_pi, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [volume_pi, Measure.pi_pi]

/-- Pulling a function through the signed rotation preserves integrability
and the sign of its Lebesgue integral. -/
public theorem rotation_integral_nonneg [Fintype ι] [DecidableEq ι]
    (f : ((Fin 4 × ι) → ℝ) → ℝ) (h : 0 ≤ ∫ z, f (rotate z)) :
    0 ≤ ∫ z, f z := by
  let e := (rotate (ι := ι)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hd : LinearMap.det (rotate (ι := ι)).toLinearMap ≠ 0 :=
    (rotate (ι := ι)).isUnit_det'.ne_zero
  have heq := integral_map_equiv (μ := volume) e f
  change (∫ z, f z ∂Measure.map (rotate (ι := ι)).toLinearMap volume) =
    ∫ z, f (rotate z) at heq
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at heq
  rw [← heq] at h
  exact nonneg_of_mul_nonneg_right h (abs_pos.mpr (inv_ne_zero hd))

public theorem integrable_rotate [Fintype ι] [DecidableEq ι]
    (f : ((Fin 4 × ι) → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun z => f (rotate z)) := by
  let e := (rotate (ι := ι)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hd : LinearMap.det (rotate (ι := ι)).toLinearMap ≠ 0 :=
    (rotate (ι := ι)).isUnit_det'.ne_zero
  change Integrable (f ∘ e)
  apply (e.measurableEmbedding.integrable_map_iff).1
  change Integrable f (Measure.map (rotate (ι := ι)).toLinearMap volume)
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd]
  exact hf.smul_measure ENNReal.ofReal_ne_top

end Phi44.Proofs.GHS
