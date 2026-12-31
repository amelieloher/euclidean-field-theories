module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Statements.Sec05.Gauss
public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Gaussian.GaussianLaw
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Scalar coordinates of the Gaussian bridge measure

The plane law with density `heatKernel 1` is the standard two-dimensional Gaussian.
Reindexing the independent scalar coordinates permits Gaussian integration by parts
in Step 1 of Proposition 5.6.
-/

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal

namespace KPZ.Kernel

private theorem stdGaussianConfig_eq_pi (n : ℕ) :
    stdGaussianConfig n = Measure.pi (fun _ : Fin n => stdGaussian Plane) := by
  unfold stdGaussianConfig
  simp only [KPZ.heatKernel_one_withDensity]

public theorem stdGaussianConfig_probability (n : ℕ) : IsProbabilityMeasure (stdGaussianConfig n) := by
  rw [stdGaussianConfig_eq_pi]
  infer_instance

@[expose] public noncomputable def scalarCoordinates (n : ℕ) :
    (Fin n → Plane) ≃L[ℝ] (Fin (n * 2) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun Y k => Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun x i => toLp 2 fun j => x (finProdFinEquiv (i, j))
      left_inv := fun Y => funext fun i => by ext j; simp
      right_inv := fun x => funext fun k => by
        change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
        rw [Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] public theorem scalarCoordinates_apply {n : ℕ} (Y : Fin n → Plane) (k : Fin (n * 2)) :
    scalarCoordinates n Y k = Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp] public theorem scalarCoordinates_symm_apply {n : ℕ} (x : Fin (n * 2) → ℝ)
    (i : Fin n) (j : Fin 2) :
    ((scalarCoordinates n).symm x) i j = x (finProdFinEquiv (i, j)) := rfl

/-- All scalar coordinates are independent with the standard normal law. -/
public theorem scalarCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (scalarCoordinates n) (stdGaussianConfig n)
      (Ehrhard.Gaussian.standardGaussianMeasure (n * 2)) := by
  classical
  refine ⟨(scalarCoordinates n).continuous.measurable, ?_⟩
  rw [Ehrhard.Gaussian.standardGaussianMeasure, stdGaussianConfig_eq_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  let e := scalarCoordinates n
  let S (i : Fin n) : Set Plane := {y | ∀ j, y j ∈ s (finProdFinEquiv (i, j))}
  have hS (i : Fin n) : MeasurableSet (S i) := by
    have hset : S i = ⋂ j : Fin 2, (fun y : Plane => y j) ⁻¹' s (finProdFinEquiv (i, j)) := by
      ext y
      simp [S]
    rw [hset]
    exact MeasurableSet.iInter fun j => (hs _).preimage (by fun_prop)
  have he : e ⁻¹' univ.pi s = univ.pi S := by
    ext x
    simp only [mem_preimage, mem_univ_pi, S, mem_ofPred_eq, e, scalarCoordinates_apply]
    constructor
    · intro h i j
      simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i, j))
    · intro h k
      have hk : finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) = k :=
        Equiv.apply_symm_apply finProdFinEquiv k
      have h' := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      rw [hk] at h'
      exact h'
  change Measure.map e _ (univ.pi s) = _
  rw [Measure.map_apply e.continuous.measurable (MeasurableSet.univ_pi hs), he, Measure.pi_pi]
  have h (i : Fin n) : stdGaussian Plane (S i) =
      ∏ j : Fin 2, gaussianReal 0 1 (s (finProdFinEquiv (i, j))) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (hS i)]
    rw [show (toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' S i =
      univ.pi (fun j => s (finProdFinEquiv (i, j))) by ext x; simp [S]]
    exact Measure.pi_pi _ _
  simp_rw [h]
  rw [← Fintype.prod_prod_type (fun p : Fin n × Fin 2 => gaussianReal 0 1 (s (finProdFinEquiv p)))]
  exact finProdFinEquiv.prod_comp (fun j => gaussianReal 0 1 (s j))

public theorem stdGaussianConfig_isGaussian (n : ℕ) : IsGaussian (stdGaussianConfig n) := by
  let e := scalarCoordinates n
  let μ := Ehrhard.Gaussian.standardGaussianMeasure (n * 2)
  have h := (scalarCoordinates_measurePreserving n).map_eq
  change (stdGaussianConfig n).map e = μ at h
  have he : (μ.map e.symm) = stdGaussianConfig n := by
    rw [← h, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp [Function.comp_def, e.symm_apply_apply, Measure.map_id']
  rw [← he]
  let : IsGaussian μ := Ehrhard.Gaussian.isGaussian_standardGaussianMeasure _
  exact isGaussian_map_equiv e.symm

end KPZ.Kernel
