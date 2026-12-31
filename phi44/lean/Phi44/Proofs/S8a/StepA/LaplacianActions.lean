module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.BlockActions
public import Phi44.Proofs.S8a.StepA.OutputSymmetry
import Phi44.Proofs.S8a.StepA.ReferenceSymmetry
import Phi44.Proofs.S7b.Mix.Reference

/-!
# Lattice symmetry of the mass direction

The nearest-neighbor Laplacian preserves the axes and their reflections
in the block correspondence. This gives the symmetry needed when
subtracting the fitted quadratic in paper lines 1863–1865.
-/

open Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem stepA_axis_add {σ : Equiv.Perm (Fin 4)} (x : TorusSite N) (k : Fin 4) :
    stepA_axisEquiv σ (x + unitSite k) = stepA_axisEquiv σ x + unitSite (σ.symm k) := by
  funext j
  have he : σ j = k ↔ j = σ.symm k := σ.eq_symm_apply.symm
  simp only [stepA_axisEquiv, Equiv.coe_fn_mk, Function.comp_apply, Pi.add_apply,
    unitSite, Pi.single_apply, he]

omit [NeZero N] in
private theorem stepA_axis_sub {σ : Equiv.Perm (Fin 4)} (x : TorusSite N) (k : Fin 4) :
    stepA_axisEquiv σ (x - unitSite k) = stepA_axisEquiv σ x - unitSite (σ.symm k) := by
  funext j
  have he : σ j = k ↔ j = σ.symm k := σ.eq_symm_apply.symm
  simp only [stepA_axisEquiv, Equiv.coe_fn_mk, Function.comp_apply, Pi.sub_apply,
    unitSite, Pi.single_apply, he]

omit [NeZero N] in
private theorem stepA_lap_axis (σ : Equiv.Perm (Fin 4)) :
    (laplacian N).submatrix (stepA_axisEquiv σ) (stepA_axisEquiv σ) = laplacian N := by
  ext x y
  let e : TorusSite N ≃ TorusSite N := stepA_axisEquiv σ
  have hplus (k : Fin 4) : e y = e x + unitSite k ↔ y = x + unitSite (σ k) := by
    have h := stepA_axis_add (σ := σ) x (σ k)
    rw [σ.symm_apply_apply] at h
    change e y = e x + unitSite k ↔ _
    rw [← h, e.injective.eq_iff]
  have hminus (k : Fin 4) : e y = e x - unitSite k ↔ y = x - unitSite (σ k) := by
    have h := stepA_axis_sub (σ := σ) x (σ k)
    rw [σ.symm_apply_apply] at h
    change e y = e x - unitSite k ↔ _
    rw [← h, e.injective.eq_iff]
  change laplacian N (e x) (e y) = _
  simp only [laplacian, Matrix.of_apply, hplus, hminus, e.injective.eq_iff]
  rw [Equiv.sum_comp σ (fun k => ((if y = x + unitSite k then (1 : ℝ) else 0) +
    if y = x - unitSite k then 1 else 0))]

omit [NeZero N] in
private theorem stepA_reflect_add (i : Fin 4) (x y : TorusSite N) :
    stepA_reflect i (x + y) = stepA_reflect i x + stepA_reflect i y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [stepA_reflect, add_comm]
  · simp [stepA_reflect, Function.update_of_ne hj]

omit [NeZero N] in
private theorem stepA_reflect_sub (i : Fin 4) (x y : TorusSite N) :
    stepA_reflect i (x - y) = stepA_reflect i x - stepA_reflect i y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [stepA_reflect, add_comm, sub_eq_add_neg]
  · simp [stepA_reflect, Function.update_of_ne hj]

omit [NeZero N] in
private theorem stepA_reflect_unit (i k : Fin 4) :
    stepA_reflect i (unitSite k : TorusSite N) = if i = k then -unitSite k else unitSite k := by
  funext j
  by_cases hi : i = k
  · subst k
    by_cases hj : j = i
    · subst j
      simp [stepA_reflect, unitSite]
    · simp [stepA_reflect, unitSite, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  · by_cases hj : j = i
    · subst j
      simp [stepA_reflect, unitSite, hi]
    · simp [stepA_reflect, hi, Function.update_of_ne hj]

omit [NeZero N] in
private theorem stepA_lap_reflect (i : Fin 4) :
    (laplacian N).submatrix (stepA_reflectEquiv i) (stepA_reflectEquiv i) = laplacian N := by
  ext x y
  let e : TorusSite N ≃ TorusSite N := stepA_reflectEquiv i
  have hl (k : Fin 4) :
      ((if e y = e x + unitSite k then (1 : ℝ) else 0) + (if e y = e x - unitSite k then 1 else 0)) =
      (if y = x + unitSite k then 1 else 0) + (if y = x - unitSite k then 1 else 0) := by
    have hplus : e (x + unitSite k) = e x + (if i = k then -unitSite k else unitSite k) := by
      change stepA_reflect i (x + unitSite k) = stepA_reflect i x + _
      rw [stepA_reflect_add, stepA_reflect_unit]
    have hminus : e (x - unitSite k) = e x - (if i = k then -unitSite k else unitSite k) := by
      change stepA_reflect i (x - unitSite k) = stepA_reflect i x - _
      rw [stepA_reflect_sub, stepA_reflect_unit]
    by_cases hk : i = k
    · simp only [ite_eq_left hk, ← sub_eq_add_neg, sub_neg_eq_add] at hplus hminus
      simp only [← hminus, ← hplus, e.injective.eq_iff, add_comm]
    · simp only [ite_eq_right hk] at hplus hminus
      simp only [← hplus, ← hminus, e.injective.eq_iff]
  change laplacian N (e x) (e y) = _
  simp only [laplacian, Matrix.of_apply, hl, e.injective.eq_iff]

/-- Symmetries of the mass quadratic used to apply the expansion lemma
to the energy with mass coordinate zero. -/
public theorem stepA_massQuad_lattice (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    IsLatticeSymmetric (massQuad b m N ν t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a φ
    apply stepA_massQuad_equiv (Equiv.addRight a)
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight, refInvDerivT, Matrix.of_apply]
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall fun t' => mix_refPrecision_isConvolution b m ν t' a x y
  · intro σ φ
    let e : TorusSite N ≃ TorusSite N := stepA_axisEquiv σ
    let e₀ : TorusSite (b ^ m * N) ≃ TorusSite (b ^ m * N) := stepA_axisEquiv σ
    have hB : (blockAvg (b ^ m) N).submatrix e e₀ = blockAvg (b ^ m) N := by
      ext y x
      exact stepA_block_permute σ y x
    exact stepA_massQuad_equiv e ν t (stepA_massDirection_equiv e e₀ hB (stepA_lap_axis σ) ν t) φ
  · intro i φ
    let e : TorusSite N ≃ TorusSite N := stepA_reflectEquiv i
    let e₀ : TorusSite (b ^ m * N) ≃ TorusSite (b ^ m * N) := stepA_reflectEquiv i
    have hB : (blockAvg (b ^ m) N).submatrix e e₀ = blockAvg (b ^ m) N := by
      ext y x
      exact stepA_block_reflect i y x
    exact stepA_massQuad_equiv e ν t (stepA_massDirection_equiv e e₀ hB (stepA_lap_reflect i) ν t) φ

/-- The precision preserves the site permutations used for lattice
symmetry. The statement is uniform in the mass so it also applies to
the precision's mass derivative. -/
public theorem stepA_precision_lattice (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    (∀ a : TorusSite N, ((refCov b m N ν t)⁻¹).submatrix (Equiv.addRight a) (Equiv.addRight a) =
      (refCov b m N ν t)⁻¹) ∧
    (∀ σ : Equiv.Perm (Fin 4), ((refCov b m N ν t)⁻¹).submatrix (stepA_axisEquiv σ) (stepA_axisEquiv σ) =
      (refCov b m N ν t)⁻¹) ∧
    ∀ i : Fin 4, ((refCov b m N ν t)⁻¹).submatrix (stepA_reflectEquiv i) (stepA_reflectEquiv i) =
      (refCov b m N ν t)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    ext x y
    exact mix_refPrecision_isConvolution b m ν t a x y
  · intro σ
    let e : TorusSite N ≃ TorusSite N := stepA_axisEquiv σ
    let e₀ : TorusSite (b ^ m * N) ≃ TorusSite (b ^ m * N) := stepA_axisEquiv σ
    have hB : (blockAvg (b ^ m) N).submatrix e e₀ = blockAvg (b ^ m) N := by
      ext y x
      exact stepA_block_permute σ y x
    rw [← inv_submatrix_equiv, stepA_reference_equiv e e₀ hB (stepA_lap_axis σ)]
  · intro i
    let e : TorusSite N ≃ TorusSite N := stepA_reflectEquiv i
    let e₀ : TorusSite (b ^ m * N) ≃ TorusSite (b ^ m * N) := stepA_reflectEquiv i
    have hB : (blockAvg (b ^ m) N).submatrix e e₀ = blockAvg (b ^ m) N := by
      ext y x
      exact stepA_block_reflect i y x
    rw [← inv_submatrix_equiv, stepA_reference_equiv e e₀ hB (stepA_lap_reflect i)]

end Phi44.Proofs
