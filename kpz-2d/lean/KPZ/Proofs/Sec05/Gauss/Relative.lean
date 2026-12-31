module

public import KPZ.Proofs.Sec05.Gauss.Config
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
Relative coordinates for distinct pairs. A linear right inverse allows the divergence
in the configuration space to be computed in the two relative coordinates.
-/

open Filter MeasureTheory WithLp

namespace KPZ

/-- Relative displacement of the ordered representatives of a pair of positions. -/
@[expose] public noncomputable def gaussPairDisplacement {n : ℕ} (i j : Fin n) :
    GaussianConfigSpace n →L[ℝ] Plane :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Plane) i - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Plane) j

@[simp]
public theorem gaussPairDisplacement_apply {n : ℕ} (i j : Fin n)
    (X : GaussianConfigSpace n) : gaussPairDisplacement i j X = X i - X j := rfl

private theorem gauss_pair_endpoint {n : ℕ} {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) (h : (i, j) ≠ (k, l)) :
    i ≠ k ∧ i ≠ l ∨ j ≠ k ∧ j ≠ l := by
  by_contra hn
  push Not at hn
  rcases eq_or_ne i k with hik | hik
  · have hjk : j ≠ k := fun he => (ne_of_lt hij) (hik.trans he.symm)
    exact h (Prod.ext hik (hn.2 hjk))
  · have h' := hn.1 hik
    subst l
    have hjk : j ≠ k := ne_of_gt (hkl.trans hij)
    exact (ne_of_lt hij) (hn.2 hjk).symm

private theorem gauss_single_first {n : ℕ} {i j k l : Fin n} (hij : i < j)
    (hkl : k < l) (h : (i, j) ≠ (k, l)) (z : Plane) :
    ∃ X : GaussianConfigSpace n,
      gaussPairDisplacement i j X = z ∧ gaussPairDisplacement k l X = 0 := by
  classical
  rcases gauss_pair_endpoint hij hkl h with ⟨hik, hil⟩ | ⟨hjk, hjl⟩
  · refine ⟨PiLp.single 2 i z, ?_, ?_⟩
    · simp [PiLp.single_eq_of_ne, (ne_of_lt hij).symm]
    · simp [PiLp.single_eq_of_ne, hik.symm, hil.symm]
  · refine ⟨PiLp.single 2 j (-z), ?_, ?_⟩
    · simp [PiLp.single_eq_of_ne, ne_of_lt hij]
    · simp [PiLp.single_eq_of_ne, hjk.symm, hjl.symm]

/-- Two distinct pair displacements admit a linear right inverse, including for
pairs with one common position. -/
public theorem gauss_pair_displacement_rightInverse {n : ℕ} {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) (h : (i, j) ≠ (k, l)) :
    ∃ L : (Plane × Plane) →L[ℝ] GaussianConfigSpace n,
      Function.RightInverse L ((gaussPairDisplacement i j).prod (gaussPairDisplacement k l)) := by
  let D := (gaussPairDisplacement i j).prod (gaussPairDisplacement k l)
  have hD : Function.Surjective D := by
    rintro ⟨z, w⟩
    obtain ⟨X, hX, hX'⟩ := gauss_single_first hij hkl h z
    obtain ⟨Y, hY, hY'⟩ := gauss_single_first hkl hij h.symm w
    refine ⟨X + Y, ?_⟩
    rw [map_add]
    change (gaussPairDisplacement i j X, gaussPairDisplacement k l X) +
      (gaussPairDisplacement i j Y, gaussPairDisplacement k l Y) = (z, w)
    simp only [hX, hX', hY, hY', Prod.mk_add_mk, add_zero, zero_add]
  obtain ⟨L, hL⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  refine ⟨L.toContinuousLinearMap, fun x => ?_⟩
  exact LinearMap.congr_fun hL x

section Divergence

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Divergence as the trace of the derivative. -/
@[expose] public noncomputable def gaussDivergence (B : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ B x).toLinearMap

/-- Lifting a vector field with a linear right inverse preserves its divergence
in the relative coordinates. -/
public theorem gauss_divergence_lift (D : E →L[ℝ] F) (L : F →L[ℝ] E)
    (hL : Function.RightInverse L D) (B : F → F) (c : F) (x : E)
    (hB : DifferentiableAt ℝ B (D x - c)) :
    gaussDivergence (fun y => L (B (D y - c))) x =
      gaussDivergence B (D x - c) := by
  have hd := D.hasFDerivAt.sub_const c (x := x)
  have hcomp := L.hasFDerivAt.comp x (hB.hasFDerivAt.comp x hd)
  have hDL : D.toLinearMap.comp L.toLinearMap = LinearMap.id := LinearMap.ext hL
  unfold gaussDivergence
  have hf : fderiv ℝ (fun y => L (B (D y - c))) x =
      L.comp ((fderiv ℝ B (D x - c)).comp D) := hcomp.fderiv
  rw [hf]
  change LinearMap.trace ℝ E (L.toLinearMap.comp
    ((fderiv ℝ B (D x - c)).toLinearMap.comp D.toLinearMap)) = _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hDL, LinearMap.comp_id]

end Divergence

end KPZ
