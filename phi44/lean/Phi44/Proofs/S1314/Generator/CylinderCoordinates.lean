module

public import Phi44.Statements.S1314.Generator
public import Phi44.Proofs.S1314.Generator.CylinderIto
import Phi44.Proofs.P1.Grad.Adjoint

/-! Identification of the finite-coordinate Itô drift with the cylinder operator. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs.Generator

/-- A cylinder can be written on the coordinates in its support, even when its
original parametrization lists a spin more than once. -/
public theorem cylinder_euclidean {S : Finset Site} {F : Field → ℝ}
    (hF : IsBoundedSmoothCylinder F S) :
    ∃ f : EuclideanSpace ℝ S → ℝ, ContDiff ℝ ∞ f ∧
      (∃ D : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ D) ∧ F = f ∘ spinVec S := by
  obtain ⟨n, s, f, hs, hf, hb, rfl⟩ := hF
  let L : EuclideanSpace ℝ S →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) ⟨s i, hs i⟩
  obtain ⟨B, hB⟩ := hb 1 le_rfl
  refine ⟨f ∘ L, hf.comp L.contDiff, ⟨B * ‖L‖, fun z => ?_⟩, rfl⟩
  rw [fderiv_comp z (hf.differentiable (by simp) (L z)) L.differentiableAt, L.fderiv]
  exact ((fderiv ℝ f (L z)).opNorm_comp_le L).trans
    (mul_le_mul_of_nonneg_right (by simpa only [norm_iteratedFDeriv_one] using hB (L z)) (norm_nonneg _))

private theorem spinVec_update (S : Finset Site) (x : S) (φ : Field) (a : ℝ) :
    spinVec S (Function.update φ (x : Site) (φ x + a)) =
      spinVec S φ + a • EuclideanSpace.basisFun S ℝ x := by
  classical
  apply WithLp.ofLp_injective 2
  funext y
  change Function.update φ (x : Site) (φ x + a) y =
    φ y + a * EuclideanSpace.basisFun S ℝ x y
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases h : y = x
  · subst y
    simp only [Function.update_self, ite_true, mul_one]
  · have h' : (y : Site) ≠ x := fun e => h (Subtype.ext e)
    simp only [Function.update_of_ne h', ite_eq_right h, mul_zero, add_zero]

private theorem spinPartial_euclidean {S : Finset Site} {f : EuclideanSpace ℝ S → ℝ}
    (hf : Differentiable ℝ f) (x : S) (φ : Field) :
    spinPartial (f ∘ spinVec S) x φ = fderiv ℝ f (spinVec S φ) (EuclideanSpace.basisFun S ℝ x) := by
  unfold spinPartial
  simp only [Function.comp_apply, spinVec_update]
  let e := EuclideanSpace.basisFun S ℝ x
  have he : HasDerivAt (fun a : ℝ => spinVec S φ + a • e) e 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (spinVec S φ)
  exact ((hf (spinVec S φ)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he
    (by simp only [zero_smul, add_zero])).deriv

/-- The factor (sqrt{2}) in the driving noise gives a full coordinate trace in
the cylinder generator of paper line 4491. -/
public theorem ito_drift_eq_cylinderGenerator (S : Finset Site) (g : ℝ)
    (f : EuclideanSpace ℝ S → ℝ) (hf : ContDiff ℝ 2 f) (φ : Field) :
    itoCylinderDrift S (criticalMass g) g f φ =
      cylinderGenerator g S (f ∘ spinVec S) φ := by
  classical
  let e := EuclideanSpace.basisFun S ℝ
  have hdf := hf.differentiable (by norm_num)
  have hc := hf.fderiv_right (m := 1) (by norm_num)
  have h2 (x : S) : spinPartial (spinPartial (f ∘ spinVec S) x) x φ =
      fderiv ℝ (fderiv ℝ f) (spinVec S φ) (e x) (e x) := by
    let d (z : EuclideanSpace ℝ S) := fderiv ℝ f z (e x)
    have hsame : spinPartial (f ∘ spinVec S) x = d ∘ spinVec S :=
      funext (spinPartial_euclidean hdf x)
    have hd : Differentiable ℝ d := (hc.clm_apply contDiff_const).differentiable one_ne_zero
    rw [hsame, spinPartial_euclidean hd x]
    have h := (hc.differentiable one_ne_zero (spinVec S φ)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (e x) (spinVec S φ))
    change fderiv ℝ d (spinVec S φ) _ = _
    rw [h.fderiv]
    simp [e]
  unfold itoCylinderDrift cylinderGenerator
  let b := spinVec S (langevinDrift (criticalMass g) g φ)
  have he : fderiv ℝ f (spinVec S φ) b =
      ∑ i : S, langevinDrift (criticalMass g) g φ i * fderiv ℝ f (spinVec S φ) (e i) := by
    conv_lhs => rw [← e.sum_repr b]
    simp only [map_sum, map_smul, smul_eq_mul, e, EuclideanSpace.basisFun_repr, b, spinVec]
  rw [he, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro i _
  rw [h2 i, spinPartial_euclidean hdf i]
  unfold langevinDrift
  exact add_comm _ _

end Phi44.Proofs.Generator
