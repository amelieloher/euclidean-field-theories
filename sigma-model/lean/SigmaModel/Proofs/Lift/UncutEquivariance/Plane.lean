module

public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Reflection

/-! Algebra of the rotation-plane coefficients, used at L4011–L4014. -/

public section

open scoped RealInnerProductSpace
namespace SigmaModel.LiftUncut

open Bg

variable {n : ℕ}

theorem spinGenerator_skew (e v : Amb n) : SpinSkew (spinGenerator e v) := by
  intro u w
  simp [spinGenerator, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e u, real_inner_comm v u,
    real_inner_comm w v, real_inner_comm w e]
  ring

theorem generator_skew {X : Type*} (a : LiftLabel X n → ℝ) (x : X) :
    SpinSkew (liftGenerator a x) := by
  intro u v
  simp only [liftGenerator, sum_apply, smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  simp_rw [show ∀ t : RotPlane n, inner ℝ (planeGenerator t u) v =
    -inner ℝ u (planeGenerator t v) from fun t => Bg.Harmonics.plane_skew t u v,
    mul_neg, Finset.sum_neg_distrib]

theorem generator_conj_skew (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    SpinSkew (r.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp r.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  intro u v
  change inner ℝ (r (A (r.symm u))) v = -inner ℝ u (r (A (r.symm v)))
  rw [← r.apply_symm_apply u, ← r.apply_symm_apply v]
  simp only [LinearIsometryEquiv.symm_apply_apply, r.inner_map_map]
  exact hA _ _

private theorem skew_entry (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (i j : Fin n) :
    spinMatrix A i j = -spinMatrix A j i := by
  simpa [spinMatrix, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    using hA (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private theorem plane_entry (a : RotPlane n) (i j : Fin n) :
    spinMatrix (planeGenerator a) i j =
      (if a.val = (j, i) then 1 else 0) - (if a.val = (i, j) then 1 else 0) := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := a
  simp only [spinMatrix, planeGenerator, spinGenerator, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have h₁ : (a = j) ↔ j = a := eq_comm
  have h₂ : (b = i) ↔ i = b := eq_comm
  have h₃ : (b = j) ↔ j = b := eq_comm
  have h₄ : (a = i) ↔ i = a := eq_comm
  simp only [Prod.mk.injEq, h₁, h₂, h₃, h₄, RCLike.conj_to_real, one_mul,
    ite_mul, zero_mul, ite_and]
  congr 1
  rw [← ite_and, ← ite_and]
  simp only [and_comm]

/-- Reconstruct a skew endomorphism from its strictly lower triangular entries. -/
theorem generator_of_coords (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    ∑ a : RotPlane n, liftPlaneCoord a A • planeGenerator a = A := by
  classical
  apply (show Function.Injective (spinMatrix (n := n)) from fun B C h => by
    rw [← Shortest.spinMatrix_toContinuousLinearMap B,
      ← Shortest.spinMatrix_toContinuousLinearMap C, h])
  ext i j
  change (∑ a : RotPlane n, liftPlaneCoord a A • planeGenerator a)
      (EuclideanSpace.single j 1) i = spinMatrix A i j
  change (EuclideanSpace.proj i) ((∑ a : RotPlane n, liftPlaneCoord a A • planeGenerator a)
    (EuclideanSpace.single j 1)) = _
  simp only [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
  change ∑ a : RotPlane n, liftPlaneCoord a A * spinMatrix (planeGenerator a) i j = _
  simp only [plane_entry, mul_sub, Finset.sum_sub_distrib]
  rcases lt_trichotomy j i with hij | he | hji
  · let a : RotPlane n := ⟨(j, i), hij⟩
    have hp : ∀ b : RotPlane n, b.val = (j, i) ↔ b = a :=
      fun b => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have hn : ∀ b : RotPlane n, b.val ≠ (i, j) := by
      intro b h
      have hh := b.property
      rw [h] at hh
      exact (not_lt_of_ge hij.le) hh
    simp [hp, hn, liftPlaneCoord, a, mul_ite]
  · subst i
    have he : spinMatrix A j j = 0 := by linarith [skew_entry A hA j j]
    simp [he]
  · let a : RotPlane n := ⟨(i, j), hji⟩
    have hp : ∀ b : RotPlane n, b.val = (i, j) ↔ b = a :=
      fun b => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have hn : ∀ b : RotPlane n, b.val ≠ (j, i) := by
      intro b h
      have hh := b.property
      rw [h] at hh
      exact (not_lt_of_ge hji.le) hh
    simp [hp, hn, liftPlaneCoord, a, mul_ite, skew_entry A hA i j]

theorem generator_liftConj {X : Type*} (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (a : LiftLabel X n → ℝ) (x : X) :
    liftGenerator (liftConj r a) x =
      r.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((liftGenerator a x).comp r.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  let T := r.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((liftGenerator a x).comp r.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  change ∑ τ : RotPlane n, liftPlaneCoord τ T • planeGenerator τ = T
  exact generator_of_coords T (generator_conj_skew r _ (generator_skew a x))

theorem spinGenerator_rotate (r : Amb n ≃ₗᵢ[ℝ] Amb n) (u v : Amb n) :
    spinGenerator (r u) (r v) =
      r.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((spinGenerator u v).comp r.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext1 w
  change inner ℝ (r u) w • r v - inner ℝ (r v) w • r u =
    r (inner ℝ u (r.symm w) • v - inner ℝ v (r.symm w) • u)
  rw [← r.apply_symm_apply w, map_sub, map_smul, map_smul, r.inner_map_map, r.inner_map_map]
  simp

end SigmaModel.LiftUncut
