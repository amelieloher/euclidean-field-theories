module

public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Lift.Twisted.Linearity
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Calculus

/-! Rotation covariance of lifted derivatives and divergence, L4086–L4094. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftOffset
open Bg Tools LiftTwisted
open Classical
noncomputable section

variable {G H : Type} {n : ℕ}

/-- Coordinate extraction is a linear map on skew generators (and on all endomorphisms). -/
def coord (a : RotPlane n) : (Amb n →L[ℝ] Amb n) →ₗ[ℝ] ℝ where
  toFun := liftPlaneCoord a
  map_add' A B := by rfl
  map_smul' c A := by rfl

theorem coord_plane (a b : RotPlane n) :
    coord a (planeGenerator b) = if a = b then 1 else 0 := by
  obtain ⟨⟨i,j⟩, hij⟩ := a
  obtain ⟨⟨k,l⟩, hkl⟩ := b
  change liftPlaneCoord ⟨(i,j),hij⟩ (planeGenerator ⟨(k,l),hkl⟩) = _
  simp only [liftPlaneCoord, spinMatrix, planeGenerator, spinGenerator, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, RCLike.conj_to_real, one_mul]
  change i < j at hij
  change k < l at hkl
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all [eq_comm] <;> omega

def conjCoeff (r : Amb n ≃ₗᵢ[ℝ] Amb n) (a b : RotPlane n) : ℝ :=
  coord a (r.conjStarAlgEquiv (planeGenerator b))

theorem conj_expand (r : Amb n ≃ₗᵢ[ℝ] Amb n) (b : RotPlane n) :
    ∑ a, conjCoeff r a b • planeGenerator a = r.conjStarAlgEquiv (planeGenerator b) :=
  LiftUncut.generator_of_coords _ (LiftUncut.generator_conj_skew r _
    (Harmonics.plane_skew b))

theorem conj_apply (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel G n → ℝ) (x : G)
    (a : RotPlane n) :
    liftConj r B (x,a) = ∑ b, conjCoeff r a b * B (x,b) := by
  change coord a (r.conjStarAlgEquiv (liftGenerator B x)) = _
  simp [liftGenerator, map_sum, map_smul, conjCoeff, mul_comm]

theorem conj_inverse (r : Amb n ≃ₗᵢ[ℝ] Amb n) (a b : RotPlane n) :
    ∑ j, conjCoeff r.symm a j * conjCoeff r j b = if a = b then 1 else 0 := by
  have he : r.symm.conjStarAlgEquiv (r.conjStarAlgEquiv (planeGenerator b)) =
      planeGenerator b := by
    ext1 v
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  have h := congrArg (coord a) he
  rw [← conj_expand r b] at h
  simpa [map_sum, map_smul, conjCoeff, mul_comm, coord_plane] using h

theorem single_conj_fixed (r : Amb n ≃ₗᵢ[ℝ] Amb n) (τ : RotPlane n)
    (hr : r.conjStarAlgEquiv (planeGenerator τ) = planeGenerator τ) (y : H) :
    liftConj r (Pi.single (y, τ) 1 : LiftLabel H n → ℝ) = Pi.single (y, τ) 1 := by
  funext α
  obtain ⟨z, a⟩ := α
  rw [conj_apply]
  by_cases hz : z = y
  · subst z
    simp [Pi.single_apply, conjCoeff, hr, coord_plane]
  · simp [hz]

section Derivatives

variable [Fintype G]

theorem basis_pullback (r : Amb n ≃ₗᵢ[ℝ] Amb n) (x : G) (a : RotPlane n)
    (F : Config G n → ℝ) (f : (G → Amb n) → ℝ)
    (hf : ContDiff ℝ 1 f) (he : ∀ q, f (ambientConfig q) = F q) (q : Config G n) :
    liftBasisDeriv (x,a) (fun p => F (rotConfig r p)) q =
      ∑ b, conjCoeff r b a * liftBasisDeriv (x,b) F (rotConfig r q) := by
  let R : (G → Amb n) →L[ℝ] (G → Amb n) :=
    ContinuousLinearMap.pi fun z =>
      r.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj z)
  have hR (p : Config G n) : R (ambientConfig p) = ambientConfig (rotConfig r p) := rfl
  have hF : F = fun p => f (ambientConfig p) := funext fun p => (he p).symm
  have he' : (fun p => F (rotConfig r p)) = fun p => (f ∘ R) (ambientConfig p) := by
    funext p
    rw [Function.comp_apply, hR, he]
  rw [he', liftBasisDeriv_eq_rotDeriv _ ((hf.comp R.contDiff).differentiable (by simp))]
  have h := RotationCovariance.proof n (fun _ : G => r) x (planeGenerator a) f hf
    (ambientConfig q)
  change rotDeriv x (planeGenerator a) (f ∘ R) (ambientConfig q) =
    rotDeriv x (r.conjStarAlgEquiv (planeGenerator a)) f
      (ambientConfig (rotConfig r q)) at h
  rw [h, ← conj_expand r a]
  simp_rw [hF, liftBasisDeriv_eq_rotDeriv _ (hf.differentiable (by simp))]
  unfold rotDeriv
  have hs :
      siteGenerator x (∑ b, conjCoeff r b a • planeGenerator b)
        (ambientConfig (rotConfig r q)) =
      ∑ b, conjCoeff r b a • siteGenerator x (planeGenerator b)
        (ambientConfig (rotConfig r q)) := by
    funext z
    by_cases hz : z = x
    · subst z
      simp [siteGenerator]
    · simp [siteGenerator, hz]
  rw [hs, map_sum]
  simp [map_smul]

theorem basis_weighted_sum {I : Type*} [Fintype I] (F : I → Config G n → ℝ)
    (hf : ∀ j, ∃ f : (G → Amb n) → ℝ, Differentiable ℝ f ∧
      ∀ q, f (ambientConfig q) = F j q) (c : I → ℝ) (α : LiftLabel G n)
    (q : Config G n) :
    liftBasisDeriv α (fun q => ∑ j, c j * F j q) q =
      ∑ j, c j * liftBasisDeriv α (F j) q := by
  choose f hs he using hf
  have e (j : I) : F j = fun q => f j (ambientConfig q) := funext fun q => (he j q).symm
  simp_rw [e]
  rw [show (fun q : Config G n => ∑ j, c j * f j (ambientConfig q)) =
    fun q => (fun u => ∑ j, c j * f j u) (ambientConfig q) from rfl,
    liftBasisDeriv_eq_rotDeriv α (Differentiable.fun_sum fun j _ => (hs j).const_mul _)]
  simp_rw [liftBasisDeriv_eq_rotDeriv α (hs _)]
  unfold rotDeriv
  rw [fderiv_fun_sum (fun j _ => (hs j _).const_mul _)]
  simp only [sum_apply, fderiv_const_mul (hs _ _), smul_apply, smul_eq_mul]

omit [Fintype G] in
theorem rotConfig_inverse (r : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config G n) :
    rotConfig r.symm (rotConfig r q) = q := by
  funext x
  apply Subtype.ext
  simp [rotConfig, rotSpin]

/-- The rotation coefficients and directional derivatives transform contragrediently. -/
theorem contract_pullback (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (B : LiftLabel G n → ℝ) (F : Config G n → ℝ)
    (f : (G → Amb n) → ℝ) (hf : ContDiff ℝ 1 f)
    (he : ∀ p, f (ambientConfig p) = F p) (q : Config G n) :
    (∑ a, liftConj r B a * liftBasisDeriv a F (rotConfig r q)) =
      ∑ b, B b * liftBasisDeriv b (fun p => F (rotConfig r p)) q := by
  simp only [Fintype.sum_prod_type, conj_apply, basis_pullback r _ _ F f hf he]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Divergence in rotation coordinates is invariant under simultaneous conjugation. -/
theorem divergence_rotate (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (B B' : Config G n → LiftLabel G n → ℝ)
    (hB : ∀ a, ∃ f : (G → Amb n) → ℝ, ContDiff ℝ 1 f ∧
      ∀ p, f (ambientConfig p) = B p a)
    (hB' : ∀ a, ∃ f : (G → Amb n) → ℝ, ContDiff ℝ 1 f ∧
      ∀ p, f (ambientConfig p) = B' p a)
    (he : ∀ p, B' (rotConfig r p) = liftConj r (B p))
    (q : Config G n) :
    (∑ a, liftBasisDeriv a (fun p => B' p a) (rotConfig r q)) =
      ∑ a, liftBasisDeriv a (fun p => B p a) q := by
  have hpull (x : G) (a : RotPlane n) :
      liftBasisDeriv (x,a) (fun p => B' p (x,a)) (rotConfig r q) =
        ∑ b, conjCoeff r.symm b a *
          liftBasisDeriv (x,b) (fun p => B' (rotConfig r p) (x,a)) q := by
    obtain ⟨f, hf, ef⟩ := hB' (x,a)
    let R : (G → Amb n) →L[ℝ] (G → Amb n) :=
      ContinuousLinearMap.pi fun z =>
        r.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj z)
    have := basis_pullback r.symm x a (fun p => B' (rotConfig r p) (x,a))
      (f ∘ R) (hf.comp R.contDiff) (fun p => ef (rotConfig r p)) (rotConfig r q)
    have hinv (p : Config G n) : rotConfig r (rotConfig r.symm p) = p :=
      rotConfig_inverse r.symm p
    simpa only [hinv, rotConfig_inverse] using this
  have hcoeff (x : G) (a b : RotPlane n) :
      liftBasisDeriv (x,b) (fun p => B' (rotConfig r p) (x,a)) q =
        ∑ c, conjCoeff r a c * liftBasisDeriv (x,b) (fun p => B p (x,c)) q := by
    simp_rw [he, conj_apply]
    exact basis_weighted_sum _ (fun c => by
      obtain ⟨f, hf, ef⟩ := hB (x,c)
      exact ⟨f, hf.differentiable (by simp), ef⟩) _ _ _
  simp only [Fintype.sum_prod_type, hpull, hcoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp [← mul_assoc, ← Finset.sum_mul, conj_inverse, ite_mul]

end Derivatives

section Fields

variable [Fintype G] [Fintype H]

/-- Smooth scalar invariance is inherited by a lifted derivative with a fixed array. -/
theorem along_rotate {U : LiftKernel G H n} (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (A : LiftLabel H n → ℝ) (hA : liftConj r A = A)
    (he : ∀ q V, U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r A =
      liftConj r (U q V *ᵥ A))
    {F : Config G n → Config H n → ℝ} (hF : Smooth F)
    (hInv : ∀ q V, F (rotConfig r q) (rotConfig r V) = F q V)
    (q : Config G n) (V : Config H n) :
    liftAlong U A F (rotConfig r q) (rotConfig r V) = liftAlong U A F q V := by
  obtain ⟨f, hf, ef⟩ := hF
  have hl := contract_pullback r (U q V *ᵥ A) (fun p => F p (rotConfig r V))
    (fun p => f (p, ambientConfig (rotConfig r V)))
    (hf.comp (contDiff_id.prodMk contDiff_const) |>.of_le (by simp))
    (fun p => ef p (rotConfig r V)) q
  have hr := contract_pullback r A (F (rotConfig r q))
    (fun v => f (ambientConfig (rotConfig r q), v))
    (hf.comp (contDiff_const.prodMk contDiff_id) |>.of_le (by simp))
    (fun v => ef (rotConfig r q) v) V
  simp_rw [hInv] at hl hr
  unfold liftAlong
  simp only [hA] at he hr
  rw [he, hl, hr]

/-- The negative divergence with a fixed invariant array is a rotation-invariant scalar. -/
theorem jointDiv_rotate {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (A : LiftLabel H n → ℝ) (hA : liftConj r A = A)
    (he : ∀ q V, U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r A =
      liftConj r (U q V *ᵥ A))
    {D : Config G n → Config H n → ℝ} (hD : Smooth D)
    (hInv : ∀ q V, D (rotConfig r q) (rotConfig r V) = D q V)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U A (rotConfig r q) (rotConfig r V) = liftJointDiv D U A q V := by
  have hAlong := along_rotate r A hA he hD hInv q V
  have hdiv := divergence_rotate r (fun p => U p V *ᵥ A)
    (fun p => U p (rotConfig r V) *ᵥ A) (fun a => by
      obtain ⟨f, hf, ef⟩ := coeff_smooth hU A a
      exact ⟨fun p => f (p, ambientConfig V),
        (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp), fun p => ef p V⟩)
    (fun a => by
      obtain ⟨f, hf, ef⟩ := coeff_smooth hU A a
      exact ⟨fun p => f (p, ambientConfig (rotConfig r V)),
        (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
        fun p => ef p (rotConfig r V)⟩)
    (fun p => by simpa only [hA] using he p V) q
  unfold liftJointDiv liftDiv
  simp only [Finset.sum_sub_distrib]
  unfold liftAlong at hAlong
  linarith

end Fields
end
end SigmaModel.LiftOffset
