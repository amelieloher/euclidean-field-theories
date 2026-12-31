module

public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Calculus
public import SigmaModel.Proofs.Bg.Gauss2.Wedge.CoefficientIdentities
public import SigmaModel.Defs.Pin.History

/-! PinSourceDivergence, L4448–L4453. Rotation derivations on the ambient smooth
function algebra, with the sign convention of the physical bracket. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg
open scoped RealInnerProductSpace

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The algebra of smooth scalar functions of the ambient spin coordinates. -/
@[expose] def smoothAlgebra (X : Type) [Fintype X] (n : ℕ) : Subalgebra ℝ ((X → Amb n) → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ENat) f}
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ (⊤ : ENat) f at hf
    change ContDiff ℝ (⊤ : ENat) g at hg
    exact hf.mul hg
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ (⊤ : ENat) f at hf
    change ContDiff ℝ (⊤ : ENat) g at hg
    exact hf.add hg
  algebraMap_mem' := by
    intro r
    change ContDiff ℝ (⊤ : ENat) (fun _ : X → Amb n => r)
    exact contDiff_const

omit [DecidableEq X] in
theorem smoothAlgebra.contDiff (f : smoothAlgebra X n) :
    ContDiff ℝ (⊤ : ENat) f.1 := f.2

theorem smooth_rot (a : LiftLabel X n) (f : smoothAlgebra X n) :
    ContDiff ℝ (⊤ : ENat) (rotDeriv a.1 (planeGenerator a.2) f.1) := by
  exact ((smoothAlgebra.contDiff f).fderiv_right (by simp)).clm_apply
    (siteGenerator a.1 (planeGenerator a.2)).contDiff

/-- A single labelled rotation is a derivation of the smooth algebra. -/
@[expose] def rotationDerivation (a : LiftLabel X n) :
    Derivation ℝ (smoothAlgebra X n) (smoothAlgebra X n) where
  toFun f := ⟨rotDeriv a.1 (planeGenerator a.2) f.1, smooth_rot a f⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.1 + g.1) p _ = fderiv ℝ f.1 p _ + fderiv ℝ g.1 p _
    rw [fderiv_add ((smoothAlgebra.contDiff f).differentiable (by simp) p)
      ((smoothAlgebra.contDiff g).differentiable (by simp) p)]
    rfl
  map_smul' r f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (r • f.1) p _ = r • fderiv ℝ f.1 p _
    rw [fderiv_const_smul ((smoothAlgebra.contDiff f).differentiable (by simp) p)]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (fun _ : X → Amb n => (1 : ℝ)) p _ = 0
    simp
  leibniz' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.1 * g.1) p _ =
      f.1 p * fderiv ℝ g.1 p _ + g.1 p * fderiv ℝ f.1 p _
    rw [fderiv_mul ((smoothAlgebra.contDiff f).differentiable (by simp) p)
      ((smoothAlgebra.contDiff g).differentiable (by simp) p)]
    simp [smul_eq_mul]

omit [Fintype X] in
theorem basis_generator (a : LiftLabel X n) (x : X) :
    liftGenerator (pinBasis a) x = if x = a.1 then planeGenerator a.2 else 0 := by
  unfold liftGenerator
  by_cases h : x = a.1
  · subst x
    rw [ite_eq_left rfl, Finset.sum_eq_single a.2]
    · simp [pinBasis]
    · intro b _ hb
      have he : (a.1, b) ≠ a := fun e => hb (congrArg Prod.snd e)
      simp [pinBasis, he]
      exact zero_smul ℝ (planeGenerator b)
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    have he : (x, b) ≠ a := fun e => h (congrArg Prod.fst e)
    simp [pinBasis, he]
    exact zero_smul ℝ (planeGenerator b)

theorem commutator_skew (A B : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (hB : SpinSkew B) :
    SpinSkew (A * B - B * A) := by
  intro u v
  change inner ℝ (A (B u) - B (A u)) v = -inner ℝ u (A (B v) - B (A v))
  rw [inner_sub_left, inner_sub_right, hA, hB, hB, hA]
  ring

omit [Fintype X] [DecidableEq X] in
theorem comm_generator (A B : LiftLabel X n → ℝ) (x : X) :
    liftGenerator (pinComm A B) x =
      liftGenerator A x * liftGenerator B x - liftGenerator B x * liftGenerator A x := by
  unfold liftGenerator
  exact LiftUncut.generator_of_coords _ (commutator_skew _ _
    (LiftUncut.generator_skew A x) (LiftUncut.generator_skew B x))

private theorem sum_rotations (A : LiftLabel X n → ℝ) (f : (X → Amb n) → ℝ)
    (p : X → Amb n) :
    (∑ a, A a * rotDeriv a.1 (planeGenerator a.2) f p) =
      fderiv ℝ f p (fun x => liftGenerator A x (p x)) := by
  let v (a : LiftLabel X n) := siteGenerator a.1 (planeGenerator a.2) p
  have hv : (∑ a, A a • v a) = fun x => liftGenerator A x (p x) := by
    funext x
    simp only [v, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type,
      siteGenerator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply]
    rw [Finset.sum_eq_single x]
    · simp [liftGenerator, sum_apply, smul_apply]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [← hv, map_sum]
  simp [v, rotDeriv, map_smul, smul_eq_mul]

/-- Rotation derivations and commutator coefficients form the frame of L4337. -/
@[expose] def rotationFrame : CoefficientFrame (smoothAlgebra X n) (LiftLabel X n) where
  R := rotationDerivation
  c a b := pinComm (pinBasis a) (pinBasis b)
  c_antisymm := by
    intro a b l
    unfold pinComm
    rw [← neg_sub]
    rfl
  comm := by
    intro a b f
    apply Subtype.ext
    funext p
    change rotDeriv a.1 (planeGenerator a.2) (rotDeriv b.1 (planeGenerator b.2) f.1) p -
      rotDeriv b.1 (planeGenerator b.2) (rotDeriv a.1 (planeGenerator a.2) f.1) p = _
    have h := RotationCalculus.proof n a.1 b.1 (planeGenerator a.2)
      (planeGenerator b.2) f.1 ((smoothAlgebra.contDiff f).of_le (by simp)) p
    rw [h]
    have he : ∀ x, liftGenerator (pinComm (pinBasis a) (pinBasis b)) x =
        if x = a.1 ∧ x = b.1 then
          planeGenerator a.2 * planeGenerator b.2 -
            planeGenerator b.2 * planeGenerator a.2 else 0 := by
      intro x
      rw [comm_generator, basis_generator, basis_generator]
      by_cases ha : x = a.1 <;> by_cases hb : x = b.1 <;> simp_all
    have hs : ((↑(-∑ l, pinComm (pinBasis a) (pinBasis b) l •
        rotationDerivation l f) : (X → Amb n) → ℝ) p) =
        -∑ l, pinComm (pinBasis a) (pinBasis b) l *
          rotDeriv l.1 (planeGenerator l.2) f.1 p := by
      simp [rotationDerivation, smul_eq_mul]
    rw [hs, sum_rotations]
    by_cases hab : a.1 = b.1
    · rw [ite_eq_left hab]
      unfold rotDeriv
      rw [← map_neg]
      congr 1
      funext x
      change _ = -(liftGenerator (pinComm (pinBasis a) (pinBasis b)) x (p x))
      rw [he]
      by_cases hx : x = a.1
      · simp [hx, hab, siteGenerator, sub_apply, mul_apply_eq_comp]
      · simp [hx, siteGenerator]
    · rw [ite_eq_right hab]
      have hzero : (fun x => liftGenerator (pinComm (pinBasis a) (pinBasis b)) x (p x)) = 0 := by
        funext x
        rw [he, ite_eq_right (fun h => hab (h.1.symm.trans h.2))]
        simp
      rw [hzero, map_zero, neg_zero]

omit [Fintype X] in
theorem pinComm_expansion (A B : LiftLabel X n → ℝ) (x : LiftLabel X n)
    [Fintype X] :
    pinComm A B x = ∑ a, ∑ b, pinComm (pinBasis a) (pinBasis b) x * (A a * B b) := by
  have hgen (C : LiftLabel X n → ℝ) :
      liftGenerator C x.1 = ∑ a, C a • liftGenerator (pinBasis a) x.1 := by
    simp_rw [basis_generator]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x.1]
    · simp [liftGenerator]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right (Ne.symm hy)]
      change C (y,b) • (0 : Amb n →L[ℝ] Amb n) = 0
      ext1 v
      simp
    · simp
  let P : (Amb n →L[ℝ] Amb n) →ₗ[ℝ] ℝ :=
    { toFun := liftPlaneCoord x.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  unfold pinComm
  change P (liftGenerator A x.1 * liftGenerator B x.1 -
    liftGenerator B x.1 * liftGenerator A x.1) = _
  let G (a : LiftLabel X n) := liftGenerator (pinBasis a) x.1
  have hmul (C E : LiftLabel X n → ℝ) :
      P (liftGenerator C x.1 * liftGenerator E x.1) =
        ∑ a, ∑ b, C a * E b * P (G a * G b) := by
    rw [hgen C, hgen E, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    have he : (C a • G a) * (E b • G b) = (C a * E b) • (G a * G b) := by
      ext1 v
      change C a • G a (E b • G b v) = (C a * E b) • G a (G b v)
      rw [map_smul, smul_smul]
    change P ((C a • G a) * (E b • G b)) = _
    rw [he, map_smul, smul_eq_mul]
  rw [map_sub, hmul A B, hmul B A]
  rw [Finset.sum_comm (f := fun a b => B a * A b * P (G a * G b))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  change _ = P (G a * G b - G b * G a) * _
  rw [map_sub]
  ring

end

end SigmaModel.PinSourceDivergenceProof





