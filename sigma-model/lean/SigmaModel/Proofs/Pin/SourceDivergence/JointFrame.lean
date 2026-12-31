module

public import SigmaModel.Proofs.Pin.SourceDivergence.RotationFrame
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Statements.Lift.Moments

/-! PinSourceDivergence, L4436–L4453. Joint rotation frame on the two levels. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg
open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev JointAlgebra (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) :=
  smoothAlgebra (X ⊕ Y) n

-- Instance caches: searches through the subalgebra coercion are expensive.
private instance : AddCommGroup (JointAlgebra X Y n) := inferInstance
private instance : Module ℝ (JointAlgebra X Y n) := inferInstance

@[expose] def jointTrace (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) : ℝ :=
  f.1 (ambientConfig (Sum.elim q V))

private theorem joint_deriv_left [DecidableEq X] [DecidableEq Y]
    (a : LiftLabel X n) (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) :
    liftBasisDeriv a (fun r => jointTrace f r V) q =
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inl a.1,a.2) f) q V := by
  let R := planeGenerator a.2
  let γ (t : ℝ) := ambientConfig (Sum.elim
    (LocFreeMoment.rotateSite a.1 R (Harmonics.plane_skew a.2) t q) V)
  have hγ : HasDerivAt γ (siteGenerator (Sum.inl a.1) R
      (ambientConfig (Sum.elim q V))) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    cases x with
    | inl x =>
      have h := LocFreeMoment.hasDerivAt_ambientRotate a.1 R (Harmonics.plane_skew a.2) q
      have he := (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n).hasFDerivAt
        |>.comp_hasDerivAt 0 h
      convert he using 1
      · rfl
      · by_cases hx : x = a.1 <;> simp [siteGenerator, hx, ambientConfig]
    | inr x =>
      simpa [γ, ambientConfig, siteGenerator] using
        (hasDerivAt_const (0 : ℝ) (V x : Amb n))
  have hzero : γ 0 = ambientConfig (Sum.elim q V) := by
    simp [γ, LocFreeMoment.rotateSite_zero]
  have hf := (smoothAlgebra.contDiff f).differentiable (by simp) (γ 0)
  have hd := hf.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hzero] at hd
  apply LocFreeMoment.locWordDeriv_eq_of_hasDeriv a.1 R (Harmonics.plane_skew a.2)
  simpa [jointTrace, rotationDerivation, rotDeriv, γ, R, Function.comp_def] using hd

private theorem joint_deriv_right [DecidableEq X] [DecidableEq Y]
    (a : LiftLabel Y n) (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) :
    liftBasisDeriv a (jointTrace f q) V =
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inr a.1,a.2) f) q V := by
  let R := planeGenerator a.2
  let γ (t : ℝ) := ambientConfig (Sum.elim q
    (LocFreeMoment.rotateSite a.1 R (Harmonics.plane_skew a.2) t V))
  have hγ : HasDerivAt γ (siteGenerator (Sum.inr a.1) R
      (ambientConfig (Sum.elim q V))) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    cases x with
    | inl x =>
      simpa [γ, ambientConfig, siteGenerator] using
        (hasDerivAt_const (0 : ℝ) (q x : Amb n))
    | inr x =>
      have h := LocFreeMoment.hasDerivAt_ambientRotate a.1 R (Harmonics.plane_skew a.2) V
      have he := (ContinuousLinearMap.proj x : (Y → Amb n) →L[ℝ] Amb n).hasFDerivAt
        |>.comp_hasDerivAt 0 h
      convert he using 1
      · rfl
      · by_cases hx : x = a.1 <;> simp [siteGenerator, hx, ambientConfig]
  have hzero : γ 0 = ambientConfig (Sum.elim q V) := by
    simp [γ, LocFreeMoment.rotateSite_zero]
  have hf := (smoothAlgebra.contDiff f).differentiable (by simp) (γ 0)
  have hd := hf.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hzero] at hd
  apply LocFreeMoment.locWordDeriv_eq_of_hasDeriv a.1 R (Harmonics.plane_skew a.2)
  simpa [jointTrace, rotationDerivation, rotDeriv, γ, R, Function.comp_def] using hd

variable [DecidableEq X] [DecidableEq Y]

/-- Evaluation of a smooth ambient function on the joint spin product. -/
def jointEval (q : Config X n) (V : Config Y n) : JointAlgebra X Y n →ₐ[ℝ] ℝ where
  toFun := fun f => jointTrace f q V
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem sum_joint {E : Type*} [AddCommMonoid E]
    (f : LiftLabel (X ⊕ Y) n → E) :
    ∑ a, f a = (∑ a : LiftLabel X n, f (Sum.inl a.1,a.2)) +
      ∑ a : LiftLabel Y n, f (Sum.inr a.1,a.2) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- Joint rotation coefficients from a smooth matrix of the lift. -/
def jointLift (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A : LiftLabel Y n → ℝ) (a : LiftLabel (X ⊕ Y) n) : JointAlgebra X Y n :=
  match a with
  | (Sum.inl x,τ) => ∑ b, A b • U (x,τ) b
  | (Sum.inr y,τ) => algebraMap ℝ _ (A (y,τ))

@[expose] def kernelTrace (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n) :
    LiftKernel X Y n := fun q V => Matrix.of fun a b => jointTrace (U a b) q V

omit [DecidableEq X] [DecidableEq Y] in
private theorem lift_left (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) (a : LiftLabel X n) :
    jointTrace (jointLift U A (Sum.inl a.1,a.2)) q V = (kernelTrace U q V *ᵥ A) a := by
  change jointEval q V (∑ b, A b • U a b) = _
  simp only [map_sum, map_smul, smul_eq_mul, kernelTrace, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

omit [DecidableEq X] [DecidableEq Y] in
private theorem lift_right (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) (a : LiftLabel Y n) :
    jointTrace (jointLift U A (Sum.inr a.1,a.2)) q V = A a := rfl

private theorem trace_along (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A : LiftLabel Y n → ℝ) (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) :
    jointTrace ((rotationFrame (X := X ⊕ Y) (n := n)).along (jointLift U A) f) q V =
      liftAlong (kernelTrace U) A (jointTrace f) q V := by
  change jointEval q V ((rotationFrame (X := X ⊕ Y) (n := n)).along (jointLift U A) f) = _
  rw [CoefficientFrame.along, map_sum, sum_joint]
  simp only [map_mul]
  change (∑ a : LiftLabel X n, jointTrace (jointLift U A (Sum.inl a.1,a.2)) q V *
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inl a.1,a.2) f) q V) +
    (∑ a : LiftLabel Y n, jointTrace (jointLift U A (Sum.inr a.1,a.2)) q V *
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inr a.1,a.2) f) q V) = _
  simp only [lift_left, lift_right, ← joint_deriv_left, ← joint_deriv_right, liftAlong]

private theorem trace_div (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A : LiftLabel Y n → ℝ) (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) :
    jointTrace
        ((rotationFrame (X := X ⊕ Y) (n := n)).div
            (fun a => (rotationFrame (X := X ⊕ Y) (n := n)).R a f) (jointLift U A)) q V =
      liftJointDiv (jointTrace f) (kernelTrace U) A q V := by
  change jointEval q V ((rotationFrame (X := X ⊕ Y) (n := n)).div _ _) = _
  rw [CoefficientFrame.div, map_sum, sum_joint]
  simp only [map_sub, map_mul]
  change (∑ a : LiftLabel X n, (jointTrace (jointLift U A (Sum.inl a.1,a.2)) q V *
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inl a.1,a.2) f) q V -
      jointTrace
          (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inl a.1,a.2)
              (jointLift U A (Sum.inl a.1,a.2))) q V)) +
    (∑ a : LiftLabel Y n, (jointTrace (jointLift U A (Sum.inr a.1,a.2)) q V *
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inr a.1,a.2) f) q V -
      jointTrace
          (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inr a.1,a.2)
              (jointLift U A (Sum.inr a.1,a.2))) q V)) = _
  simp only [lift_left, lift_right, ← joint_deriv_left, ← joint_deriv_right,
    liftJointDiv, liftDiv]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have he : liftBasisDeriv a (fun _ : Config Y n => A a) V = 0 := by
    rw [Tools.liftBasisDeriv_eq_rotDeriv a (F := fun _ => A a) (differentiable_const _)]
    simp [rotDeriv]
  have hconst : jointTrace (jointLift U A (Sum.inr a.1,a.2)) q = fun _ => A a :=
    funext fun W => lift_right U A q W a
  rw [hconst, he, sub_zero]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem joint_comm_left (A B : LiftLabel (X ⊕ Y) n → ℝ)
    (a : LiftLabel X n) :
    pinComm A B (Sum.inl a.1,a.2) =
      pinComm (fun b : LiftLabel X n => A (Sum.inl b.1,b.2))
        (fun b : LiftLabel X n => B (Sum.inl b.1,b.2)) a := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem joint_comm_right (A B : LiftLabel (X ⊕ Y) n → ℝ)
    (a : LiftLabel Y n) :
    pinComm A B (Sum.inr a.1,a.2) =
      pinComm (fun b : LiftLabel Y n => A (Sum.inr b.1,b.2))
        (fun b : LiftLabel Y n => B (Sum.inr b.1,b.2)) a := rfl

private theorem trace_bracket (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n)
    (a : LiftLabel (X ⊕ Y) n) :
    jointTrace ((rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U A) (jointLift U B) a) q
        V =
      liftAlong (kernelTrace U) A (jointTrace (jointLift U B a)) q V -
      liftAlong (kernelTrace U) B (jointTrace (jointLift U A a)) q V -
      pinComm (fun b => jointTrace (jointLift U A b) q V)
        (fun b => jointTrace (jointLift U B b) q V) a := by
  change jointEval q V ((rotationFrame (X := X ⊕ Y) (n := n)).bracket _ _ a) = _
  rw [CoefficientFrame.bracket, map_sub, map_sub]
  simp only [map_sum, map_smul, map_mul, smul_eq_mul]
  change jointTrace ((rotationFrame (X := X ⊕ Y) (n := n)).along (jointLift U A) (jointLift U B a))
      q V -
      jointTrace ((rotationFrame (X := X ⊕ Y) (n := n)).along (jointLift U B) (jointLift U A a)) q
          V -
      (∑ b, ∑ c, pinComm (pinBasis b) (pinBasis c) a *
        (jointTrace (jointLift U A b) q V * jointTrace (jointLift U B c) q V)) = _
  rw [trace_along, trace_along, ← pinComm_expansion]

private theorem trace_sum_left (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) (a : LiftLabel X n) :
    jointTrace
        ((rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U A) (jointLift U B)
            (Sum.inl a.1,a.2) +
        jointLift U (pinComm A B) (Sum.inl a.1,a.2)) q V =
      pinBracket (kernelTrace U) A B q V a := by
  change jointEval q V (_ + _) = _
  rw [map_add]
  change jointTrace ((rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U A) (jointLift U B)
    (Sum.inl a.1,a.2)) q V + jointTrace (jointLift U (pinComm A B) (Sum.inl a.1,a.2)) q V = _
  rw [trace_bracket, lift_left, joint_comm_left]
  have h (C : LiftLabel Y n → ℝ) :
      jointTrace (jointLift U C (Sum.inl a.1,a.2)) =
        fun r W => (kernelTrace U r W *ᵥ C) a :=
    funext fun r => funext fun W => lift_left U C r W a
  rw [h A, h B]
  simp only [lift_left, pinBracket]
  ring

omit [DecidableEq X] [DecidableEq Y] in
private theorem constant_along (U : LiftKernel X Y n) (A : LiftLabel Y n → ℝ)
    (q : Config X n) (V : Config Y n) (c : ℝ) :
    liftAlong U A (fun _ _ => c) q V = 0 := by
  unfold liftAlong
  have he (a : LiftLabel X n) : liftBasisDeriv a (fun _ : Config X n => c) q = 0 := by
    rw [Tools.liftBasisDeriv_eq_rotDeriv a (F := fun _ => c) (differentiable_const _)]
    simp [rotDeriv]
  have he' (a : LiftLabel Y n) : liftBasisDeriv a (fun _ : Config Y n => c) V = 0 := by
    rw [Tools.liftBasisDeriv_eq_rotDeriv a (F := fun _ => c) (differentiable_const _)]
    simp [rotDeriv]
  simp only [he, he', mul_zero, Finset.sum_const_zero, add_zero]

private theorem trace_sum_right (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) (a : LiftLabel Y n) :
    jointTrace
        ((rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U A) (jointLift U B)
            (Sum.inr a.1,a.2) +
        jointLift U (pinComm A B) (Sum.inr a.1,a.2)) q V = 0 := by
  change jointEval q V (_ + _) = _
  rw [map_add]
  change jointTrace ((rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U A) (jointLift U B)
    (Sum.inr a.1,a.2)) q V + jointTrace (jointLift U (pinComm A B) (Sum.inr a.1,a.2)) q V = _
  rw [trace_bracket, lift_right, joint_comm_right]
  have h (C : LiftLabel Y n → ℝ) :
      jointTrace (jointLift U C (Sum.inr a.1,a.2)) = fun _ _ => C a :=
    funext fun r => funext fun W => lift_right U C r W a
  rw [h A, h B, constant_along, constant_along]
  simp only [lift_right]
  ring

private theorem trace_input_div (B : LiftLabel (X ⊕ Y) n → JointAlgebra X Y n)
    (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n)
    (hB : ∀ q V (a : LiftLabel Y n), jointTrace (B (Sum.inr a.1,a.2)) q V = 0) :
    jointTrace
        ((rotationFrame (X := X ⊕ Y) (n := n)).div
            (fun a => (rotationFrame (X := X ⊕ Y) (n := n)).R a f) B) q V =
      liftDiv (fun r => jointTrace f r V)
        (fun r a => jointTrace (B (Sum.inl a.1,a.2)) r V) q := by
  change jointEval q V ((rotationFrame (X := X ⊕ Y) (n := n)).div _ _) = _
  rw [CoefficientFrame.div, map_sum, sum_joint]
  simp only [map_sub, map_mul]
  change (∑ a : LiftLabel X n, (jointTrace (B (Sum.inl a.1,a.2)) q V *
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inl a.1,a.2) f) q V -
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inl a.1,a.2) (B (Sum.inl a.1,a.2)))
          q V)) +
    (∑ a : LiftLabel Y n, (jointTrace (B (Sum.inr a.1,a.2)) q V *
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inr a.1,a.2) f) q V -
      jointTrace (rotationDerivation (X := X ⊕ Y) (n := n) (Sum.inr a.1,a.2) (B (Sum.inr a.1,a.2)))
          q V)) = _
  simp only [← joint_deriv_left, ← joint_deriv_right, hB, zero_mul, liftDiv]
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro a _
  have he : jointTrace (B (Sum.inr a.1,a.2)) q = 0 := funext fun W => hB q W a
  rw [he]
  change 0 - liftBasisDeriv a (fun _ => 0) V = 0
  rw [Tools.liftBasisDeriv_eq_rotDeriv a (F := fun _ => 0) (differentiable_const _)]
  simp [rotDeriv]

private theorem bracket_div_algebra {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I]
    (F : CoefficientFrame A I) (X Y Z : I → A) (f : A) :
    F.div (fun a => F.R a f) (fun a => F.bracket X Y a + Z a) =
      F.along X (F.div (fun a => F.R a f) Y) -
      F.along Y (F.div (fun a => F.R a f) X) + F.div (fun a => F.R a f) Z := by
  have h : ∀ U W : I → A, F.div (fun a => F.R a f) (fun a => U a + W a) =
      F.div (fun a => F.R a f) U + F.div (fun a => F.R a f) W := by
    intro U W
    unfold CoefficientFrame.div
    simp only [map_add, add_mul, add_sub_add_comm, Finset.sum_add_distrib]
  rw [h, (WedgeBracket.proof F X Y f).2]

private theorem trace_div_function (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A : LiftLabel Y n → ℝ) (f : JointAlgebra X Y n) :
    jointTrace
        ((rotationFrame (X := X ⊕ Y) (n := n)).div
            (fun a => (rotationFrame (X := X ⊕ Y) (n := n)).R a f) (jointLift U A)) =
      liftJointDiv (jointTrace f) (kernelTrace U) A :=
  funext fun r => funext fun W => trace_div U A f r W

private theorem trace_bracket_div
    (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A B : LiftLabel Y n → ℝ) (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) :
    jointTrace
        ((rotationFrame (X := X ⊕ Y) (n := n)).div
            (fun a => (rotationFrame (X := X ⊕ Y) (n := n)).R a f)
      (fun a => (rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U A) (jointLift U B) a +
        jointLift U (pinComm A B) a)) q V =
      liftDiv (fun r => jointTrace f r V) (fun r => pinBracket (kernelTrace U) A B r V) q := by
  rw [trace_input_div _ _ _ _ (trace_sum_right U A B)]
  simp only [trace_sum_left]

/-- The bracket source has the divergence claimed at L4448–L4453 for smooth
traces of a joint kernel and action. -/
theorem bracket_divergence (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (A B : LiftLabel Y n → ℝ) (f : JointAlgebra X Y n) (q : Config X n) (V : Config Y n) :
    liftDiv (fun r => jointTrace f r V) (fun r => pinBracket (kernelTrace U) A B r V) q =
      liftAlong (kernelTrace U) A (liftJointDiv (jointTrace f) (kernelTrace U) B) q V -
      liftAlong (kernelTrace U) B (liftJointDiv (jointTrace f) (kernelTrace U) A) q V +
      liftJointDiv (jointTrace f) (kernelTrace U) (pinComm A B) q V := by
  rw [← trace_bracket_div U A B f q V, bracket_div_algebra]
  have hsub (s t : JointAlgebra X Y n) : jointTrace (s-t) q V =
      jointTrace s q V - jointTrace t q V := map_sub (jointEval q V) s t
  have hadd (s t : JointAlgebra X Y n) : jointTrace (s+t) q V =
      jointTrace s q V + jointTrace t q V := map_add (jointEval q V) s t
  rw [hadd, hsub, trace_along, trace_along, trace_div]
  rw [trace_div_function, trace_div_function]

omit [DecidableEq X] [DecidableEq Y] in
theorem jointTrace_ambient_smooth (f : JointAlgebra X Y n) :
    ∃ g : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      ∀ q V, g (ambientConfig q, ambientConfig V) = jointTrace f q V := by
  let L (v : (X → Amb n) × (Y → Amb n)) : X ⊕ Y → Amb n := Sum.elim v.1 v.2
  have hL : ContDiff ℝ (⊤ : ENat) L := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl i => exact
      (ContinuousLinearMap.proj i : (X → Amb n) →L[ℝ] Amb n).contDiff.comp contDiff_fst
    | inr i => exact
      (ContinuousLinearMap.proj i : (Y → Amb n) →L[ℝ] Amb n).contDiff.comp contDiff_snd
  exact ⟨f.1 ∘ L, (smoothAlgebra.contDiff f).comp hL, fun q V => by
    change f.1 (L (ambientConfig q, ambientConfig V)) =
      f.1 (ambientConfig (Sum.elim q V))
    apply congrArg f.1
    funext i
    cases i <;> rfl⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem kernelTrace_smooth (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n) :
    LiftSmoothKernel (kernelTrace U) := by
  choose g hg he using fun a b => jointTrace_ambient_smooth (U a b)
  refine ⟨fun v => Matrix.of fun a b => g a b v,
    contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => hg a b, ?_⟩
  intro q V
  ext a b
  exact he a b q V

/-- Smooth ambient extension of the source with the output fixed. -/
theorem source_trace_smooth (U : LiftLabel X n → LiftLabel Y n → JointAlgebra X Y n)
    (V : Config Y n) (S : PinSource Y n) (a : LiftLabel X n) :
    ∃ g : (X → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      ∀ q, g (ambientConfig q) = pinSource (kernelTrace U) q V S a := by
  let f : JointAlgebra X Y n := match S with
    | .inl α => jointLift U (pinVertical V (pinBasis α)) (Sum.inl a.1,a.2)
    | .inr (α,β) => (rotationFrame (X := X ⊕ Y) (n := n)).bracket (jointLift U (pinBasis α))
        (jointLift U (pinBasis β)) (Sum.inl a.1,a.2) +
        jointLift U (pinComm (pinBasis α) (pinBasis β)) (Sum.inl a.1,a.2)
  obtain ⟨g,hg,he⟩ := jointTrace_ambient_smooth f
  refine ⟨fun u => g (u,ambientConfig V), hg.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  intro q
  change g (ambientConfig q, ambientConfig V) = _
  rw [he]
  cases S with
  | inl α => exact lift_left U _ q V a
  | inr p =>
    obtain ⟨α,β⟩ := p
    exact trace_sum_left U _ _ q V a

end

end SigmaModel.PinSourceDivergenceProof
