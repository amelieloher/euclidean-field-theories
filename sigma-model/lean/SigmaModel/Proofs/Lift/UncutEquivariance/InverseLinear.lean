module

public import SigmaModel.Defs.Lift.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
Linearity of the common scalar inverse, used in LiftUncutEquivariance, L4014.
The angle-integral additivity argument is adapted from this repository's
SigmaModel/Proofs/Lift/VectorSeries/Identity.lean.
-/

public section

open MeasureTheory Finset
namespace SigmaModel.LiftUncut

open Bg Bg.Homotopy

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem jets_smul (a : ℝ) {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    HasPolynomialJets (a • f) := by
  change HasPolynomialJets ((fun _ => a) * f)
  exact jets_mul (jets_const _) hf

private def jetSpace (I : Type) [Fintype I] : Submodule ℝ ((I → ℝ) → ℝ) where
  carrier := {f | HasPolynomialJets f}
  zero_mem' := jets_const 0
  add_mem' := jets_add
  smul_mem' := jets_smul

private theorem gaussianG0_add (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    {f g : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (hg : HasPolynomialJets g) :
    gaussianG0 P m (f + g) = gaussianG0 P m f + gaussianG0 P m g := by
  funext z i
  have hf' := GaussianAngleDerivative.proof P m z f hP hf i
  have hg' := GaussianAngleDerivative.proof P m z g hP hg i
  simp only [gaussianG0, Pi.add_apply, mul_add]
  simp_rw [integral_add (hf'.2 _).1 (hg'.2 _).1]
  exact integral_add hf'.1 hg'.1

private theorem gaussianG0_smul (P : Matrix I I ℝ) (m : I → ℝ)
    (a : ℝ) (f : (I → ℝ) → ℝ) :
    gaussianG0 P m (a • f) = a • gaussianG0 P m f := by
  funext z i
  simp only [gaussianG0, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (b := a), integral_const_mul]

private noncomputable def homotopy (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef) :
    jetSpace I →ₗ[ℝ] ((I → ℝ) → I → ℝ) where
  toFun f := gaussianG0 P m f
  map_add' f g := gaussianG0_add P m hP f.property g.property
  map_smul' a f := gaussianG0_smul P m a f

private theorem jets_step (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    HasPolynomialJets (spinInverseStep P m W f) := by
  have hsum := jets_sum univ fun i _ =>
    jets_mul (jets_coordDeriv hW i) (jets_gaussianG0 P m hf i)
  have he : spinInverseStep P m W f =
      (fun _ => (-1 : ℝ)) * ∑ i, (coordDeriv i W * fun z => gaussianG0 P m f z i) := by
    funext z
    simp [spinInverseStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

private noncomputable def step (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) : Module.End ℝ (jetSpace I) where
  toFun f := ⟨spinInverseStep P m W f, jets_step P m hW f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    change spinInverseStep P m W (f.val + g.val) z =
      spinInverseStep P m W f z + spinInverseStep P m W g z
    rw [spinInverseStep, gaussianG0_add P m hP f.property g.property]
    simp [spinInverseStep, mul_add, sum_add_distrib, add_comm]
  map_smul' a f := by
    apply Subtype.ext
    funext z
    change spinInverseStep P m W (a • f.val) z = a * spinInverseStep P m W f z
    rw [spinInverseStep, gaussianG0_smul]
    simp only [Pi.smul_apply, smul_eq_mul, spinInverseStep]
    simp_rw [mul_left_comm (b := a), ← Finset.mul_sum]
    ring

private theorem step_pow_apply (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (f : jetSpace I) (j : ℕ) :
    ((step P m hP W hW ^ j) f).val = (spinInverseStep P m W)^[j] f.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    change spinInverseStep P m W (((step P m hP W hW ^ j) f).val) = _
    rw [ih]

/-- The common finite inverse commutes with finite real linear combinations of
sources with polynomial jets. -/
theorem inverse_sum {α : Type*} [Fintype α]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (hP : P.PosDef) (hW : HasPolynomialJets W)
    (f : α → (I → ℝ) → ℝ) (hf : ∀ a, HasPolynomialJets (f a))
    (c : α → ℝ) (J : ℕ) :
    liftInverseScalar P m W (fun z => ∑ a, c a * f a z) J =
      fun z i => ∑ a, c a * liftInverseScalar P m W (f a) J z i := by
  classical
  let F : α → jetSpace I := fun a => ⟨f a, hf a⟩
  let T := step P m hP W hW
  let G := homotopy P m hP
  let H : jetSpace I →ₗ[ℝ] ((I → ℝ) → I → ℝ) :=
    ∑ j ∈ range (J + 1), G.comp (T ^ j)
  have he (v : jetSpace I) (z : I → ℝ) (i : I) :
      H v z i = liftInverseScalar P m W v.val J z i := by
    simp only [H, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply]
    change (∑ j ∈ range (J + 1), G ((T ^ j) v) z i) =
      ∑ j ∈ range (J + 1), gaussianG0 P m ((spinInverseStep P m W)^[j] v.val) z i
    apply sum_congr rfl
    intro j _
    change gaussianG0 P m ((T ^ j) v).val z i = _
    rw [step_pow_apply]
  have hsum : (∑ a, c a • F a : jetSpace I).val = fun z => ∑ a, c a * f a z := by
    funext z
    simp [F, Pi.smul_apply, Finset.sum_apply]
  funext z i
  rw [← hsum, ← he, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, F]

theorem inverse_zero (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) (J : ℕ) :
    liftInverseScalar P m W (fun _ => 0) J = fun _ _ => 0 := by
  have hG : gaussianG0 P m (fun _ => 0) = fun _ _ => 0 := by
    funext z i
    simp [gaussianG0]
  have hT : ∀ j, (spinInverseStep P m W)^[j] (fun _ => 0) = fun _ => 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext z
      simp [spinInverseStep, hG]
  funext z i
  simp [spinInverse, hT, hG]

end SigmaModel.LiftUncut
