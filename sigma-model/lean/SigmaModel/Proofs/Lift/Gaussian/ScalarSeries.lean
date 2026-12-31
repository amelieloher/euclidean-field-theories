module

public import SigmaModel.Statements.Lift.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar

/-!
# LiftScalarSeries

The scalar part of L3944–L3948 telescopes using the Gaussian homotopy identity.
The difference between the chart score and the polynomial Gaussian score enters as
the contraction of that difference with the full finite inverse.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace SigmaModel

open Bg Bg.Homotopy

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem jets_spinInverseStep (P : Matrix I I ℝ) (m : I → ℝ)
    {W g : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hg : HasPolynomialJets g) :
    HasPolynomialJets (spinInverseStep P m W g) := by
  have hsum := jets_sum univ fun i _ =>
    jets_mul (jets_coordDeriv hW i) (jets_gaussianG0 P m hg i)
  have he : spinInverseStep P m W g =
      (fun _ => (-1 : ℝ)) *
        ∑ i, (coordDeriv i W * fun z => gaussianG0 P m g z i) := by
    funext z
    simp [spinInverseStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

private theorem jets_spinInverse_iterate (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) (h : ℕ) :
    HasPolynomialJets ((spinInverseStep P m W)^[h] f) := by
  induction h with
  | zero => exact hf
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact jets_spinInverseStep P m hW ih

private theorem coordDiv_finsetSum {α : Type*} (r : Finset α)
    (s : (I → ℝ) → I → ℝ) (F : α → (I → ℝ) → I → ℝ)
    (z : I → ℝ) (hF : ∀ h ∈ r, ∀ i, DifferentiableAt ℝ (fun x => F h x i) z) :
    coordDiv s (fun x i => ∑ h ∈ r, F h x i) z =
      ∑ h ∈ r, coordDiv s (F h) z := by
  unfold coordDiv
  calc
    _ = ∑ i, ∑ h ∈ r, (s z i * F h z i - coordDeriv i (fun x => F h x i) z) := by
      refine sum_congr rfl fun i _ => ?_
      unfold coordDeriv
      rw [fderiv_fun_sum (fun h hh => hF h hh i), _root_.sum_apply,
        mul_sum, sum_sub_distrib]
    _ = _ := sum_comm

private theorem coordDiv_score_offset (a b U : (I → ℝ) → I → ℝ)
    (z : I → ℝ) (offset : I → ℝ) (h : ∀ i, a z i = b z i + offset i) :
    coordDiv a U z = coordDiv b U z + ∑ i, offset i * U z i := by
  unfold coordDiv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h i]
  ring

private theorem coordDiv_perturbed_gaussianG0 (P : Matrix I I ℝ) (m : I → ℝ)
    (W g : (I → ℝ) → ℝ) (hP : P.PosDef) (hg : HasPolynomialJets g) (z : I → ℝ) :
    coordDiv (fun x i => gaussianScore m P x i + coordDeriv i W x) (gaussianG0 P m g) z =
      g z - spinInverseStep P m W g z - ∫ x, g x ∂gaussianCoords m P := by
  have hdiv := (GaussianHomotopyScalar.proof P m g hP hg).2.2 z
  rw [coordDiv_score_offset (fun x i => gaussianScore m P x i + coordDeriv i W x)
    (gaussianScore m P) (gaussianG0 P m g) z (fun i => coordDeriv i W z) (fun _ => rfl),
    hdiv, spinInverseStep]
  ring

private theorem coordDiv_spinInverse (P : Matrix I I ℝ) (m : I → ℝ)
    (W f : (I → ℝ) → ℝ) (hP : P.PosDef) (hW : HasPolynomialJets W)
    (hf : HasPolynomialJets f) (J : ℕ) (z : I → ℝ) :
    coordDiv (fun x i => gaussianScore m P x i + coordDeriv i W x)
        (spinInverse P m W f J) z =
      f z - ((spinInverseStep P m W)^[J + 1] f) z - liftInverseMean P m W f J := by
  let T := spinInverseStep P m W
  let F (h : ℕ) := gaussianG0 P m (T^[h] f)
  have hg (h : ℕ) : HasPolynomialJets (T^[h] f) :=
    jets_spinInverse_iterate P m hW hf h
  have hd (h : ℕ) (i : I) : DifferentiableAt ℝ (fun x => F h x i) z :=
    ((jets_gaussianG0 P m (hg h) i).1.differentiable (by simp)).differentiableAt
  let s := fun x i => gaussianScore m P x i + coordDeriv i W x
  change coordDiv s (fun x i => ∑ h ∈ range (J + 1), F h x i) z = _
  rw [coordDiv_finsetSum _ s F z (fun h _ i => hd h i)]
  calc
    _ = (∑ h ∈ range (J + 1), ((T^[h] f) z - (T^[h + 1] f) z)) -
        ∑ h ∈ range (J + 1), ∫ x, (T^[h] f) x ∂gaussianCoords m P := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun h _ => ?_
      rw [Function.iterate_succ_apply']
      exact coordDiv_perturbed_gaussianG0 P m W _ hP (hg h) z
    _ = _ := by
      rw [sum_range_sub', liftInverseMean,
        integral_finsetSum _ (fun h _ => jets_integrable (hg h) m P)]
      rfl

theorem LiftScalarSeries.proof : LiftScalarSeries.Stmt := by
  intro I _ _ P H m linear W f J hP hW hf d s T u
  have hg (h : ℕ) : HasPolynomialJets (T^[h] f) :=
    jets_spinInverse_iterate P m hW hf h
  refine ⟨fun i => ?_, fun h => jets_integrable (hg h) m P, fun z => ?_⟩
  · let G (h : ℕ) (z : I → ℝ) := gaussianG0 P m (T^[h] f) z i
    have he : (fun z => u z i) = ∑ h ∈ range (J + 1), G h :=
      funext fun z => (Finset.sum_apply z (range (J + 1)) G).symm
    rw [he]
    exact jets_sum _ fun h _ => jets_gaussianG0 P m (hg h) i
  · let a := fun x i => gaussianScore m P x i + coordDeriv i W x
    have hscore : ∀ i, s z i = a z i + (d z i - gaussianScore m P z i) := by
      intro i
      dsimp only [s, a]
      ring
    have hdiv : coordDiv a u z = f z - (T^[J + 1] f) z - liftInverseMean P m W f J :=
      coordDiv_spinInverse P m W f hP hW hf J z
    rw [coordDiv_score_offset s a u z _ hscore, hdiv]
    ring

end SigmaModel
