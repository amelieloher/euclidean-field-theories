module

public import SigmaModel.Proofs.Lift.SourceExpansion.StepChart
public import SigmaModel.Proofs.Lift.SourceExpansion.ModelSource
import SigmaModel.Proofs.Lift.InverseSource.PolynomialJets
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
import SigmaModel.Proofs.Bg.Process.Polynomial.LinearHeatDeriv

/-!
# Differentiating the step model for LiftSourceExpansion (L4028–L4035)
-/

public section

open ContinuousLinearMap Filter Classical MvPolynomial
open scoped Topology RealInnerProductSpace

namespace SigmaModel.LiftSource

open Bg LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev stepLabel := D.InputCoord ⊕ D.OutputCoord
abbrev stepRead (e : Sph n) := graphRead e (spinNoise D.strength) D.chart.parent
abbrev stepCoords (e : Sph n) := modelCoords e (spinNoise D.strength) D.chart.parent
abbrev stepLeading (e : Sph n) := leadingRead e D.chart.parent

@[expose] def stepVelocity (e : Sph n) (α : LiftLabel (Coarse D) n) :
    D.CommonCoords → D.CommonCoords :=
  coordField e (spinNoise D.strength) D.chart.parent (planeGenerator α.2)
    (fun x => cutPrediction D x α.1) (Pi.single α.1 1)

@[expose] def stepModel (e : Sph n) (U : Fine D → MvPolynomial (stepLabel D) ℝ)
    (p : D.CommonCoords) : ℝ :=
  (stepQuadratic D).eval (stepCoords D e p) +
    spinNoise D.strength ^ 2 * (∑ x, U x).eval (stepCoords D e p)

@[expose] def stepSingular (e : Sph n) (α : LiftLabel (Coarse D) n)
    (p : D.CommonCoords) : ℝ :=
  (spinNoise D.strength)⁻¹ *
    (direction (stepQuadratic D) (velocity₀ e (planeGenerator α.2) (sourceRho D α.1))).eval
      (stepCoords D e p)

@[expose] def stepPhysical (e : Sph n) (α : LiftLabel (Coarse D) n)
    (P : Fine D → ℝ) (p : D.CommonCoords) : stepLabel D → ℝ :=
  modelField e (spinNoise D.strength) (planeGenerator α.2) P (Pi.single α.1 1) (stepRead D e p)

theorem stepVelocity_anchor (e : Sph n) (α : LiftLabel (Coarse D) n) (p : D.CommonCoords) :
    sourceAnchor D (stepVelocity D e α p) =
      sourceAnchor D (stepVelocity D e α (sourceAnchor D p)) := by
  rw [sourceAnchor_apply, sourceAnchor_apply, sourceAnchor_apply]
  rfl

theorem stepSingular_anchor {a B ε : ℝ} (hker : StepKernelBounds D a B ε)
    (e : Sph n) (α : LiftLabel (Coarse D) n) (p : D.CommonCoords) :
    stepSingular D e α p = stepSingular D e α (sourceAnchor D p) := by
  unfold stepSingular
  congr 1
  unfold stepQuadratic velocity₀ sourceRho
  convert singular_poly_independent D.fullKinetic D.chart.avg (fullPrediction D)
    hker.symmetric hker.normal α.1 (fun j => projection e (planeGenerator α.2 e) j)
    (stepCoords D e p) (stepCoords D e (sourceAnchor D p)) (fun _ => rfl) using 1 <;>
    congr 2 <;> funext i <;> cases i <;> simp [labelSite, Pi.single_apply]

theorem stepModel_deriv (e : Sph n) (α : LiftLabel (Coarse D) n)
    (U : Fine D → MvPolynomial (stepLabel D) ℝ) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength) (hg : spinNoise D.strength ≠ 0)
    (hgR : |spinNoise D.strength| * sourceRadius D ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D) :
    fderiv ℝ (stepModel D e U) p (stepVelocity D e α p) =
      ∑ i, ((pderiv i (stepQuadratic D)).eval (stepCoords D e p) +
        spinNoise D.strength ^ 2 * (pderiv i (∑ x, U x)).eval (stepCoords D e p)) *
        stepPhysical D e α (fun x => cutPrediction D x α.1) p i := by
  obtain ⟨hu, hv⟩ := small_tangent D e p hs hgR hp
  obtain ⟨hd, he⟩ := modelCoords_deriv_field e hg D.chart.parent (planeGenerator α.2)
    (Bg.Harmonics.plane_skew α.2) (fun x => cutPrediction D x α.1) (Pi.single α.1 1) p hu hv
  let r := stepCoords D e
  let v := stepVelocity D e α p
  let Q := stepQuadratic D
  let W := ∑ x, U x
  let g := spinNoise D.strength
  have hQ := (Bg.PolynomialHeat.hasFDerivAt_eval Q (r p)).comp p hd.hasFDerivAt
  have hW := (Bg.PolynomialHeat.hasFDerivAt_eval W (r p)).comp p hd.hasFDerivAt
  have hsum := hQ.add (hW.const_mul (g ^ 2))
  change HasFDerivAt (stepModel D e U) _ p at hsum
  change fderiv ℝ (stepModel D e U) p v = _
  rw [hsum.fderiv]
  simp only [add_apply, smul_apply, comp_apply, sum_apply, proj_apply, smul_eq_mul]
  change fderiv ℝ r p v = stepPhysical D e α _ p at he
  change (∑ i, (pderiv i Q).eval (r p) * (fderiv ℝ r p v) i) +
      g ^ 2 * (∑ i, (pderiv i W).eval (r p) * (fderiv ℝ r p v) i) = _
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ((pderiv i Q).eval (r p) + g ^ 2 * (pderiv i W).eval (r p)) * _
  ring

theorem stepPhysical_difference (e : Sph n) (α : LiftLabel (Coarse D) n)
    (P P' : Fine D → ℝ) (p : D.CommonCoords) (H ε : ℝ)
    (hH : 1 ≤ H) (hε : 0 ≤ ε) (hP : ∀ x, |P x - P' x| ≤ ε)
    (hq : ∀ x, LiftFlatScore.JetAt 2 (fun t => (stepRead D e t).1 x) p H)
    (i : stepLabel D) :
    LiftFlatScore.JetAt 2
      (fun t => stepPhysical D e α P t i - stepPhysical D e α P' t i) p
      (|spinNoise D.strength|⁻¹ * ε * H) := by
  let g := spinNoise D.strength
  let A := planeGenerator α.2
  have hA : ‖A‖ ≤ 1 := plane_norm_le α.2
  have hH₀ := zero_le_one.trans hH
  cases i with
  | inr i =>
    have h := LiftFlatScore.JetAt.const 2 (0 : ℝ) p
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · simp [stepPhysical, modelField]
    · simp only [norm_zero]; positivity
  | inl i =>
    have hf := (((hq i.1).map A).map (projection e)).mono
      (show ‖projection e‖ * (‖A‖ * H) ≤ H by
        calc
          _ ≤ 1 * (1 * H) := by gcongr; exact projection_norm e
          _ = _ := by ring)
    have h := (proj_coord_jet hf i.2).smul (g⁻¹ * (P i.1 - P' i.1))
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · simp only [stepPhysical, modelField, Sum.elim_inl, map_smul, smul_smul,
        PiLp.smul_apply, smul_eq_mul, A, g, Function.comp_apply]
      ring
    · rw [Real.norm_eq_abs, abs_mul, abs_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hP i.1) (by positivity)) hH₀

theorem stepModel_smooth (e : Sph n) (U : Fine D → MvPolynomial (stepLabel D) ℝ)
    (p : D.CommonCoords)
    (hq : ∀ x, ContDiffAt ℝ 3 (fun t => (stepRead D e t).1 x) p) :
    ContDiffAt ℝ 3 (stepModel D e U) p := by
  let r := stepCoords D e
  have hr : ContDiffAt ℝ 3 r p := by
    apply contDiffAt_pi.mpr
    intro i
    cases i with
    | inl i =>
      exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp p
        ((contDiffAt_const (c := (spinNoise D.strength)⁻¹)).smul
          ((projection e).contDiff.contDiffAt.comp p (hq i.1)))
    | inr i =>
      let T : D.CommonCoords →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (fst ℝ _ _)
      exact T.contDiff.contDiffAt
  have hp (P : MvPolynomial (stepLabel D) ℝ) :
      ContDiffAt ℝ 3 (fun t => P.eval (r t)) p := by
    have he := LiftInverseSource.polynomial_eval_jet P
      (fun i => ContinuousLinearMap.proj (R := ℝ) i)
      (fun i => opNorm_le_bound _ zero_le_one (fun x => by simpa using norm_le_pi_norm x i))
      3 P.totalDegree le_rfl (r p)
    exact he.smooth.comp p hr
  exact (hp _).add (contDiffAt_const.mul (hp _))

end
end SigmaModel.LiftSource


