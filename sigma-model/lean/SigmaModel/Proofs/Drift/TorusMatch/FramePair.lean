module

public import SigmaModel.Proofs.Drift.TorusMatch.FrameCumulant
import all SigmaModel.Proofs.Drift.TorusMatch.FrameCumulant
import all SigmaModel.Proofs.Drift.TorusMatch.FrameMean
import all SigmaModel.Proofs.Drift.TorusMatch.FrameSample
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import SigmaModel.Proofs.Step.WindowRetained.WickWindow
import SigmaModel.Proofs.Step.Taylor.PolyEval
import all SigmaModel.Proofs.Drift.TorusMatch.LowCoefCompare
import SigmaModel.Proofs.Step.FormalContraction.Jets
import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra

/-!
# One moving anchor for both factors in the connected cumulant, L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter MeasureTheory LowExpansionAux WindowRetained ModelTaylorAux
open scoped Topology Matrix

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

private theorem sample_two_eq (I : FormalInput X Y)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y)
    (hI : ∀ j < 4, PowerSeries.coeff j (I.exponentAt y) = 0)
    (z : X × Fin I.n → ℝ) :
    (I.term 2 y).eval (legValue e v (noiseRead z)) =
      (I.term 2 y).eval (movingLegs e v (noiseRead z) o 0) := by
  have h := scaled_sample_remainder I hM hO e he v hv (noiseRead z) o y hI
  have hc := (scaled_sample_integral I (fun _ => e) (fun _ => v)
    contDiffAt_const (fun _ => contDiffAt_const) y).1 z
  have hm := (scaled_sample_integral I (chartSpin e (v o))
    (fun g a => anchorField e (v o) (v a) g) (chartSpin_smooth e (v o) 2)
    (fun a => anchorField_smooth e (v o) (v a) 2) y).1 z
  have hs : ContDiffAt ℝ 2 (fun g =>
      scaledSample I (legValue e v (noiseRead z)) y g -
      scaledSample I (movingLegs e v (noiseRead z) o g) y g) 0 := hc.sub hm
  have hz := punctured_taylor_zero (r := 2) (p := 3) hs h (by decide) 0 (by decide)
  simp only [iteratedDeriv_zero,scaledSample,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,sub_eq_zero] at hz
  exact hz

private theorem covariance_eval (I : FormalInput X Y) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (y o : Y) :
    let f z := (I.term 2 y).eval (legValue e v (noiseRead z))
    let g z := (I.term 2 o).eval (legValue e v (noiseRead z))
    (gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 o)).eval (legValue e v 0) =
      (∫ z, f z * g z ∂gaussianLaw I) -
      (∫ z, f z ∂gaussianLaw I)*(∫ z, g z ∂gaussianLaw I) := by
  let := Classical.decEq X
  obtain ⟨p,hp⟩ := finite_term_polynomial I y 2 (by decide)
  obtain ⟨q,hq⟩ := finite_term_polynomial I o 2 (by decide)
  dsimp only
  rw [← hp,← hq,gramCov_polynomial]
  simp only [eval_polynomial,map_sub,map_mul,gaussianLaw]
  have hm (r : MvPolynomial (Sym2 (Leg X Y)) ℝ) :=
    (FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv r).2
  have h (r : MvPolynomial (Sym2 (Leg X Y)) ℝ) :
      ∫ z, r.eval (letterEval (legValue e v (noiseRead z))) ∂gaussianLaw I =
        (polyMean I.n I.ops.cov r).eval (letterEval (legValue e v 0)) := hm r
  simp only [gaussianLaw] at h
  rw [← h (p*q),← h p,← h q]
  simp only [map_mul]

/-- For a connected pair the two leading sample variables agree under the
same moving anchor, so the covariance is unchanged at alignment. -/
theorem covariance_frame_eq (I : FormalInput X Y) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y z : Y)
    (hI : ∀ y j, j < 4 → PowerSeries.coeff j (I.exponentAt y) = 0) :
    (gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 z)).eval (legValue e v 0) =
      (gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 z)).eval
        (movingLegs e v 0 o 0) := by
  let v' := fun y => v y-v o
  have hv' (y : Y) : inner ℝ e (v' y) = 0 := by simp [v',inner_sub_right,hv]
  have hm (Z : X → Amb I.n) : movingLegs e v Z o 0 = legValue e v' Z := by
    unfold movingLegs
    simp only [chartSpin_zero,anchorField_zero,v']
  rw [hm,covariance_eval I hC e he v hv y z,covariance_eval I hC e he v' hv' y z]
  have hread (a : Y) (Z : X × Fin I.n → ℝ) :
      (I.term 2 a).eval (legValue e v (noiseRead Z)) =
        (I.term 2 a).eval (legValue e v' (noiseRead Z)) :=
    (sample_two_eq I hM hO e he v hv o a (hI a) Z).trans (by rw [hm])
  simp_rw [hread]

private theorem term_mean_hasEval (I : FormalInput X Y) {n : ℕ}
    (y : Y) (j : ℕ) (hj : j ≤ 5) (φ : Leg X Y → Amb n) :
    (I.avgNoise (I.term j y)).HasEval φ := by
  obtain ⟨p,hp⟩ := finite_term_polynomial I y j hj
  rw [← hp,FormalInput.avgNoise,gramMean_polynomial]
  exact polynomial_hasEval _ _

private theorem term_cov_hasEval (I : FormalInput X Y) {n : ℕ}
    (y z : Y) (φ : Leg X Y → Amb n) :
    (gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 z)).HasEval φ := by
  obtain ⟨p,hp⟩ := finite_term_polynomial I y 2 (by decide)
  obtain ⟨q,hq⟩ := finite_term_polynomial I z 2 (by decide)
  rw [← hp,← hq,gramCov_polynomial]
  exact polynomial_hasEval _ _

private theorem second_eval (I : FormalInput X Y) {n : ℕ}
    (y : Y) (φ : Leg X Y → Amb n) :
    (I.second y).eval φ = -(I.avgNoise (I.term 2 y)).eval φ := by
  unfold FormalInput.second
  simpa using (hasEval_smul (-1) (term_mean_hasEval I y 2 (by decide) φ)).2

private theorem fourth_eval (I : FormalInput X Y) {n : ℕ}
    (y : Y) (φ : Leg X Y → Amb n) :
    (I.fourth y).eval φ = -(I.avgNoise (I.term 4 y)).eval φ -
      (1/2 : ℝ) * ∑ z, (gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 z)).eval φ := by
  unfold FormalInput.fourth
  rw [FormalContraction.gramSum_finset _ Finset.univ
    (fun z hz => (hz (Finset.mem_univ z)).elim),sub_eq_add_neg]
  have hM := hasEval_smul (-1) (term_mean_hasEval I y 4 (by decide) φ)
  have hC := hasEval_sum Finset.univ _ (fun z _ => term_cov_hasEval I y z φ)
  have hS := hasEval_smul (1/2 : ℝ) hC.1
  have hS' := hasEval_smul (-1) hS.1
  rw [← neg_one_smul ℝ (I.avgNoise (I.term 4 y)),← neg_one_smul ℝ ((1/2:ℝ) • _),
    (hasEval_add hM.1 hS'.1).2,hM.2,hS'.2,hS.2,hC.2]
  ring

/-- The common-chart cumulants and moving-anchor cumulants have the
same retained Taylor coefficients. The covariance uses one anchor for
both factors, as in L2231. -/
theorem cumulant_frame_jets (I : FormalInput X Y) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y)
    (hI : ∀ y j, j < 4 → PowerSeries.coeff j (I.exponentAt y) = 0)
    (hodd : I.avgNoise (I.term 3 y) = 0) :
    (I.second y).eval (legValue e v 0) = (I.second y).eval (movingLegs e v 0 o 0) ∧
      2*(I.fourth y).eval (legValue e v 0) =
        iteratedDeriv 2 (fun g => (I.second y).eval (movingLegs e v 0 o g)) 0 +
          2*(I.fourth y).eval (movingLegs e v 0 o 0) := by
  have hs := singleton_frame_jets I hC hM hO e he v hv o y (hI y) hodd
  dsimp only at hs
  simp_rw [second_eval,fourth_eval]
  rw [iteratedDeriv_fun_neg]
  constructor
  · rw [hs.1]
  · rw [← Finset.sum_congr rfl (fun z _ =>
      covariance_frame_eq I hC hM hO e he v hv o y z hI)]
    linarith only [hs.2]

end SigmaModel.DriftTorusMatch
