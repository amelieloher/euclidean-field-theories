module

public import SigmaModel.Proofs.Drift.TorusMatch.FrameSample
import all SigmaModel.Proofs.Drift.TorusMatch.FrameSample
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import SigmaModel.Proofs.Step.WindowRetained.PolynomialMean
import SigmaModel.Proofs.Step.WindowRetained.WickWindow

/-!
# Moving-frame identities for Gaussian means, L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter MeasureTheory Asymptotics LowExpansionAux WindowRetained
open scoped Topology Matrix

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

@[expose] noncomputable def noiseRead {n : ℕ} (z : X × Fin n → ℝ) (x : X) : Amb n :=
  WithLp.toLp 2 fun i => z (x,i)

@[expose] noncomputable def gaussianLaw (I : FormalInput X Y) :=
  Bg.gaussianCoords 0 (Matrix.kronecker (Matrix.of I.ops.cov)
    (1 : Matrix (Fin I.n) (Fin I.n) ℝ))

private theorem scaled_sample_integral (I : FormalInput X Y)
    (e : ℝ → Amb I.n) (v : ℝ → Y → Amb I.n)
    (he : ContDiffAt ℝ 2 e 0) (hv : ∀ y, ContDiffAt ℝ 2 (fun g => v g y) 0)
    (y : Y) :
    let μ := gaussianLaw I
    let f := fun g z => scaledSample I (legValue (e g) (v g) (noiseRead z)) y g
    (∀ z, ContDiffAt ℝ 2 (fun g => f g z) 0) ∧
      (∀ g, Integrable (f g) μ) ∧
      ContDiffAt ℝ 2 (fun g => ∫ z, f g z ∂μ) 0 ∧
      ∀ j ≤ 2, Integrable (fun z => iteratedDeriv j (fun g => f g z) 0) μ ∧
        iteratedDeriv j (fun g => ∫ z, f g z ∂μ) 0 =
          ∫ z, iteratedDeriv j (fun g => f g z) 0 ∂μ := by
  let := Classical.decEq X
  choose p hp using fun i : Fin 3 => finite_term_polynomial I y (i.val+2) (by omega)
  have h := gram_parametric_sum_integral e v he hv
    (Matrix.kronecker (Matrix.of I.ops.cov) (1 : Matrix (Fin I.n) (Fin I.n) ℝ))
    p (fun i g => g^i.val) (fun _ => by fun_prop)
  have hEq (g : ℝ) :
      (fun z : X × Fin I.n → ℝ => ∑ i : Fin 3, g^i.val * (p i).eval (letterEval
        (legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i))))) =
      fun z => scaledSample I (legValue (e g) (v g) (noiseRead z)) y g := by
    funext z
    simp_rw [← eval_polynomial, hp]
    rw [Fin.sum_univ_three]
    change _ = (I.term 2 y).eval _ + g*(I.term 3 y).eval _ + g^2*(I.term 4 y).eval _
    norm_num
    rfl
  have hEq' (g : ℝ) (z : X × Fin I.n → ℝ) := congrFun (hEq g) z
  dsimp only [gaussianLaw] at h ⊢
  simp only [hEq'] at h
  exact h

private theorem mean_eval (I : FormalInput X Y) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (y : Y) (j : ℕ) (hj : j ≤ 5) :
    (∫ z, (I.term j y).eval (legValue e v (noiseRead z)) ∂gaussianLaw I) =
      (I.avgNoise (I.term j y)).eval (legValue e v 0) := by
  let := Classical.decEq X
  obtain ⟨p,hp⟩ := finite_term_polynomial I y j hj
  have h := (FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv p).2
  rw [← hp,FormalInput.avgNoise,gramMean_polynomial]
  simp only [eval_polynomial,gaussianLaw]
  exact h

/-- The scaled singleton mean equals its moving-frame mean through degree two. -/
theorem frame_mean_jets (I : FormalInput X Y)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y)
    (hI : ∀ j < 4, PowerSeries.coeff j (I.exponentAt y) = 0) :
    ∀ j ≤ 2,
      iteratedDeriv j (fun g => ∫ z, scaledSample I (legValue e v (noiseRead z)) y g
        ∂gaussianLaw I) 0 =
      iteratedDeriv j (fun g => ∫ z, scaledSample I (movingLegs e v (noiseRead z) o g) y g
        ∂gaussianLaw I) 0 := by
  let E := chartSpin e (v o)
  let V := fun g z => anchorField e (v o) (v z) g
  have hc := scaled_sample_integral I (fun _ => e) (fun _ => v)
    contDiffAt_const (fun _ => contDiffAt_const) y
  have hm := scaled_sample_integral I E V (chartSpin_smooth e (v o) 2)
    (fun z => anchorField_smooth e (v o) (v z) 2) y
  dsimp only [E,V] at hm
  dsimp only at hc hm ⊢
  unfold movingLegs
  intro j hj
  rw [(hc.2.2.2 j hj).2,(hm.2.2.2 j hj).2]
  apply integral_congr_ae
  filter_upwards [] with z
  have h := scaled_sample_remainder I hM hO e he v hv (noiseRead z) o y hI
  have hs : ContDiffAt ℝ 2 (fun g => scaledSample I (legValue e v (noiseRead z)) y g -
      scaledSample I (movingLegs e v (noiseRead z) o g) y g) 0 :=
    (hc.1 z).sub (hm.1 z)
  have hz := punctured_taylor_zero (r := 2) (p := 3) hs h (by omega) j hj
  unfold movingLegs at hz
  change iteratedDeriv j ((fun g => scaledSample I (legValue e v (noiseRead z)) y g) -
    (fun g => scaledSample I (legValue (chartSpin e (v o) g)
      (fun z => anchorField e (v o) (v z) g) (noiseRead z)) y g)) 0 = 0 at hz
  rw [iteratedDeriv_sub ((hc.1 z).of_le (by exact_mod_cast hj))
    ((hm.1 z).of_le (by exact_mod_cast hj))] at hz
  exact sub_eq_zero.mp hz

end SigmaModel.DriftTorusMatch

