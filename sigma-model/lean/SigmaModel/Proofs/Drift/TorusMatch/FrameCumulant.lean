module

public import SigmaModel.Proofs.Drift.TorusMatch.FrameMean
import all SigmaModel.Proofs.Drift.TorusMatch.FrameMean
import all SigmaModel.Proofs.Drift.TorusMatch.FrameSample
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import SigmaModel.Proofs.Step.WindowRetained.WickWindow
import SigmaModel.Proofs.Tools.GramNorm.Evaluation

/-!
# Cumulants in a moving anchor chart, L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter MeasureTheory Asymptotics LowExpansionAux WindowRetained
open scoped Topology Matrix

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

private theorem scaled_mean_eval (I : FormalInput X Y) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (y : Y) (g : ℝ) :
    (∫ z, scaledSample I (legValue e v (noiseRead z)) y g ∂gaussianLaw I) =
      (I.avgNoise (I.term 2 y)).eval (legValue e v 0) +
        g*(I.avgNoise (I.term 3 y)).eval (legValue e v 0) +
        g^2*(I.avgNoise (I.term 4 y)).eval (legValue e v 0) := by
  let := Classical.decEq X
  have hInt (j : ℕ) (hj : j ≤ 5) :
      Integrable (fun z => (I.term j y).eval (legValue e v (noiseRead z))) (gaussianLaw I) := by
    obtain ⟨p,hp⟩ := finite_term_polynomial I y j hj
    rw [← hp]
    simp only [eval_polynomial,gaussianLaw]
    exact (FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv p).1
  let f (j : ℕ) (z : X × Fin I.n → ℝ) := (I.term j y).eval (legValue e v (noiseRead z))
  have h₁ := integral_add (hInt 2 (by decide)) ((hInt 3 (by decide)).const_mul g)
  have h₂ := integral_add ((hInt 2 (by decide)).add ((hInt 3 (by decide)).const_mul g))
    ((hInt 4 (by decide)).const_mul (g^2))
  change (∫ z, f 2 z + g*f 3 z ∂gaussianLaw I) =
    (∫ z, f 2 z ∂gaussianLaw I) + ∫ z, g*f 3 z ∂gaussianLaw I at h₁
  change (∫ z, f 2 z + g*f 3 z + g^2*f 4 z ∂gaussianLaw I) =
    (∫ z, f 2 z + g*f 3 z ∂gaussianLaw I) + ∫ z, g^2*f 4 z ∂gaussianLaw I at h₂
  change (∫ z, f 2 z + g*f 3 z + g^2*f 4 z ∂gaussianLaw I) = _
  rw [h₂,h₁,integral_const_mul,integral_const_mul]
  dsimp only [f]
  rw [mean_eval I hC e he v hv y 2 (by decide),mean_eval I hC e he v hv y 3 (by decide),
    mean_eval I hC e he v hv y 4 (by decide)]

private theorem mean_term_smooth (I : FormalInput X Y)
    (e : ℝ → Amb I.n) (v : ℝ → Y → Amb I.n)
    (he : ContDiffAt ℝ 2 e 0) (hv : ∀ y, ContDiffAt ℝ 2 (fun g => v g y) 0)
    (y : Y) (j : ℕ) (hj : j ≤ 5) :
    ContDiffAt ℝ 2 (fun g => (I.avgNoise (I.term j y)).eval (legValue (e g) (v g) 0)) 0 := by
  let := Classical.decEq X
  obtain ⟨p,hp⟩ := finite_term_polynomial I y j hj
  rw [← hp,FormalInput.avgNoise,gramMean_polynomial]
  simp only [eval_polynomial]
  have h := gram_parametric_integral e v he hv
    (Matrix.kronecker (Matrix.of I.ops.cov) (1 : Matrix (Fin I.n) (Fin I.n) ℝ))
    (polyMean I.n I.ops.cov p)
  exact h.1 0

private theorem coeff_mul_sq (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun g => g^2 * f g) 0 = 2*f 0 := by
  have hg : ContDiffAt ℝ 2 (fun g : ℝ => g^2) 0 := by fun_prop
  change iteratedDeriv 2 ((fun g : ℝ => g^2) * f) 0 = _
  rw [iteratedDeriv_mul hg hf]
  norm_num [Finset.sum_range_succ,iteratedDeriv_pow,iteratedDeriv_zero]

private theorem scalar_mean_jets {F G H K : ℝ → ℝ} {c d : ℝ}
    (hc : H =ᶠ[𝓝 0] fun g => c+g^2*d)
    (hm : K =ᶠ[𝓝 0] fun g => F g+g^2*G g)
    (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0)
    (h : ∀ j ≤ 2, iteratedDeriv j H 0 = iteratedDeriv j K 0) :
    c = F 0 ∧ 2*d = iteratedDeriv 2 F 0 + 2*G 0 := by
  have hc0 : H 0 = c := by simpa using hc.eq_of_nhds
  have hm0 : K 0 = F 0 := by simpa using hm.eq_of_nhds
  have h0 : H 0 = K 0 := h 0 (by decide)
  refine ⟨hc0.symm.trans (h0.trans hm0),?_⟩
  have hc2 := (hc.iteratedDeriv 2).eq_of_nhds
  have hm2 := (hm.iteratedDeriv 2).eq_of_nhds
  have h2 : iteratedDeriv 2 (fun g : ℝ => c+g^2*d) 0 =
      iteratedDeriv 2 (fun g => F g+g^2*G g) 0 :=
    hc2.symm.trans ((h 2 (by decide)).trans hm2)
  have hs : ContDiffAt ℝ 2 (fun g : ℝ => g^2 * G g) 0 :=
    (show ContDiffAt ℝ 2 (fun g : ℝ => g^2) 0 by fun_prop).mul hG
  have hdc : ContDiffAt ℝ 2 (fun _ : ℝ => d) 0 := contDiffAt_const
  rw [iteratedDeriv_const_add (by decide : 0 < (2:ℕ)) c] at h2
  rw [iteratedDeriv_fun_add hF hs] at h2
  rw [coeff_mul_sq (fun _ : ℝ => d) hdc,coeff_mul_sq G hG] at h2
  exact h2

/-- The moving frame has the same Taylor coefficients for the singleton mean
after multiplying by the two powers of the chart scale. -/
theorem singleton_frame_jets (I : FormalInput X Y) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb I.n) (he : ‖e‖ = 1) (v : Y → Amb I.n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y)
    (hI : ∀ j < 4, PowerSeries.coeff j (I.exponentAt y) = 0)
    (hodd : I.avgNoise (I.term 3 y) = 0) :
    let F (g : ℝ) := (I.avgNoise (I.term 2 y)).eval
      (movingLegs e v 0 o g)
    let G (g : ℝ) := (I.avgNoise (I.term 4 y)).eval
      (movingLegs e v 0 o g)
    (I.avgNoise (I.term 2 y)).eval (legValue e v 0) = F 0 ∧
      2*(I.avgNoise (I.term 4 y)).eval (legValue e v 0) =
        iteratedDeriv 2 F 0 + 2*G 0 := by
  let F (g : ℝ) := (I.avgNoise (I.term 2 y)).eval (movingLegs e v 0 o g)
  let G (g : ℝ) := (I.avgNoise (I.term 4 y)).eval (movingLegs e v 0 o g)
  let c := (I.avgNoise (I.term 2 y)).eval (legValue e v 0)
  let d := (I.avgNoise (I.term 4 y)).eval (legValue e v 0)
  have he' : inner ℝ e e = 1 := by simp [he]
  have hc : (fun g => ∫ z, scaledSample I (legValue e v (noiseRead z)) y g ∂gaussianLaw I)
      =ᶠ[𝓝 0] fun g => c+g^2*d := by
    apply Eventually.of_forall
    intro g
    dsimp only
    rw [scaled_mean_eval I hC e he v hv,hodd]
    simp [Gram.eval,c,d]
  have hm : (fun g => ∫ z, scaledSample I (movingLegs e v (noiseRead z) o g) y g
      ∂gaussianLaw I) =ᶠ[𝓝 0] fun g => F g+g^2*G g := by
    filter_upwards [moving_legs_tangent e he' v hv (0 : X → Amb I.n) o] with g h
    obtain ⟨h₁,h₂⟩ := h
    have h₃ : ‖chartSpin e (v o) g‖ = 1 := by
      change inner ℝ (chartSpin e (v o) g) (chartSpin e (v o) g) = 1 at h₁
      rw [real_inner_self_eq_norm_sq] at h₁
      nlinarith [norm_nonneg (chartSpin e (v o) g)]
    unfold movingLegs at *
    change ∀ z, inner ℝ (chartSpin e (v o) g) (anchorField e (v o) (v z) g) = 0 at h₂
    rw [scaled_mean_eval I hC _ h₃ _ h₂,hodd]
    simp [Gram.eval,F,G,movingLegs]
  have hF : ContDiffAt ℝ 2 F 0 :=
    mean_term_smooth I _ _ (chartSpin_smooth e (v o) 2)
      (fun z => anchorField_smooth e (v o) (v z) 2) y 2 (by decide)
  have hG : ContDiffAt ℝ 2 G 0 :=
    mean_term_smooth I _ _ (chartSpin_smooth e (v o) 2)
      (fun z => anchorField_smooth e (v o) (v z) 2) y 4 (by decide)
  have h := frame_mean_jets I hM hO e he v hv o y hI
  exact scalar_mean_jets hc hm hF hG h

end SigmaModel.DriftTorusMatch

