module

public import SigmaModel.Proofs.Bg.Sphere.Polar.Polar
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SphereNoiseDerivative

At L3836–L3839, differentiation along a path of poles and the mean-chord estimate
give the integrated bound on the derivative of the spherical noise density.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.Bg

local instance (n : ℕ) : IsFiniteMeasure (sphUnif n) := by
  unfold sphUnif
  infer_instance

private theorem tangent_of_spin_path {n : ℕ} {v : ℝ → Sph n} {w : Amb n}
    (hv : HasDerivAt (fun t => (v t : Amb n)) w 0) :
    inner ℝ (v 0 : Amb n) w = 0 := by
  have h := hv.norm_sq
  have hf : (fun t => ‖(v t : Amb n)‖ ^ 2) = fun _ : ℝ => (1 : ℝ) := by
    funext t
    simp
  rw [hf] at h
  have hzero := h.unique (hasDerivAt_const 0 (1 : ℝ))
  linarith

private theorem noise_normalizer_eq {n : ℕ} (b : ℝ) (v w : Sph n) :
    (∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - (v : Amb n)‖ ^ 2 / 2) ∂sphUnif n) =
      ∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - (w : Amb n)‖ ^ 2 / 2) ∂sphUnif n := by
  obtain ⟨g, hg⟩ := SpherePolar.exists_spinRotation v w
  have hp := SpherePolar.spinRotation_measurePreserving g
  have hcomp := hp.integral_comp (SpherePolar.spinRotation g).measurableEmbedding
    (fun q : Sph n => Real.exp (-b * ‖(q : Amb n) - (w : Amb n)‖ ^ 2 / 2))
  simp only [← Subtype.dist_eq, ← dist_eq_norm_sub] at hcomp ⊢
  simpa only [← hg, SpherePolar.spinRotation_dist] using hcomp

private theorem noise_density_deriv {n : ℕ} (b : ℝ) {v : ℝ → Sph n} {w : Amb n}
    (hv : HasDerivAt (fun t => (v t : Amb n)) w 0) (q : Sph n) :
    HasDerivAt (fun t => outputDensity b (v t) q)
      (b * inner ℝ w (q : Amb n) * outputDensity b (v 0) q) 0 := by
  let z := ∫ p : Sph n, Real.exp (-b * ‖(p : Amb n) - (v 0 : Amb n)‖ ^ 2 / 2) ∂sphUnif n
  have hf : (fun t => outputDensity b (v t) q) =
      fun t => Real.exp (-b * ‖(q : Amb n) - (v t : Amb n)‖ ^ 2 / 2) / z := by
    funext t
    rw [outputDensity, noise_normalizer_eq b (v t) (v 0)]
  rw [hf]
  have hsq := ((hasDerivAt_const (0 : ℝ) (q : Amb n)).sub hv).norm_sq
  have he := (((hsq.const_mul (-b)).div_const 2).exp).div_const z
  convert he using 1
  simp only [outputDensity, z, Pi.sub_apply, zero_sub, inner_neg_right, inner_sub_left,
    tangent_of_spin_path hv, sub_zero, real_inner_comm (q : Amb n) w]
  ring

private theorem abs_noise_density_deriv_le {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    {v q : Sph n} {w : Amb n} (hw : inner ℝ (v : Amb n) w = 0)
    (hq : 0 ≤ outputDensity b v q) :
    |b * inner ℝ w (q : Amb n) * outputDensity b v q| ≤
      (b * ‖w‖) * (outputDensity b v q * dist v q) := by
  have hi : |inner ℝ w (q : Amb n)| ≤ ‖w‖ * dist v q := by
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]
    have hw' : inner ℝ w (v : Amb n) = 0 := (real_inner_comm _ _).trans hw
    simpa only [inner_sub_right, hw', sub_zero]
      using abs_real_inner_le_norm w ((q : Amb n) - (v : Amb n))
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hq]
  calc
    b * |inner ℝ w (q : Amb n)| * outputDensity b v q
        ≤ b * (‖w‖ * dist v q) * outputDensity b v q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hb) hq
    _ = _ := by ring

theorem SphereNoiseDerivative.proof : SphereNoiseDerivative.Stmt := by
  intro n hn
  obtain ⟨C, hC, hpolar⟩ := SpherePolar.proof n hn
  refine ⟨C, hC, ?_⟩
  intro b hb v w hv
  obtain ⟨hi, hmean⟩ := hpolar b hb (v 0)
  let D := fun q : Sph n => b * inner ℝ w (q : Amb n) * outputDensity b (v 0) q
  have hD : Integrable D (sphUnif n) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold D outputDensity
      fun_prop
    · exact HasCompactSupport.of_compactSpace D
  refine ⟨noise_density_deriv b hv, hD, ?_⟩
  have hdiff : (∫ q, |D q| ∂sphUnif n) ≤
      (b * ‖w‖) * (∫ q, outputDensity b (v 0) q * dist (v 0) q ∂sphUnif n) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hD.abs (hi.const_mul _) (Filter.Eventually.of_forall fun q =>
      abs_noise_density_deriv_le (by positivity) (tangent_of_spin_path hv)
        (SpherePolar.outputDensity_nonneg _ _ _))
  calc
    (∫ q, |D q| ∂sphUnif n) ≤
        (b * ‖w‖) * (C / Real.sqrt b) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hmean (by positivity))
    _ = C * Real.sqrt b * ‖w‖ := by
      have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 (by positivity)
      field_simp
      rw [Real.sq_sqrt (show 0 ≤ b by positivity)]
      ring

end SigmaModel.Bg
