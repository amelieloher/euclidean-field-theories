module

public import SigmaModel.Proofs.Spin.Contraction.AmbientOutput
public import SigmaModel.Statements.Prob.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent derivatives of extensions on sphere products (P2:L1839–1845)

The normalized curve argument adapts Spin/Contraction/TangentAgreement.lean.
-/

public section

namespace SigmaModel.ProbJacobian

open Bg Filter SpinContraction
open scoped Topology

theorem tangent_normalized_curve {n : ℕ} (e : Sph n) (v : Amb n)
    (hv : inner ℝ (e : Amb n) v = 0) :
    HasDerivAt (fun t : ℝ => (normalizedSpin e ((e : Amb n) + t • v) : Amb n)) v 0 := by
  let q := fun t : ℝ => (e : Amb n) + t • v
  have hq : HasDerivAt q v 0 := by
    simpa [q] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add (e : Amb n)
  have he : q 0 = (e : Amb n) := by simp [q]
  have hnorm : ‖q 0‖ = 1 := by simp [he]
  have hD : HasDerivAt (fun t => ‖q t‖) 0 0 := by
    have hs := hq.norm_sq
    rw [he, hv, mul_zero] at hs
    have H := hs.sqrt (by rw [hnorm]; norm_num)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), zero_div, hnorm] using H
  have H := (hD.inv (by simp [hnorm])).smul hq
  change HasDerivAt (fun t => ‖q t‖⁻¹ • q t)
    (‖q 0‖⁻¹ • v + (-0 / ‖q 0‖ ^ 2) • q 0) 0 at H
  rw [hnorm] at H
  norm_num at H
  refine H.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ t : ℝ in 𝓝 0, q t ≠ 0 :=
    hq.continuousAt.eventually_ne (norm_ne_zero_iff.mp (by simp [hnorm]))
  filter_upwards [hne] with t ht
  exact normalizedSpin_coe e ht

variable {I : Type*} [Fintype I] {n : ℕ}

omit [Fintype I] in
/-- A tangent direction is realized by a differentiable curve of configurations. -/
theorem exists_tangent_curve (q : Config I n) (v : I → Amb n)
    (hv : ∀ i, inner ℝ (q i : Amb n) (v i) = 0) :
    ∃ c : ℝ → Config I n, c 0 = q ∧ HasDerivAt (ambientConfig ∘ c) v 0 := by
  let c (t : ℝ) : Config I n := fun i => normalizedSpin (q i) ((q i : Amb n) + t • v i)
  refine ⟨c, ?_, hasDerivAt_pi.mpr fun i => tangent_normalized_curve (q i) (v i) (hv i)⟩
  funext i
  simp [c]

/-- The derivative of an ambient extension of a sphere map preserves tangent directions. -/
theorem derivative_tangent (T : Config I n → Config I n) (F : (I → Amb n) → I → Amb n)
    (q : Config I n) (hF : DifferentiableAt ℝ F (ambientConfig q))
    (he : ∀ p, F (ambientConfig p) = ambientConfig (T p))
    (v : I → Amb n) (hv : ∀ i, inner ℝ (q i : Amb n) (v i) = 0) :
    ∀ i, inner ℝ (T q i : Amb n) (fderiv ℝ F (ambientConfig q) v i) = 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_tangent_curve q v hv
  have h := hF.hasFDerivAt
  have hp : (ambientConfig ∘ c) 0 = ambientConfig q := by simp [hc0]
  rw [← hp] at h
  have hd := h.comp_hasDerivAt 0 hc
  rw [hp] at hd
  intro i
  have hi := hasDerivAt_pi.mp hd i
  have hn := hi.norm_sq
  have hconst : (fun t : ℝ => ‖(F ∘ ambientConfig ∘ c) t i‖ ^ 2) =
      fun _ => (1 : ℝ) := by
    funext t
    simp [Function.comp_def, he, ambientConfig]
  have hx : (F ∘ ambientConfig ∘ c) 0 i = (T q i : Amb n) := by
    simp [Function.comp_def, hc0, he, ambientConfig]
  rw [hx, hconst] at hn
  have hz := hn.unique (hasDerivAt_const 0 (1 : ℝ))
  linarith

end SigmaModel.ProbJacobian
