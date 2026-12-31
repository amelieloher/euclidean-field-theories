module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Differential
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives along orthogonal flows

The constant norm in L458–L459 gives the pointwise energy used in L7748.
Invariance of spherical area makes the integral of a rotation derivative zero.
-/

public section

namespace SigmaModel.Bg.Harmonics

open MeasureTheory

private theorem flow_diff {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Amb n →L[ℝ] Amb n) (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : ∀ (t : ℝ) (v : Amb n), HasDerivAt (fun s => g s v) (A (g t v)) t)
    {F : Amb n → E} (hF : Differentiable ℝ F) (q : Amb n) (t : ℝ) :
    HasDerivAt (fun s => F (g s q)) (rotateDeriv A F (g t q)) t :=
  (hF (g t q)).hasFDerivAt.comp_hasDerivAt t (hg t q)

theorem inner_rotateDeriv_twice {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    {F : Amb n → E} (hF : ContDiff ℝ ⊤ F) (hn : ∀ q : Sph n, ‖F q‖ = 1) (q : Sph n) :
    inner ℝ (rotateDeriv A (rotateDeriv A F) q) (F q) = -‖rotateDeriv A F q‖ ^ 2 := by
  obtain ⟨g, _, hg0, _, hgd⟩ := RotationFlow.proof n A hA
  have hd := flow_diff A g hgd (hF.differentiable (by simp))
  have hD := flow_diff A g hgd ((rotateDeriv_smooth A hF).differentiable (by simp))
  have ho (p : Sph n) : inner ℝ (rotateDeriv A F p) (F p) = 0 := by
    have he : (fun t => inner ℝ (F (g t p)) (F (g t p))) = fun _ : ℝ => 1 := by
      funext t
      have ht := hn (rotSpin (g t) p)
      change ‖F (g t p)‖ = 1 at ht
      rw [real_inner_self_eq_norm_sq, ht, one_pow]
    have h := (hd p 0).inner ℝ (hd p 0)
    rw [he, hg0] at h
    have hz := h.unique (hasDerivAt_const _ _)
    linarith only [hz, real_inner_comm (F p) (rotateDeriv A F p)]
  have he : (fun t => inner ℝ (rotateDeriv A F (g t q)) (F (g t q))) = fun _ : ℝ => 0 :=
    funext fun t => ho (rotSpin (g t) q)
  have h := (hD q 0).inner ℝ (hd q 0)
  rw [he, hg0] at h
  have hz := h.unique (hasDerivAt_const _ _)
  rw [real_inner_self_eq_norm_sq] at hz
  linarith only [hz]

theorem integral_rotateDeriv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    {F : Amb n → E} (hF : ContDiff ℝ ⊤ F) :
    (∫ q : Sph n, rotateDeriv A F q ∂sphUnif n) = 0 := by
  obtain ⟨g, _, hg0, _, hgd⟩ := RotationFlow.proof n A hA
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (t : ℝ) (q : Sph n) := F (g t q)
  let f' (t : ℝ) (q : Sph n) := rotateDeriv A F (g t q)
  have hfd (t : ℝ) (q : Sph n) : HasDerivAt (fun s => f s q) (f' t q) t :=
    flow_diff A g hgd (hF.differentiable (by simp)) q t
  have hfc (t : ℝ) : Continuous (f t) :=
    hF.continuous.comp ((g t).continuous.comp continuous_subtype_val)
  have hc : Continuous (fun q : Sph n => rotateDeriv A F q) :=
    (rotateDeriv_smooth A hF).continuous.comp continuous_subtype_val
  have hf0 : f 0 = fun q : Sph n => F q := funext fun q => congrArg F (hg0 q)
  have hf'0 : f' 0 = fun q : Sph n => rotateDeriv A F q :=
    funext fun q => congrArg (rotateDeriv A F) (hg0 q)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hbound (q : Sph n) (t : ℝ) : ‖f' t q‖ ≤ C := hC (rotSpin (g t) q) (Set.mem_univ _)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphUnif n)
    (F := f) (F' := f') (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => C)
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (hfc t).aestronglyMeasurable)
    ((hfc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf'0.symm ▸ hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q t _ => hbound q t) (integrable_const C)
    (Filter.Eventually.of_forall fun q t _ => hfd t q)).2
  have he : (fun t => ∫ q, f t q ∂sphUnif n) = fun _ : ℝ => ∫ q : Sph n, F q ∂sphUnif n := by
    funext t
    have hp := SphereUniform.proof n (g t)
    have hm := (hF.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (μ := (sphUnif n).map (rotSpin (g t)))
    have he := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at he
    exact he.symm
  rw [he, hf'0] at key
  exact key.unique (hasDerivAt_const _ _)

end SigmaModel.Bg.Harmonics
