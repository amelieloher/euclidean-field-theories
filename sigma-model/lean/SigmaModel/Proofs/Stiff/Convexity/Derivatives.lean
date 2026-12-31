module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Second derivatives used by ConditionalConvexity

General facts for p.cpt.inverse, P2:L2520–2550: the second derivative of a composition,
of a convex function and the bound of a positive symmetric form by its quadratic form.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Filter
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The second derivative of a composition. -/
theorem fderiv2_comp {f : F → G} {Q : E → F} {x : E} (hf : ContDiffAt ℝ 2 f (Q x))
    (hQ : ContDiffAt ℝ 2 Q x) (u w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ Q)) x u w =
      fderiv ℝ (fderiv ℝ f) (Q x) (fderiv ℝ Q x u) (fderiv ℝ Q x w) +
        fderiv ℝ f (Q x) (fderiv ℝ (fderiv ℝ Q) x u w) := by
  have hQ1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Q y :=
    (hQ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (Q y) :=
    hQ.continuousAt.eventually
      ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have heq : fderiv ℝ (f ∘ Q) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f (Q y)).comp (fderiv ℝ Q y) := by
    filter_upwards [hQ1, hf1] with y h1 h2
    exact fderiv_comp y h2 h1
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (Q x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdQ : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := (hdf.hasFDerivAt.comp x (hQ.differentiableAt (by simp)).hasFDerivAt).clm_comp
    hdQ.hasFDerivAt
  rw [heq.fderiv_eq]
  change fderiv ℝ (fun y => ((fderiv ℝ f ∘ Q) y).comp (fderiv ℝ Q y)) x u w = _
  rw [h.fderiv]
  simp [add_comm]

/-- The first derivative along an affine map. -/
theorem fderiv_comp_affine {f : F → G} (L : E →L[ℝ] F) (c : F) {x : E}
    (hf : DifferentiableAt ℝ f (c + L x)) (h : E) :
    fderiv ℝ (fun y => f (c + L y)) x h = fderiv ℝ f (c + L x) (L h) := by
  have hL : HasFDerivAt (fun y => c + L y) L x := L.hasFDerivAt.const_add c
  have := hf.hasFDerivAt.comp x hL
  change fderiv ℝ (f ∘ fun y => c + L y) x h = _
  rw [this.fderiv]
  rfl

/-- The second derivative along an affine map. -/
theorem fderiv2_comp_affine {f : F → G} (L : E →L[ℝ] F) (c : F) {x : E}
    (hf : ContDiffAt ℝ 2 f (c + L x)) (h k : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (c + L y))) x h k =
      fderiv ℝ (fderiv ℝ f) (c + L x) (L h) (L k) := by
  have hQ : ContDiffAt ℝ 2 (fun y => c + L y) x :=
    (contDiff_const.add L.contDiff).contDiffAt
  have h1 : fderiv ℝ (fun y => c + L y) = fun _ => L := by
    funext y
    exact (L.hasFDerivAt.const_add c).fderiv
  change fderiv ℝ (fderiv ℝ (f ∘ fun y => c + L y)) x h k = _
  rw [fderiv2_comp (Q := fun y => c + L y) hf hQ, h1]
  simp

/-- A convex function has a nonnegative second derivative. -/
theorem fderiv2_nonneg_of_convex {f : E → ℝ} (hc : ConvexOn ℝ Set.univ f)
    (hf : ContDiff ℝ 2 f) (x h : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x h h := by
  let A : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + h)
  have hA : ∀ t : ℝ, A t = x + t • h := by
    intro t
    simp [A, AffineMap.lineMap_apply_module', add_comm]
  have hφ : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • h)) := by
    have := hc.comp_affineMap A
    rw [Set.preimage_univ] at this
    exact this.congr fun t _ => by simp [hA]
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • h) h t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + t • h) h) t :=
    fun t => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : HasFDerivAt (fun y => fderiv ℝ f y h)
      ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp x
      (hdf.differentiable (by simp) x).hasFDerivAt
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • h) h)
      (fderiv ℝ (fderiv ℝ f) x h h) 0 := hg.hasLineDerivAt h
  have hm : Monotone (deriv fun t : ℝ => f (x + t • h)) := by
    have := hφ.monotoneOn_deriv fun t _ => (hd1 t).differentiableAt
    exact monotoneOn_univ.mp this
  have he : (deriv fun t : ℝ => f (x + t • h)) = fun t => fderiv ℝ f (x + t • h) h :=
    funext fun t => (hd1 t).deriv
  rw [he] at hm
  have := hm.deriv_nonneg (x := 0)
  rwa [hd2.deriv] at this

/-- A symmetric positive form is bounded by the bound of its quadratic form. -/
theorem form_bound (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (h0 : ∀ v, 0 ≤ B v v) {κ : ℝ} (hκ : 0 ≤ κ) (h1 : ∀ v, B v v ≤ κ * ‖v‖ ^ 2)
    (v w : E) : |B v w| ≤ κ * ‖v‖ * ‖w‖ := by
  have hd : discrim (B w w) (2 * B v w) (B v v) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := h0 (v + t • w)
    have he : B (v + t • w) (v + t • w) =
        B w w * (t * t) + 2 * B v w * t + B v v := by
      simp only [map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hs w v]
      ring
    rwa [he] at h
  rw [discrim] at hd
  have h2 : (B v w) ^ 2 ≤ B v v * B w w := by nlinarith
  have h3 : B v v * B w w ≤ (κ * ‖v‖ ^ 2) * (κ * ‖w‖ ^ 2) :=
    mul_le_mul (h1 v) (h1 w) (h0 w) (by positivity)
  have h4 : (B v w) ^ 2 ≤ (κ * ‖v‖ * ‖w‖) ^ 2 := by
    refine (h2.trans h3).trans_eq ?_
    ring
  exact abs_le_of_sq_le_sq h4 (by positivity)

end SigmaModel.ConditionalConvexity
