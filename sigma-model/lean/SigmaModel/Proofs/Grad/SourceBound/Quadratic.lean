module

public import SigmaModel.Proofs.Grad.SourceBound.Potential
public import SigmaModel.Proofs.Stiff.Interpolation.Forms
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# GradSourceBound, the compressed quadratic
P2:L3162–3167. The off-diagonal derivative is the difference of the two skew generators.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift ConditionalInterpolation Finset

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

def quadraticKernel (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (x y : g.X) : Amb d →L[ℝ] Amb d :=
  g.A D.φ D.incoming.K x y • (F x).adjoint.comp ((k y - k x).comp (F y))

private theorem kernel_apply (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (x y : g.X) (u v : Amb d) :
    inner ℝ u (quadraticKernel (D := D) F k x y v) =
      g.A D.φ D.incoming.K x y * inner ℝ (F x u) ((k y - k x) (F y v)) := by
  simp only [quadraticKernel, smul_apply, real_inner_smul_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

private theorem kernel_symm (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (hk : ∀ x, Bg.SpinSkew (k x))
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (x y : g.X) (u v : Amb d) :
    inner ℝ u (quadraticKernel (D := D) F k x y v) =
      inner ℝ v (quadraticKernel (D := D) F k y x u) := by
  rw [kernel_apply, kernel_apply, hA x y]
  congr 1
  simp only [sub_apply, inner_sub_right]
  calc
    _ = inner ℝ (k y (F y v)) (F x u) - inner ℝ (k x (F y v)) (F x u) :=
      congrArg₂ (· - ·) (real_inner_comm _ _) (real_inner_comm _ _)
    _ = _ := by rw [hk y, hk x]; ring

private theorem dotQuad_eq (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (hk : ∀ x, Bg.SpinSkew (k x))
    (z : EuclidCoords g.X d) :
    dotQuad (D := D) F (fun x => (k x).comp (F x)) z =
      (∑ x, ∑ y, inner ℝ (euclidSite z x)
        (quadraticKernel (D := D) F k x y (euclidSite z y))) / 2 := by
  unfold dotQuad
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [kernel_apply]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, inner_sub_right]
  rw [hk x (F x (euclidSite z x)) (F y (euclidSite z y))]
  ring

/-- Derivative of the moving compressed quadratic in a single coordinate. -/
theorem dotQuad_gradient (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (hk : ∀ x, Bg.SpinSkew (k x))
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (z : EuclidCoords g.X d) (x : g.X) :
    euclidSite (euclidGrad (dotQuad (D := D) F (fun y => (k y).comp (F y))) z) x =
      ∑ y, quadraticKernel (D := D) F k x y (euclidSite z y) := by
  let K := quadraticKernel (D := D) F k
  let Q := fun z : EuclidCoords g.X d =>
    (∑ a, ∑ b, inner ℝ (siteL a z) (K a b (siteL b z))) * (2 : ℝ)⁻¹
  have hQ : dotQuad (D := D) F (fun y => (k y).comp (F y)) = Q := by
    funext z
    exact (dotQuad_eq F k hk z).trans (div_eq_mul_inv _ _)
  rw [hQ]
  ext i
  change Bg.coordDeriv (x,i) Q z = (∑ y, K x y (euclidSite z y)) i
  let e : Amb d := EuclideanSpace.single i 1
  let v : EuclidCoords g.X d := Pi.single (x,i) 1
  have h (t : g.X) : siteL t v = if t = x then e else 0 := by
    rw [show v = ins x e from (ins_single x i).symm, siteL_ins]
  have hfd (a b : g.X) :
      HasFDerivAt (fun s : EuclidCoords g.X d => inner ℝ (siteL a s) (K a b (siteL b s)))
        ((innerSL ℝ (siteL a z)).comp ((K a b).comp (siteL b)) +
          (innerSL ℝ (K a b (siteL b z))).comp (siteL a)) z := by
    refine (HasFDerivAt.inner ℝ (siteL a).hasFDerivAt
      ((K a b).comp (siteL b)).hasFDerivAt).congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, add_apply, innerSL_apply_apply]
    rw [real_inner_comm (siteL a u)]
  have hg :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => hfd a b).mul_const (2 : ℝ)⁻¹
  unfold Bg.coordDeriv
  change fderiv ℝ Q z v = _
  rw [hg.fderiv]
  simp only [smul_apply, smul_eq_mul, _root_.sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  have hfirst : ∑ a, ∑ b, inner ℝ (siteL a z) (K a b (siteL b v)) =
      ∑ b, inner ℝ e (K x b (siteL b z)) := by
    have hs (a : g.X) : ∑ b, inner ℝ (siteL a z) (K a b (siteL b v)) =
        inner ℝ e (K x a (siteL a z)) := by
      rw [sum_eq_single x]
      · rw [h x, ite_eq_left rfl]
        exact kernel_symm F k hk hA a x _ _
      · intro b _ hbx
        rw [h b, ite_eq_right hbx, map_zero, inner_zero_right]
      · simp
    exact sum_congr rfl fun a _ => hs a
  have hsecond : ∑ a, ∑ b, inner ℝ (K a b (siteL b z)) (siteL a v) =
      ∑ b, inner ℝ e (K x b (siteL b z)) := by
    rw [sum_eq_single x]
    · simp only [h x]
      exact sum_congr rfl fun b _ => real_inner_comm _ _
    · intro a _ hax
      simp [h a, hax]
    · simp
  simp_rw [sum_add_distrib]
  rw [hfirst, hsecond, ← inner_sum]
  have he (u : Amb d) : inner ℝ e u = u i := by
    simp [e, EuclideanSpace.inner_single_left]
  rw [he]
  simp only [siteL_apply]
  ring

theorem kernel_bound (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (hF : ∀ x, ‖F x‖ ≤ 1) (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (x y : g.X) :
    ‖quadraticKernel (D := D) F k x y‖ ≤ |g.A D.φ D.incoming.K x y| * ‖k y-k x‖ := by
  rw [quadraticKernel, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    (abs_nonneg _)
  rw [ContinuousLinearMap.adjoint.norm_map]
  calc
    _ ≤ 1 * (‖k y-k x‖ * ‖F y‖) :=
      mul_le_mul (hF x) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hF y)

@[simp] theorem kernel_diagonal (F : g.X → Amb d →L[ℝ] Amb (d+1))
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (x : g.X) :
    quadraticKernel (D := D) F k x x = 0 := by
  simp [quadraticKernel]

end

end SigmaModel.GradSourceBound



