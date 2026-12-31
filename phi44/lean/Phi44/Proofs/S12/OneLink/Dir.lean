module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Directional derivatives and the differentiated equation of a column (Lemma 12.1, lines 3908–3912)

`oneLinkDir f v` is the derivative of `f` in the direction `v`. For smooth functions the directional derivatives commute, and
differentiating the equation of the Helffer–Sjöstrand operator in a direction `δ` gives the equation for the derivative
of the column, with the right-hand side of lines 3909–3912.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

section Dir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `f` in the direction `v`. -/
@[expose] public noncomputable def oneLinkDir (f : E → ℝ) (v : E) : E → ℝ := fun p => fderiv ℝ f p v

public theorem oneLinkDir_contDiff {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (oneLinkDir f v) := by
  unfold oneLinkDir
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

public theorem oneLinkDir_dir {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) (p : E) :
    oneLinkDir (oneLinkDir f v) w p = fderiv ℝ (fderiv ℝ f) p w v := by
  unfold oneLinkDir
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have := fderiv_clm_apply hd (differentiableAt_const v) (𝕜 := ℝ)
  have h2 : fderiv ℝ (fun y => fderiv ℝ f y v) p = ((fderiv ℝ (fderiv ℝ f) p).flip v) := by
    simpa using this
  rw [h2]
  rfl

public theorem oneLinkDir_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) :
    oneLinkDir (oneLinkDir f v) w = oneLinkDir (oneLinkDir f w) v := by
  funext p
  rw [oneLinkDir_dir hf, oneLinkDir_dir hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) w v

public theorem oneLinkDir_mul {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) (p : E) :
    oneLinkDir (fun q => f q * g q) v p = f p * oneLinkDir g v p + g p * oneLinkDir f v p := by
  unfold oneLinkDir
  rw [fderiv_fun_mul (hf p) (hg p)]
  simp

public theorem oneLinkDir_add {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) (p : E) :
    oneLinkDir (fun q => f q + g q) v p = oneLinkDir f v p + oneLinkDir g v p := by
  unfold oneLinkDir
  rw [fderiv_fun_add (hf p) (hg p)]
  rfl

public theorem oneLinkDir_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) (p : E) :
    oneLinkDir (fun q => f q - g q) v p = oneLinkDir f v p - oneLinkDir g v p := by
  unfold oneLinkDir
  rw [fderiv_fun_sub (hf p) (hg p)]
  rfl

public theorem oneLinkDir_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) (v : E) (p : E) :
    oneLinkDir (fun q => ∑ i ∈ s, f i q) v p = ∑ i ∈ s, oneLinkDir (f i) v p := by
  unfold oneLinkDir
  rw [fderiv_fun_sum (fun i _ => hf i p)]
  simp

public theorem oneLinkDir_const (c : ℝ) (v : E) : oneLinkDir (fun _ : E => c) v = fun _ => 0 := by
  funext p; simp [oneLinkDir]

end Dir

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [Fintype X]

/-- **The differentiated equation** (paper lines 3908–3912). If the columns `G z` of a matrix satisfy
`∑_z (∂_zW ∂_zG_u - ∂_z²G_u) + ∑_z ∂_u∂_zW G_z = R_u` at every point (`∂_z` is the derivative in the direction `ι z`),
then the derivative `∂_δ G` in any direction `δ` satisfies the same equation with the right-hand side
`-∑_z (∂_δ∂_zW) ∂_zG_u - ∑_z (∂_δ∂_u∂_zW) G_z`. -/
public theorem oneLink_diff_equation (ι : X → E) (W : E → ℝ) (G : X → E → ℝ) (R : X → ℝ)
    (hW : ContDiff ℝ ∞ W) (hG : ∀ z, ContDiff ℝ ∞ (G z))
    (heq : ∀ (p : E) (u : X),
      ∑ z, (oneLinkDir W (ι z) p * oneLinkDir (G u) (ι z) p - oneLinkDir (oneLinkDir (G u) (ι z)) (ι z) p)
        + ∑ z, oneLinkDir (oneLinkDir W (ι z)) (ι u) p * G z p = R u)
    (δ : E) (p : E) (u : X) :
    ∑ z, (oneLinkDir W (ι z) p * oneLinkDir (oneLinkDir (G u) δ) (ι z) p
        - oneLinkDir (oneLinkDir (oneLinkDir (G u) δ) (ι z)) (ι z) p)
      + ∑ z, oneLinkDir (oneLinkDir W (ι z)) (ι u) p * oneLinkDir (G z) δ p
    = - ∑ z, oneLinkDir (oneLinkDir W (ι z)) δ p * oneLinkDir (G u) (ι z) p
      - ∑ z, oneLinkDir (oneLinkDir (oneLinkDir W (ι z)) (ι u)) δ p * G z p := by
  have d1 {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) : Differentiable ℝ (oneLinkDir f v) :=
    (oneLinkDir_contDiff hf v).differentiable (by simp)
  have dg {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)
  have hA (z : X) : ContDiff ℝ ∞ (oneLinkDir W (ι z)) := oneLinkDir_contDiff hW _
  have hB (z : X) : ContDiff ℝ ∞ (oneLinkDir (G u) (ι z)) := oneLinkDir_contDiff (hG u) _
  have hC (z : X) : ContDiff ℝ ∞ (oneLinkDir (oneLinkDir (G u) (ι z)) (ι z)) :=
    oneLinkDir_contDiff (hB z) _
  have hE (z : X) : ContDiff ℝ ∞ (oneLinkDir (oneLinkDir W (ι z)) (ι u)) :=
    oneLinkDir_contDiff (hA z) _
  have hfun : (fun q => ∑ z, (oneLinkDir W (ι z) q * oneLinkDir (G u) (ι z) q
        - oneLinkDir (oneLinkDir (G u) (ι z)) (ι z) q)
      + ∑ z, oneLinkDir (oneLinkDir W (ι z)) (ι u) q * G z q) = fun _ => R u := funext fun q => heq q u
  have h0 := congrArg (fun f => oneLinkDir f δ p) hfun
  simp only [oneLinkDir_const] at h0
  have hm (z : X) : Differentiable ℝ (fun q => oneLinkDir W (ι z) q * oneLinkDir (G u) (ι z) q) :=
    (dg (hA z)).mul (dg (hB z))
  have hd1 (z : X) : Differentiable ℝ (fun q => oneLinkDir W (ι z) q * oneLinkDir (G u) (ι z) q
      - oneLinkDir (oneLinkDir (G u) (ι z)) (ι z) q) := (hm z).sub (dg (hC z))
  have hd2 (z : X) : Differentiable ℝ (fun q => oneLinkDir (oneLinkDir W (ι z)) (ι u) q * G z q) :=
    (dg (hE z)).mul (dg (hG z))
  have hS1 : oneLinkDir (fun q => ∑ z, (oneLinkDir W (ι z) q * oneLinkDir (G u) (ι z) q
      - oneLinkDir (oneLinkDir (G u) (ι z)) (ι z) q)) δ p
      = ∑ z, (oneLinkDir W (ι z) p * oneLinkDir (oneLinkDir (G u) (ι z)) δ p
        + oneLinkDir (G u) (ι z) p * oneLinkDir (oneLinkDir W (ι z)) δ p
        - oneLinkDir (oneLinkDir (oneLinkDir (G u) (ι z)) (ι z)) δ p) := by
    rw [oneLinkDir_sum univ hd1]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [oneLinkDir_sub (hm z) (dg (hC z)), oneLinkDir_mul (dg (hA z)) (dg (hB z))]
  have hS2 : oneLinkDir (fun q => ∑ z, oneLinkDir (oneLinkDir W (ι z)) (ι u) q * G z q) δ p
      = ∑ z, (oneLinkDir (oneLinkDir W (ι z)) (ι u) p * oneLinkDir (G z) δ p
        + G z p * oneLinkDir (oneLinkDir (oneLinkDir W (ι z)) (ι u)) δ p) := by
    rw [oneLinkDir_sum univ hd2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [oneLinkDir_mul (dg (hE z)) (dg (hG z))]
  rw [oneLinkDir_add (Differentiable.fun_sum fun z _ => hd1 z) (Differentiable.fun_sum fun z _ => hd2 z),
    hS1, hS2] at h0
  have c1 (z : X) : oneLinkDir (oneLinkDir (G u) (ι z)) δ = oneLinkDir (oneLinkDir (G u) δ) (ι z) :=
    oneLinkDir_comm (hG u) _ _
  have c2 (z : X) : oneLinkDir (oneLinkDir (oneLinkDir (G u) (ι z)) (ι z)) δ
      = oneLinkDir (oneLinkDir (oneLinkDir (G u) δ) (ι z)) (ι z) := by
    rw [← oneLinkDir_comm (hB z), c1 z]
  simp only [c1, c2] at h0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm] at h0 ⊢
  linarith

end Equation

end Phi44.Proofs
