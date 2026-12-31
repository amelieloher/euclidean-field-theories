module

public import Phi44.Proofs.S1314.Cubic.WickContractions

/-!
# Coordinate Leibniz rule for the score comparison

The third coordinate derivative is expanded into eight products.
The term with three derivatives on the gradient drops out for
a cubic polynomial, as in line 4812.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {F G : TorusField N → ℝ}

/-- The coordinate derivatives of a smooth field function are smooth. -/
public theorem cubic_sitePartial_smooth (hF : ContDiff ℝ ∞ F) (i : TorusSite N) :
    ContDiff ℝ ∞ (sitePartial i F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem product_partial (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : TorusSite N) :
    sitePartial i (F * G) = sitePartial i F * G + F * sitePartial i G := by
  funext φ
  exact cubic_partial_product_real (hF.differentiable (by simp)) (hG.differentiable (by simp)) i φ

private theorem add_partial (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : TorusSite N) :
    sitePartial i (F + G) = sitePartial i F + sitePartial i G := by
  funext φ
  unfold sitePartial
  rw [((hF.differentiable (by simp) φ).hasFDerivAt.add (hG.differentiable (by simp) φ).hasFDerivAt).fderiv]
  rfl

/-- Coordinate differentiation commutes with finite sums of smooth
functions. -/
public theorem cubic_sitePartial_sum {Y : Type} (s : Finset Y) (F : Y → TorusField N → ℝ)
    (hF : ∀ a ∈ s, ContDiff ℝ ∞ (F a)) (i : TorusSite N) :
    sitePartial i (fun φ => ∑ a ∈ s, F a φ) = fun φ => ∑ a ∈ s, sitePartial i (F a) φ := by
  funext φ
  have hd := HasFDerivAt.fun_sum fun a ha => (hF a ha).differentiable (by simp) φ |>.hasFDerivAt
  unfold sitePartial
  rw [hd.fderiv, _root_.sum_apply]

/-- The third coordinate derivative of a product, with all orders
inherited from the differentiation order. -/
public theorem cubic_sitePartial_product_three (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (i j k : TorusSite N) :
    let F₁ := sitePartial i F
    let F₂ := sitePartial j F
    let F₃ := sitePartial k F
    let F₁₂ := sitePartial j F₁
    let F₁₃ := sitePartial k F₁
    let F₂₃ := sitePartial k F₂
    let F₁₂₃ := sitePartial k F₁₂
    let G₁ := sitePartial i G
    let G₂ := sitePartial j G
    let G₃ := sitePartial k G
    let G₁₂ := sitePartial j G₁
    let G₁₃ := sitePartial k G₁
    let G₂₃ := sitePartial k G₂
    let G₁₂₃ := sitePartial k G₁₂
    sitePartial k (sitePartial j (sitePartial i (F * G))) =
      (F₁₂₃ * G + F₁₂ * G₃) + (F₁₃ * G₂ + F₁ * G₂₃) +
        ((F₂₃ * G₁ + F₂ * G₁₃) + (F₃ * G₁₂ + F * G₁₂₃)) := by
  intro F₁ F₂ F₃ F₁₂ F₁₃ F₂₃ F₁₂₃ G₁ G₂ G₃ G₁₂ G₁₃ G₂₃ G₁₂₃
  have hf₁ := cubic_sitePartial_smooth hF i
  have hf₂ := cubic_sitePartial_smooth hF j
  have hf₁₂ := cubic_sitePartial_smooth hf₁ j
  have hg₁ := cubic_sitePartial_smooth hG i
  have hg₂ := cubic_sitePartial_smooth hG j
  have hg₁₂ := cubic_sitePartial_smooth hg₁ j
  change _ = (F₁₂₃ * G + F₁₂ * G₃) + (F₁₃ * G₂ + F₁ * G₂₃) +
        ((F₂₃ * G₁ + F₂ * G₁₃) + (F₃ * G₁₂ + F * G₁₂₃))
  have hf₁G : ContDiff ℝ ∞ (F₁ * G) := hf₁.mul hG
  have hFg₁ : ContDiff ℝ ∞ (F * G₁) := hF.mul hg₁
  have hf₁₂G : ContDiff ℝ ∞ (F₁₂ * G) := hf₁₂.mul hG
  have hf₁g₂ : ContDiff ℝ ∞ (F₁ * G₂) := hf₁.mul hg₂
  have hf₂g₁ : ContDiff ℝ ∞ (F₂ * G₁) := hf₂.mul hg₁
  have hFg₁₂ : ContDiff ℝ ∞ (F * G₁₂) := hF.mul hg₁₂
  have hleft : ContDiff ℝ ∞ (F₁₂ * G + F₁ * G₂) := hf₁₂G.add hf₁g₂
  have hright : ContDiff ℝ ∞ (F₂ * G₁ + F * G₁₂) := hf₂g₁.add hFg₁₂
  rw [product_partial hF hG, add_partial hf₁G hFg₁, product_partial hf₁ hG, product_partial hF hg₁,
    add_partial hleft hright, add_partial hf₁₂G hf₁g₂, add_partial hf₂g₁ hFg₁₂,
    product_partial hf₁₂ hG, product_partial hf₁ hg₂, product_partial hf₂ hg₁, product_partial hF hg₁₂]

end Phi44.Proofs
