module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-! Scalar Taylor estimate for the saving at P2:L1400–1404. -/

public section

namespace SigmaModel.ReplaceBoundary
open Set

/-- A scalar Taylor bound from the mean value theorem, allowing endpoint derivatives. -/
theorem scalar_saving {f g h : ℝ → ℝ} {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hf : ∀ t ∈ Icc 0 a, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 a, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc 0 a, h t ≤ H) :
    f a ≤ f 0 + a*g 0 + H*a^2 := by
  have hgd : DifferentiableOn ℝ g (Icc 0 a) :=
    fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
  have hfd : DifferentiableOn ℝ f (Icc 0 a) :=
    fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
  have h0 : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,ha⟩
  have h1 : a ∈ Icc 0 a := ⟨ha,le_rfl⟩
  have hbound (t : ℝ) (ht : t ∈ Icc 0 a) : g t ≤ g 0 + H*a := by
    have hb := (convex_Icc (0:ℝ) a).image_sub_le_mul_sub_of_deriv_le
      hgd.continuousOn (hgd.mono interior_subset)
      (fun s hs => by rw [(hg s (interior_subset hs)).deriv]; exact hh s (interior_subset hs))
      0 h0 t ht ht.1
    linarith [mul_le_mul_of_nonneg_left ht.2 hH]
  have hb := (convex_Icc (0:ℝ) a).image_sub_le_mul_sub_of_deriv_le
    hfd.continuousOn (hfd.mono interior_subset)
    (fun s hs => by rw [(hf s (interior_subset hs)).deriv]; exact hbound s (interior_subset hs))
    0 h0 a h1 ha
  linarith

end SigmaModel.ReplaceBoundary
