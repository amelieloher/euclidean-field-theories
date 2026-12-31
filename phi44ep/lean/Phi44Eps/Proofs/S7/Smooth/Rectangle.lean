module

public import Phi44Eps.Proofs.S7.Smooth.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Partial derivatives on a rectangle that contains its boundary

For the last sentence of Step 3 in the proof of Proposition 7.1 (`paper/phi44eps.tex`, lines 1742–1744).

* `continuousOn_of_partial`: a function with bounded partial derivatives is continuous.
* `BoundedSmooth.succ`: a function whose partial derivatives are of class `C^k` is of class `C^{k+1}`.
-/

public section

open Filter Set
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.FlowSmooth

variable {k : ℕ} {f f₁ f₂ : ℝ × ℝ → ℝ} {u u₁ u₂ : ℝ≥0∞}

section Rectangle

variable {a b a' b' : ℝ}

private theorem image_sub_le {g g' : ℝ → ℝ} {C : ℝ} (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t) (hC : ∀ t ∈ Icc a b, |g' t| ≤ C) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : |g t - g s| ≤ C * |t - s| :=
  (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg hC hs ht

/-- A function with bounded partial derivatives on a rectangle is continuous. -/
theorem continuousOn_of_partial {C : ℝ} (h₁ : ∀ p ∈ Icc a b ×ˢ Icc a' b', HasDerivWithinAt (fun r => f (r, p.2)) (f₁ p) (Icc a b) p.1)
    (h₂ : ∀ p ∈ Icc a b ×ˢ Icc a' b', HasDerivWithinAt (fun s => f (p.1, s)) (f₂ p) (Icc a' b') p.2)
    (hC₁ : ∀ p ∈ Icc a b ×ˢ Icc a' b', |f₁ p| ≤ C) (hC₂ : ∀ p ∈ Icc a b ×ˢ Icc a' b', |f₂ p| ≤ C) : ContinuousOn f (Icc a b ×ˢ Icc a' b') := by
  intro p hp
  have hb : ∀ q ∈ Icc a b ×ˢ Icc a' b', |f q - f p| ≤ C * |q.1 - p.1| + C * |q.2 - p.2| := fun q hq => by
    have h3 := image_sub_le (g := fun r => f (r, q.2)) (fun t ht => h₁ (t, q.2) ⟨ht, hq.2⟩) (fun t ht => hC₁ (t, q.2) ⟨ht, hq.2⟩) hp.1 hq.1
    have h4 := image_sub_le (g := fun s => f (p.1, s)) (fun t ht => h₂ (p.1, t) ⟨hp.1, ht⟩) (fun t ht => hC₂ (p.1, t) ⟨hp.1, ht⟩) hp.2 hq.2
    exact (abs_sub_le (f q) (f (p.1, q.2)) (f p)).trans (add_le_add h3 h4)
  have h5 : Tendsto (fun q : ℝ × ℝ => C * |q.1 - p.1| + C * |q.2 - p.2|) (𝓝[Icc a b ×ˢ Icc a' b'] p) (𝓝 0) := by
    have h6 : Continuous fun q : ℝ × ℝ => C * |q.1 - p.1| + C * |q.2 - p.2| := by fun_prop
    simpa using (h6.tendsto p).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h5)
  filter_upwards [self_mem_nhdsWithin] with q hq using hb q hq

/-- Partial derivatives on a rectangle, the first one continuous, give the derivative. -/
private theorem hasFDerivWithinAt_of_partial (h₁ : ∀ p ∈ Icc a b ×ˢ Icc a' b', HasDerivWithinAt (fun r => f (r, p.2)) (f₁ p) (Icc a b) p.1)
    (h₂ : ∀ p ∈ Icc a b ×ˢ Icc a' b', HasDerivWithinAt (fun s => f (p.1, s)) (f₂ p) (Icc a' b') p.2)
    (hc : ContinuousOn f₁ (Icc a b ×ˢ Icc a' b')) {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc a' b') :
    HasFDerivWithinAt f (f₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + f₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc a b ×ˢ Icc a' b') p := by
  have e2 := (h₂ p hp).hasFDerivWithinAt.comp p hasFDerivWithinAt_snd (fun q hq => hq.2 : MapsTo Prod.snd (Icc a b ×ˢ Icc a' b') (Icc a' b'))
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun η hη => ?_)
  have h3 := Asymptotics.isLittleO_iff.1 e2.isLittleO (half_pos hη)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hc p hp) (η / 2) (half_pos hη)
  filter_upwards [h3, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ)] with q hq hqK hqδ
  have h4 : |f q - f (p.1, q.2) - f₁ p * (q.1 - p.1)| ≤ η / 2 * |q.1 - p.1| := by
    have hsub : uIcc p.1 q.1 ⊆ Icc a b := ordConnected_Icc.uIcc_subset hp.1 hqK.1
    have h5 (t : ℝ) (ht : t ∈ uIcc p.1 q.1) : HasDerivWithinAt (fun r => f (r, q.2) - f₁ p * r) (f₁ (t, q.2) - f₁ p) (uIcc p.1 q.1) t := by
      have h6 := ((h₁ (t, q.2) ⟨hsub ht, hqK.2⟩).mono hsub).sub ((hasDerivWithinAt_id t _).const_mul (f₁ p))
      rw [mul_one] at h6
      exact h6
    have h7 := (convex_uIcc p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := η / 2) h5 (fun t ht => by
      refine (hδ' (x := (t, q.2)) ⟨hsub ht, hqK.2⟩ ?_).le
      refine lt_of_le_of_lt ?_ hqδ
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le_max ?_ le_rfl
      simp only [Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc ht) left_mem_uIcc right_mem_uIcc
    refine le_trans (le_of_eq ?_) h7
    rw [Real.norm_eq_abs]
    congr 1
    ring
  have h8 : |q.1 - p.1| ≤ ‖q - p‖ := norm_fst_le (q - p)
  have h9 : |f (p.1, q.2) - f p - f₂ p * (q.2 - p.2)| ≤ η / 2 * ‖q - p‖ := by
    refine le_trans (le_of_eq ?_) hq
    simp [mul_comm]
  have h10 : f q - f p - (f₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + f₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      (f q - f (p.1, q.2) - f₁ p * (q.1 - p.1)) + (f (p.1, q.2) - f p - f₂ p * (q.2 - p.2)) := by
    simp
    ring
  rw [h10, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  have h11 := mul_le_mul_of_nonneg_left h8 (half_pos hη).le
  linarith

/-- **The step of the induction**: if the partial derivatives are of class `C^k` on a rectangle, then the function is of class `C^{k+1}`. -/
theorem BoundedSmooth.succ (hab : a < b) (hab' : a' < b') (h₁ : ∀ p ∈ Icc a b ×ˢ Icc a' b', HasDerivWithinAt (fun r => f (r, p.2)) (f₁ p) (Icc a b) p.1)
    (h₂ : ∀ p ∈ Icc a b ×ˢ Icc a' b', HasDerivWithinAt (fun s => f (p.1, s)) (f₂ p) (Icc a' b') p.2) (h0 : ∀ p ∈ Icc a b ×ˢ Icc a' b', ‖f p‖ₑ ≤ u)
    (hf₁ : BoundedSmooth (Icc a b ×ˢ Icc a' b') k f₁ u₁) (hf₂ : BoundedSmooth (Icc a b ×ˢ Icc a' b') k f₂ u₂) :
    BoundedSmooth (Icc a b ×ˢ Icc a' b') (k + 1) f (u + (u₁ + u₂)) :=
  .succ_of_hasFDerivWithinAt (UniqueDiffOn.prod (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hab')) (fun _ hp => hasFDerivWithinAt_of_partial h₁ h₂ hf₁.1.continuousOn hp) h0 hf₁ hf₂

end Rectangle

end Phi44Eps.Proofs.FlowSmooth
