module

public import SigmaModel.Proofs.Count.Distance.JetNorm

/-! Weighted list norms for CountRawTriangle and CountDistanceLaws
(L6953–L6957, L7062, L7094–L7099). -/

public section

open scoped ENNReal

namespace SigmaModel.CountRemainder

private theorem sup_tsum_le_add {α β : Type*} {f g h : α → β → ℝ≥0∞}
    (hle : ∀ a b, f a b ≤ g a b + h a b) :
    (⨆ a, ∑' b, f a b) ≤ (⨆ a, ∑' b, g a b) + (⨆ a, ∑' b, h a b) := by
  refine iSup_le fun a => (ENNReal.tsum_le_tsum (hle a)).trans ?_
  rw [ENNReal.tsum_add]
  exact add_le_add (le_iSup (fun a => ∑' b, g a b) a) (le_iSup (fun a => ∑' b, h a b) a)

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The weighted smooth-list norm is subadditive on smooth lists. -/
theorem smoothNorm_add_le {𝕜 : Type} [RCLike 𝕜] {T : Periods G} {r M : ℕ}
    {u p : ℝ} {F H : TermFamily 𝕜 n G}
    (hF : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F o P E (rotateSpins A z q)) 0)
    (hH : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => H o P E (rotateSpins A z q)) 0) :
    smoothNorm T r M u p (F + H) ≤ smoothNorm T r M u p F + smoothNorm T r M u p H := by
  unfold smoothNorm
  apply sup_tsum_le_add
  intro o k
  simp only [Pi.add_apply, ← mul_add]
  exact mul_le_mul' le_rfl (jet_add_le (hF o k.1 k.2) (hH o k.1 k.2))

/-- The cover norm is subadditive for arbitrary signed lists. -/
theorem coverNorm_add_le (T : Periods G) (M : ℕ) (p : ℝ) (K J : WeightFamily ℂ n G) :
    coverNorm T M p (K + J) ≤ coverNorm T M p K + coverNorm T M p J := by
  classical
  unfold coverNorm
  apply sup_tsum_le_add
  intro x k
  split_ifs with hx
  · rw [← mul_add]
    apply mul_le_mul' le_rfl
    apply iSup_le
    intro q
    change ‖K k.1 k.2 q + J k.1 k.2 q‖ₑ ≤ _
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup (fun q => ‖K k.1 k.2 q‖ₑ) q) (le_iSup (fun q => ‖J k.1 k.2 q‖ₑ) q))
  · simp

/-- Negation preserves the smooth norm. -/
theorem smoothNorm_neg {𝕜 : Type} [RCLike 𝕜] (T : Periods G) (r M : ℕ)
    (u p : ℝ) (F : TermFamily 𝕜 n G) :
    smoothNorm T r M u p (-F) = smoothNorm T r M u p F := by
  simp only [smoothNorm, Pi.neg_apply, jet_neg]

/-- Negation preserves the cover norm. -/
theorem coverNorm_neg (T : Periods G) (M : ℕ) (p : ℝ) (K : WeightFamily ℂ n G) :
    coverNorm T M p (-K) = coverNorm T M p K := by
  simp only [coverNorm, Pi.neg_apply, enorm_neg]

/-- The smooth norm increases with the load exponent. -/
theorem smoothNorm_mono_exponent {𝕜 : Type} [RCLike 𝕜] (T : Periods G) (r M : ℕ)
    (u : ℝ) {p p' : ℝ} (hp : p ≤ p') (F : TermFamily 𝕜 n G) :
    smoothNorm T r M u p F ≤ smoothNorm T r M u p' F := by
  unfold smoothNorm
  refine iSup_mono fun o => ENNReal.tsum_le_tsum fun k => mul_le_mul' ?_ le_rfl
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))

/-- The cover norm increases with the load exponent. -/
theorem coverNorm_mono_exponent (T : Periods G) (M : ℕ) {p p' : ℝ}
    (hp : p ≤ p') (K : WeightFamily ℂ n G) :
    coverNorm T M p K ≤ coverNorm T M p' K := by
  classical
  unfold coverNorm
  refine iSup_mono fun x => ENNReal.tsum_le_tsum fun k => ?_
  split_ifs
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))) le_rfl
  · rfl

/-- Smooth differences satisfy the sum bound. -/
theorem smoothNorm_sub_le {𝕜 : Type} [RCLike 𝕜] {T : Periods G} {r M : ℕ}
    {u p : ℝ} {F H : TermFamily 𝕜 n G}
    (hF : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F o P E (rotateSpins A z q)) 0)
    (hH : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => H o P E (rotateSpins A z q)) 0) :
    smoothNorm T r M u p (F - H) ≤ smoothNorm T r M u p F + smoothNorm T r M u p H := by
  rw [sub_eq_add_neg, ← smoothNorm_neg T r M u p H]
  exact smoothNorm_add_le hF (fun o P E q hq m A => (hH o P E q hq m A).neg)

/-- Cover differences satisfy the sum bound. -/
theorem coverNorm_sub_le (T : Periods G) (M : ℕ) (p : ℝ) (K J : WeightFamily ℂ n G) :
    coverNorm T M p (K - J) ≤ coverNorm T M p K + coverNorm T M p J := by
  rw [sub_eq_add_neg, ← coverNorm_neg T M p J]
  exact coverNorm_add_le T M p K (-J)

end SigmaModel.CountRemainder
