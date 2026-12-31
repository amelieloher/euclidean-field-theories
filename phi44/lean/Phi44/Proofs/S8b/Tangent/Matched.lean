module

public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8b.TunedMass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two stops with a common schedule in paper line 2385. -/

namespace Phi44.Proofs

open Set
open scoped Topology

private theorem tangent_matched_schedule {b : ℕ} [NeZero b] (n : ℕ) (θ : ℝ) :
    schedAt b n (θ / (b : ℝ) ^ 2) = schedAt b (n + 1) θ := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  funext m
  unfold schedAt
  rw [show 2 * ((m : ℤ) - ((n + 1 : ℕ) : ℤ)) = 2 * ((m : ℤ) - n) - 2 by
    push_cast; ring, zpow_sub₀ hb, zpow_ofNat]
  ring

private theorem tangent_mono_distance {f : ℝ → ℝ} {a d p q lower : ℝ}
    (hp : p ∈ Icc a d) (hq : q ∈ Icc a d)
    (hc : ContinuousOn f (Icc a d)) (hd : DifferentiableOn ℝ f (Ioo a d))
    (hlower : ∀ x ∈ Icc a d, lower ≤ deriv f x) :
    lower * |p - q| ≤ |f p - f q| := by
  have step {x y : ℝ} (hx : x ∈ Icc a d) (hy : y ∈ Icc a d) (hxy : x < y) :
      lower * (y - x) ≤ |f y - f x| := by
    have hsub : Icc x y ⊆ Icc a d := Icc_subset_Icc hx.1 hy.2
    have hs : Ioo x y ⊆ Ioo a d := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hxy (hc.mono hsub) (hd.mono hs)
    have h := mul_le_mul_of_nonneg_right (hlower z (hsub (Ioo_subset_Icc_self hz)))
      (sub_nonneg.mpr hxy.le)
    rw [he, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')] at h
    exact h.trans (le_abs_self _)
  rcases lt_trichotomy p q with h | rfl | h
  · rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr h.le), abs_sub_comm (f p) (f q)]
    exact step hp hq h
  · simp
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact step hq hp h

/-- With the same schedule, the earlier tuned mass is a zero of the
shooting coordinate, and the later mass is within its tuned margin. -/
public theorem tangent_matched_stop {b Q M n : ℕ} [NeZero b] [NeZero Q]
    {θ g Cbar K' p q lower E : ℝ}
    (hp : IsStopMass b Q M θ g n (θ / (b : ℝ) ^ 2) Cbar K' p)
    (hq : IsStopMass b Q M θ g (n + 1) θ Cbar K' q)
    {α β α' β' : ℝ} (ha : α' < α) (hb : β < β')
    (hwall : WallSet b Q M θ g (n + 1) θ n 0 Cbar K' n = Icc α β)
    (hu : UniqueFlowCoords b Q M θ g (schedAt b (n + 1) θ) n (Ioo α' β'))
    {ν r gm : ℕ → ℝ → ℝ}
    (hco : IsFlowCoords b Q M θ g (schedAt b (n + 1) θ) n (Ioo α' β') ν r gm)
    (hc : ContDiffOn ℝ 1 (r n) (Ioo α' β'))
    (hlower : ∀ x ∈ Icc α β, lower ≤ deriv (r n) x)
    (herr : |r n q| ≤ E) :
    lower * |p - q| ≤ E := by
  have hsch := tangent_matched_schedule (b := b) n θ
  have hp' : p ∈ Icc α β := by
    rw [← hwall]
    obtain ⟨hband, hw⟩ := hp.1
    refine ⟨?_, ?_⟩
    · simpa only [← hsch] using hband
    · intro m hm
      obtain ⟨v, e, G, hcoord, hlo, hhi⟩ := hw m hm
      refine ⟨v, e, G, ?_, ?_, hhi⟩
      · simpa only [← hsch] using hcoord
      · simpa only [zero_mul, neg_zero] using hlo
  have hq' : q ∈ Icc α β := by
    rw [← hwall]
    obtain ⟨hband, hw⟩ := hq.1
    refine ⟨hband, fun m hm => ?_⟩
    obtain ⟨v, e, G, hcoord, hlo, hhi⟩ := hw m (hm.trans (Nat.le_succ n))
    exact ⟨v, e, G, hcoord, by simpa only [zero_mul, neg_zero] using hlo, hhi⟩
  have hsub : Icc α β ⊆ Ioo α' β' := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  obtain ⟨v, G, hv⟩ := hp.2
  have ht : schedAt b (n + 1) θ n = θ / (b : ℝ) ^ 2 := by rw [← hsch]; simp [schedAt]
  rw [← ht] at hv
  obtain ⟨x, _, hx⟩ := hu n le_rfl p (hsub hp')
  have he := (hx (ν n p, r n p, gm n p) (hco n le_rfl p (hsub hp'))).trans (hx (v, 0, G) hv).symm
  have hr : r n p = 0 := congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) he
  have hd := tangent_mono_distance hp' hq' (hc.continuousOn.mono hsub)
    ((hc.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub)) hlower
  exact (by simpa only [hr, zero_sub, abs_neg] using hd : lower * |p - q| ≤ |r n q|).trans herr

end Phi44.Proofs
