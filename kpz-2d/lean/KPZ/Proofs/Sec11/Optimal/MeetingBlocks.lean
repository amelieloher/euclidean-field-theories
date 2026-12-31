module

public import KPZ.Proofs.Sec11.Optimal.MeetingPartition
import Mathlib.Tactic.Linarith

/-! # The block partitions on either side of the meeting interval -/

namespace KPZ.MeetingPartition

public section

/-- The nonpositive-time boundary at the `n`th scale after the meeting interval. -/
@[expose] noncomputable def rightCut (n : ℕ) : ℝ := -(8 : ℝ) ^ (-(n : ℤ))

theorem rightCut_lt_succ (n : ℕ) : rightCut n < rightCut (n + 1) := by
  unfold rightCut
  push_cast
  exact neg_lt_neg (zpow_lt_zpow_right₀ (by norm_num) (by omega))

variable {p : ∀ a b : ℝ, a < b → ℝ → Prop} {U R : ℝ}

private theorem leftMass {n : ℕ} (hU : 0 ≤ U) (hR : 1 < R)
    (first : ∀ s (hs : s < -2), -8 ≤ s → p s (-2) hs U)
    (block : ∀ (n : ℕ), 0 < n → ∀ s (hs : s < -(8 : ℝ) ^ n), -(8 : ℝ) ^ (n + 1) ≤ s →
      p s (-(8 : ℝ) ^ n) hs (U * R ^ n)) :
    ∃ P : MeetingPartition (-(8 : ℝ) ^ (n + 1)) (-2), P.AllEdges p ∧
      P.mass ≤ U * R ^ (n + 1) / (R - 1) := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hd : 0 < R - 1 := sub_pos.mpr hR
  induction n with
  | zero =>
    have hb : -(8 : ℝ) ^ (0 + 1 : ℕ) < -2 := by norm_num
    refine ⟨.edge hb U hU, first _ hb (by norm_num), ?_⟩
    change U ≤ _
    apply (le_div_iff₀ hd).mpr
    rw [pow_one]
    nlinarith only [hU]
  | succ n ih =>
    obtain ⟨P, hp, hm⟩ := ih
    have hb : -(8 : ℝ) ^ (n + 1 + 1) < -(8 : ℝ) ^ (n + 1) := by
      rw [pow_succ (8 : ℝ) (n + 1)]
      linarith only [pow_pos (show (0 : ℝ) < 8 by norm_num) (n + 1)]
    have hW : 0 ≤ U * R ^ (n + 1) := by positivity
    refine ⟨(edge hb (U * R ^ (n + 1)) hW).join P,
      ⟨block (n + 1) (Nat.succ_pos n) _ hb le_rfl, hp⟩, ?_⟩
    change U * R ^ (n + 1) + P.mass ≤ _
    calc
      _ ≤ U * R ^ (n + 1) + U * R ^ (n + 1) / (R - 1) := add_le_add le_rfl hm
      _ = _ := by rw [pow_succ R (n + 1)]; field_simp [hd.ne']; ring

theorem leftPartition (hU : 0 ≤ U) (hR : 1 < R)
    (first : ∀ s (hs : s < -2), -8 ≤ s → p s (-2) hs U)
    (block : ∀ (n : ℕ), 0 < n → ∀ s (hs : s < -(8 : ℝ) ^ n), -(8 : ℝ) ^ (n + 1) ≤ s →
      p s (-(8 : ℝ) ^ n) hs (U * R ^ n))
    {n : ℕ} (hn : 0 < n) {S : ℝ} (hsmall : (8 : ℝ) ^ n < S) (hbig : S ≤ (8 : ℝ) ^ (n + 1)) :
    ∃ P : MeetingPartition (-S) (-2), P.AllEdges p ∧
      P.mass ≤ (U * R / (R - 1)) * R ^ n ∧ P.HasNode (-(8 : ℝ) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨P, hp, hm⟩ := leftMass (n := m) hU hR first block
  have hR₀ : 0 < R := by linarith only [hR]
  have hW : 0 ≤ U * R ^ (m + 1) := by positivity
  have hb : -S < -(8 : ℝ) ^ (m + 1) := neg_lt_neg hsmall
  refine ⟨(edge hb (U * R ^ (m + 1)) hW).join P, ⟨block _ hn _ hb (neg_le_neg hbig), hp⟩,
    ?_, Or.inr P.first⟩
  change U * R ^ (m + 1) + P.mass ≤ _
  calc
    _ ≤ U * R ^ (m + 1) + U * R ^ (m + 1) / (R - 1) := add_le_add le_rfl hm
    _ = _ := by field_simp [ne_of_gt (sub_pos.mpr hR)]; ring

theorem rightPartition (hU : 0 ≤ U) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) {k₀ : ℕ}
    (block : ∀ n < k₀, ∀ t (ht : rightCut n < t), t ≤ rightCut (n + 1) →
      p (rightCut n) t ht (U * r ^ (n + 1)))
    (final : ∀ t (ht : rightCut k₀ < t), t ≤ 0 → p (rightCut k₀) t ht (U * r ^ (k₀ + 1)))
    {t : ℝ} (ht₀ : t ≤ 0) {n : ℕ} (hn : n ≤ k₀) (ht : rightCut n < t) :
    ∃ P : MeetingPartition (rightCut n) t, P.AllEdges p ∧
      P.mass ≤ U * r ^ (n + 1) / (1 - r) := by
  have hd : 0 < 1 - r := sub_pos.mpr hr₁
  induction m : k₀ - n generalizing n with
  | zero =>
    have he : n = k₀ := by omega
    subst n
    have hw : 0 ≤ U * r ^ (k₀ + 1) := by positivity
    refine ⟨.edge ht _ hw, final t ht ht₀, ?_⟩
    change U * r ^ (k₀ + 1) ≤ _
    exact (le_div_iff₀ hd).mpr (by nlinarith only [mul_nonneg hw hr])
  | succ m ih =>
    have hw : 0 ≤ U * r ^ (n + 1) := by positivity
    have hnk : n < k₀ := by omega
    by_cases hcut : t ≤ rightCut (n + 1)
    · refine ⟨.edge ht _ hw, block n hnk t ht hcut, ?_⟩
      change U * r ^ (n + 1) ≤ _
      exact (le_div_iff₀ hd).mpr (by nlinarith only [mul_nonneg hw hr])
    · obtain ⟨P, hp, hm⟩ := ih (n := n + 1) (by omega) (lt_of_not_ge hcut) (by omega)
      have hb := rightCut_lt_succ n
      refine ⟨(edge hb _ hw).join P, ⟨block n hnk _ hb le_rfl, hp⟩, ?_⟩
      change U * r ^ (n + 1) + P.mass ≤ _
      calc
        _ ≤ U * r ^ (n + 1) + U * r ^ (n + 1 + 1) / (1 - r) := add_le_add le_rfl hm
        _ = _ := by rw [pow_succ r (n + 1)]; field_simp [hd.ne']; ring

end

end KPZ.MeetingPartition
