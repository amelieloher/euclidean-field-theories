module

public import SigmaModel.Statements.Moves.Count
public import SigmaModel.Proofs.Moves.Count.LocalEnergy
public import SigmaModel.Proofs.Moves.Count.Packing

/-! CompactSmallPeriodCount, P2:L1249–1253.

Successive drops give pairwise separated fields. At each fixed period compactness
bounds their number, and a finite maximum makes the bound uniform in the period.
-/

public section

namespace SigmaModel

open Compact

namespace MoveCount

private theorem drop_gap {h : ℕ} (f : Fin (h + 1) → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hstep : ∀ i : Fin h, f i.succ - f i.castSucc ≤ -c₀) :
    ∀ i j, i ≠ j → c₀ ≤ |f j - f i| := by
  have hanti : Antitone (fun i : Fin (h + 1) => f i + c₀ * (i.val : ℝ)) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hi := hstep i
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith
  have hgap (i j : Fin (h + 1)) (hij : i < j) : c₀ ≤ f i - f j := by
    have ha := hanti hij.le
    have hval : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    nlinarith [mul_le_mul_of_nonneg_left hval hc₀.le]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · linarith [hgap i j hlt, neg_le_abs (f j - f i)]
  · exact (hgap j i hlt).trans (le_abs_self _)

private theorem bounded_count_at_period (n R : ℕ) [NeZero R] {C c c₀ τ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hc₀ : 0 < c₀) (hτ : 0 < τ) (ht : τ < 1) :
    ∃ N : ℕ, ∀ G : Config (Site R R) n → ℝ, IsRegularEnergy τ C c G →
      ∀ (h : ℕ) (q : Fin (h + 1) → Config (Site R R) n),
        (∀ i, q i ∈ chart (τ / 8)) →
        (∀ i : Fin h, G (q i.succ) - G (q i.castSucc) ≤ -c₀) → h ≤ N := by
  let K : ℝ := 2 * Fintype.card (Site R R) * C + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := min (τ / 8) (c₀ / K)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hc₀ hK)
  obtain ⟨N, hpack⟩ := finite_separated_card_bound
    (isCompact_univ.totallyBounded : TotallyBounded (Set.univ : Set (Config (Site R R) n))) hδ
  refine ⟨N, ?_⟩
  intro G hG h q hchart hstep
  have hsep (i j : Fin (h + 1)) (hne : i ≠ j) : δ ≤ dist (q i) (q j) := by
    by_contra! hclose
    have hnear : dist (q j) (q i) < τ / 8 := by
      rw [dist_comm]
      exact hclose.trans_le (min_le_left _ _)
    have henergy := regular_energy_close hG hC hc hτ ht (hchart i) hnear
    have hgap := drop_gap (G ∘ q) hc₀ hstep i j hne
    have hsmall : K * dist (q i) (q j) < c₀ := by
      have hs := hclose.trans_le (min_le_right (τ / 8) (c₀ / K))
      have := (lt_div_iff₀ hK).mp hs
      linarith
    rw [dist_comm (q j) (q i)] at henergy
    have hk : 2 * Fintype.card (Site R R) * C ≤ K := by dsimp [K]; linarith
    have hbound := henergy.trans (mul_le_mul_of_nonneg_right hk dist_nonneg)
    exact (not_lt_of_ge (hgap.trans hbound)) hsmall
  exact Nat.le_of_succ_le (hpack (h + 1) q (fun _ => Set.mem_univ _) hsep)

end MoveCount
theorem CompactSmallPeriodCount.proof : CompactSmallPeriodCount.Stmt := by
  classical
  intro n _ Rmax C c c₀ τ hC hc hc₀ hτ ht
  have hex (R : ℕ) : ∃ N : ℕ, ∀ [NeZero R], 3 ≤ R →
      ∀ G : Config (Site R R) n → ℝ, IsRegularEnergy τ C c G →
        ∀ (h : ℕ) (q : Fin (h + 1) → Config (Site R R) n),
          (∀ i, q i ∈ chart (τ / 8)) →
          (∀ i : Fin h, G (q i.succ) - G (q i.castSucc) ≤ -c₀) → h ≤ N := by
    by_cases hR : 3 ≤ R
    · let : NeZero R := ⟨by omega⟩
      obtain ⟨N, hN⟩ := MoveCount.bounded_count_at_period n R hC hc hc₀ hτ ht
      refine ⟨N, ?_⟩
      intro _ _
      exact hN
    · refine ⟨0, ?_⟩
      intro _ hr
      exact (hR hr).elim
  choose N hN using hex
  refine ⟨(Finset.range (Rmax + 1)).sup N, ?_⟩
  intro R _ hR hRmax G hG h q hchart hstep
  exact (hN R hR G hG h q hchart hstep).trans
    (Finset.le_sup (Finset.mem_range.mpr (by omega)))

end SigmaModel
