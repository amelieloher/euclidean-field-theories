module

public import SigmaModel.Proofs.Moves.Count.SmallPeriod

/-! CompactEnergyMoveCount, P2:L1175, L1241–1253.

Assembly adapted from the author's checked compactEnergyCountAssembly in
an earlier version of this repository.
The reflected potential charges each move at the designated centre, and
bounded periods use the finite packing estimate.
-/

public section

open SigmaModel.Compact
namespace SigmaModel

theorem CompactEnergyMoveCount.proof_of
    (potential : CompactReflectionPotential.Stmt) : CompactEnergyMoveCount.Stmt := by
  classical
  intro n hn C c agr τ hC hc ha ht ht1 s₀ k c₀ hdrop
  obtain ⟨m, v, D, hm, hv, hD, hp⟩ := potential n hn C c agr hC hc ha k s₀ c₀ hdrop
  obtain ⟨N₀, hs⟩ := CompactSmallPeriodCount.proof n hn
    (100 * m) C c c₀ τ hC hc hdrop ht ht1
  refine ⟨max N₀ ⌈8 * D / c₀⌉₊, ?_⟩
  intro R hR hR3 G hG hmatch h q y hchart hstep x
  by_cases hlarge : 100 * m ≤ R
  · let H := fun q : Config (Site R R) n => ((m : ℝ)^2)⁻¹ *
        ∑ z : Site R R, Real.exp (-v * siteDist z x) * centeredReflection G q z m
    have hpot := hp R hlarge τ ht ht1 G hG hmatch x
    have hbound : ∀ i, |H (q i)| ≤ D := fun i => hpot.1 _ (hchart i)
    have hdecr : ∀ i : Fin h, H (q i.castSucc) - H (q i.succ) ≥
        if y i = x then c₀ / 4 else 0 := by
      intro i
      have hi := hpot.2 (y i) _ _ (hchart i.castSucc) (hchart i.succ)
        (fun z hz => ((hstep i).2 z hz).symm) (hstep i).1
      change H (q i.succ) - H (q i.castSucc) ≤
        -(c₀ / 4) * Real.exp (-v * siteDist (y i) x) at hi
      by_cases he : y i = x
      · simp only [he, ite_true]
        rw [he] at hi
        have hd : siteDist x x = 0 := by simp [siteDist]
        rw [hd] at hi
        simp at hi
        linarith
      · simp only [he, ite_false]
        have hpos : 0 ≤ (c₀ / 4) * Real.exp (-v * siteDist (y i) x) := by positivity
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin h))) =>
      hdecr i
    have htel : (∑ i : Fin h, (H (q i.castSucc) - H (q i.succ))) =
        H (q 0) - H (q (Fin.last h)) := by
      rw [Finset.sum_sub_distrib]
      have h₁ := Fin.sum_univ_succ (H ∘ q)
      have h₂ := Fin.sum_univ_castSucc (H ∘ q)
      simp only [Function.comp_apply] at h₁ h₂
      linarith
    rw [htel] at hsum
    have hcount : (∑ i : Fin h, if y i = x then c₀ / 4 else 0) =
        ((Finset.univ.filter fun i => y i = x).card : ℝ) * (c₀ / 4) := by
      simp [Finset.sum_ite]
    rw [hcount] at hsum
    have hu := (abs_le.mp (hbound 0)).2
    have hl := (abs_le.mp (hbound (Fin.last h))).1
    have hb : ((Finset.univ.filter fun i => y i = x).card : ℝ) ≤ 8 * D / c₀ := by
      apply (le_div_iff₀ hdrop).2
      linarith
    have hceil : (Finset.univ.filter fun i => y i = x).card ≤ ⌈8 * D / c₀⌉₊ := by
      exact_mod_cast hb.trans (Nat.le_ceil (8 * D / c₀))
    exact hceil.trans (le_max_right _ _)
  · have hh := hs R hR3 (by omega) G hG h q hchart fun i => (hstep i).1
    exact (Finset.card_filter_le _ _).trans (by simpa using hh.trans (le_max_left _ _))

end SigmaModel
