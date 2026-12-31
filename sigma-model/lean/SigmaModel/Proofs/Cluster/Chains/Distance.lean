module

public import SigmaModel.Statements.Cluster.Chains

/-!
# Periodic maximum distance for screening chains

Distance and ball bounds for `ScreenSparseCentres`, `ScreenChainCount`,
`ScreenChainReach` and `ScreenChainGeometry` (L6159–L6162 and L6179–L6188).


-/

public section

namespace SigmaModel.ScreenChains

variable {a b : ℕ}

theorem natAbs_le_of_cast {n : ℕ} [NeZero n] (x : ZMod n) (z : ℤ)
    (h : (z : ZMod n) = x) : x.valMinAbs.natAbs ≤ z.natAbs := by
  rw [← h]
  rcases le_or_gt (2 * z.natAbs) n with h1 | h1
  · by_cases h2 : z * 2 = -n
    · have := ZMod.natAbs_valMinAbs_le (z : ZMod n); omega
    · rw [(ZMod.valMinAbs_spec (z : ZMod n) z).mpr ⟨rfl, by constructor <;> omega⟩]
  · have := ZMod.natAbs_valMinAbs_le (z : ZMod n); omega

theorem maxDist_triangle [NeZero a] [NeZero b] (x y z : Site a b) :
    siteMaxDist x z ≤ siteMaxDist x y + siteMaxDist y z := by
  have h1 : (x.1 - z.1).valMinAbs.natAbs ≤
      (x.1 - y.1).valMinAbs.natAbs + (y.1 - z.1).valMinAbs.natAbs := by
    refine (natAbs_le_of_cast _ _ ?_).trans
      (Int.natAbs_add_le (x.1 - y.1).valMinAbs (y.1 - z.1).valMinAbs)
    push_cast; simp
  have h2 : (x.2 - z.2).valMinAbs.natAbs ≤
      (x.2 - y.2).valMinAbs.natAbs + (y.2 - z.2).valMinAbs.natAbs := by
    refine (natAbs_le_of_cast _ _ ?_).trans
      (Int.natAbs_add_le (x.2 - y.2).valMinAbs (y.2 - z.2).valMinAbs)
    push_cast; simp
  unfold siteMaxDist; omega

theorem maxDist_comm (x y : Site a b) : siteMaxDist x y = siteMaxDist y x := by
  unfold siteMaxDist
  rw [← ZMod.natAbs_valMinAbs_neg (x.1 - y.1), ← ZMod.natAbs_valMinAbs_neg (x.2 - y.2)]
  simp

theorem maxDist_self (x : Site a b) : siteMaxDist x x = 0 := by simp [siteMaxDist]

theorem mem_unitBall_iff [NeZero a] [NeZero b] (v z : Site a b) :
    z ∈ screenUnitBall v ↔ siteMaxDist v z ≤ 1 := by
  simp [screenUnitBall]

theorem unitBall_overlap_dist [NeZero a] [NeZero b] {v w z : Site a b}
    (hv : z ∈ screenUnitBall v) (hw : z ∈ screenUnitBall w) : siteMaxDist v w ≤ 2 := by
  have hv' := (mem_unitBall_iff _ _).mp hv
  have hw' := (mem_unitBall_iff _ _).mp hw
  have h := maxDist_triangle v z w
  rw [maxDist_comm z w] at h
  omega

theorem ball_card [NeZero a] [NeZero b] (v : Site a b) (r : ℕ) :
    (Finset.univ.filter fun z => siteMaxDist v z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun z => siteMaxDist v z ≤ r) ⊆
      ((Finset.Icc (-r : ℤ) r) ×ˢ (Finset.Icc (-r : ℤ) r)).image
        fun p => v - ((p.1 : ZMod a), (p.2 : ZMod b)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, siteMaxDist, max_le_iff] at hz
    refine Finset.mem_image.mpr ⟨((v.1 - z.1).valMinAbs, (v.2 - z.2).valMinAbs), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]; omega
    · ext <;> simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 := by omega
  rw [this]

end SigmaModel.ScreenChains
