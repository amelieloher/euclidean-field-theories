module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Geometry
public import SigmaModel.Proofs.Prob.Graph.Color
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Colouring the windows of `CalEntropyForward`, P2:L4754

Windows of bounded diameter and multiplicity at the last level are split into boundedly many
classes, such that the enlargements of two windows of one class are disjoint. The number of
classes depends on the diameter, the multiplicity, the depth and the radius.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.CalEntropyForward

/-- The number of other windows which an enlargement can meet. -/
@[expose] def degreeBound (L diam mult k radius : ℕ) : ℕ :=
  (2 * diam + 1) ^ 2 * (L ^ k) ^ 2 * (2 * (2 * radius) + 1) ^ 2 * mult

/-- Greedy colouring of the windows of one level. -/
theorem exists_colouring (s : Schedule) (hL : 0 < s.L) (i : Fin (s.J + 1))
    [NeZero (s.sideAt true i)] [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J + 1)))]
    {diam mult k radius m : ℕ} (hk : s.J - i.val ≤ k)
    (A : Fin m → Finset (s.LevelSite true i))
    (hdiam : ∀ a, setDiameter ((A a).image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam)
    (hmult : ∀ y : s.LevelSite true (Fin.last s.J),
      (Finset.univ.filter fun a =>
        y ∈ (A a).image (Cal.ancestor s true i (Fin.last s.J))).card ≤ mult) :
    ∃ colour : Fin m → Fin (degreeBound s.L diam mult k radius + 1),
      ∀ a b, a ≠ b → colour a = colour b →
        Disjoint (neighbourhood (A a) radius) (neighbourhood (A b) radius) := by
  classical
  set G : SimpleGraph (Fin m) := SimpleGraph.fromRel fun a b =>
    ¬Disjoint (neighbourhood (A a) radius) (neighbourhood (A b) radius) with hG
  have hdeg (a : Fin m) : G.degree a ≤ degreeBound s.L diam mult k radius := by
    set N := neighbourhood (A a) (2 * radius) with hN
    have hsub : G.neighborFinset a ⊆
        (N.image (Cal.ancestor s true i (Fin.last s.J))).biUnion fun y =>
          Finset.univ.filter fun b => y ∈ (A b).image (Cal.ancestor s true i (Fin.last s.J)) := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset, hG, SimpleGraph.fromRel_adj] at hb
      have hmeet : ¬Disjoint (neighbourhood (A a) radius) (neighbourhood (A b) radius) :=
        hb.2.elim id fun h => fun hd => h hd.symm
      obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp hmeet
      obtain ⟨y, hy, hxy⟩ := mem_nbhd.mp hxa
      obtain ⟨z, hz, hxz⟩ := mem_nbhd.mp hxb
      have hzN : z ∈ N := by
        refine mem_nbhd.mpr ⟨y, hy, ?_⟩
        have h := Bg.PathGeometry.dist_triangle z x y
        rw [Bg.PathGeometry.dist_comm z x] at h
        omega
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hzN,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩⟩
    have hA : (A a).card ≤ (2 * diam + 1) ^ 2 * (s.L ^ k) ^ 2 :=
      (CalRestrictedLipschitz.card_le_image_ancestor s hL i (A a)).trans
        (Nat.mul_le_mul (CalRestrictedLipschitz.card_le_of_diameter _ (hdiam a))
          (Nat.pow_le_pow_left (Nat.pow_le_pow_right hL hk) 2))
    have hNc : N.card ≤ (2 * diam + 1) ^ 2 * (s.L ^ k) ^ 2 * (2 * (2 * radius) + 1) ^ 2 :=
      (CalRestrictedLipschitz.card_neighbourhood_le _ _).trans (Nat.mul_le_mul_right _ hA)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ mult fun y _ => hmult y).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans hNc)
  obtain ⟨col⟩ := ProbGraphColor.proof (Fin m) G _ hdeg
  refine ⟨col, fun a b hab hcol => ?_⟩
  by_contra h
  exact col.valid (show G.Adj a b by
    rw [hG, SimpleGraph.fromRel_adj]
    exact ⟨hab, Or.inl h⟩) hcol

end SigmaModel.CalEntropyForward
