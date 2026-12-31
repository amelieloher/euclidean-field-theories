module

public import SigmaModel.Proofs.Cost.ExteriorTwo.CutoffFamily
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The separated cells and their cutoffs at L4827–L4834, L4860. -/

public section

namespace SigmaModel.CostExteriorTwo

open FormCalc

variable {R N : ℕ} [NeZero R]

/-- Geometry common to the two-label cutoff and the tensor estimate. -/
structure CellPairs (R N u : ℕ) [NeZero R] (Q : Finset (Site R R)) where
  origin : Fin N → Site R R
  pairs : Finset (Fin N × Fin N)
  width_pos : 0 < u
  width_le : u ≤ R
  disjoint : ∀ i j, i ≠ j → Disjoint (square (origin i) u) (square (origin j) u)
  separated : ∀ z ∈ pairs, z.1 < z.2 ∧
    square (origin z.1 - ((u : ZMod R), (u : ZMod R))) (3 * u) ⊆ Q ∧
    square (origin z.2 - ((u : ZMod R), (u : ZMod R))) (3 * u) ⊆ Q ∧
    ∀ x ∈ square (origin z.1) u, ∀ y ∈ square (origin z.2) u, 10 * u ≤ siteMaxDist x y

namespace CellPairs

variable {u : ℕ} {Q : Finset (Site R R)}

@[expose] def E (S : CellPairs R N u Q) (i : Fin N) := square (S.origin i) u

@[expose] def Y (S : CellPairs R N u Q) (i : Fin N) :=
  square (S.origin i - ((u : ZMod R), (u : ZMod R))) (3 * u)

abbrev Pair (S : CellPairs R N u Q) := ↥S.pairs

@[expose] def index (S : CellPairs R N u Q) (z : S.Pair) (j : Fin 2) : Fin N :=
  if j = 0 then z.val.1 else z.val.2

@[expose] def parts (S : CellPairs R N u Q) (z : S.Pair) (j : Fin 2) :=
  S.Y (S.index z j)

@[expose] def region (S : CellPairs R N u Q) (z : S.Pair) :=
  Finset.univ.biUnion (S.parts z)

@[expose] noncomputable def cutoff (S : CellPairs R N u Q) (i : Fin N) (x : Site R R) :=
  cellCutoff u (S.E i) (square_nonempty (S.origin i) S.width_pos) x

@[expose] noncomputable def χ (S : CellPairs R N u Q) (z : S.Pair)
    (l : Fin 2 → Site R R) := pairCutoff S.cutoff z.val l

theorem E_subset_Y (S : CellPairs R N u Q) (i : Fin N) : S.E i ⊆ S.Y i :=
  fun x hx => mem_enlargement _ x x hx (by simp [ScreenChains.maxDist_self])

theorem cutoff_one (S : CellPairs R N u Q) {i : Fin N} {x : Site R R} (hx : x ∈ S.E i) :
    S.cutoff i x = 1 := cellCutoff_one _ _ hx

theorem cutoff_zero (S : CellPairs R N u Q) {i : Fin N} {x : Site R R} (hx : x ∉ S.Y i) :
    S.cutoff i x = 0 := by
  by_contra h
  obtain ⟨y, hy, hxy⟩ := cellCutoff_pos_witness S.width_pos _ _ x h
  exact hx (mem_enlargement _ _ _ hy hxy.le)

theorem parts_separated (S : CellPairs R N u Q) (z : S.Pair) :
    ∀ i j : Fin 2, i ≠ j → ∀ x ∈ S.parts z i, ∀ y ∈ S.parts z j,
      4 * u ≤ siteMaxDist x y := by
  have h := enlargement_separated (S.origin z.val.1) (S.origin z.val.2) S.width_pos
    (S.separated z.val z.property).2.2.2
  intro i j hij x hx y hy
  fin_cases i <;> fin_cases j
  · contradiction
  · exact h x hx y hy
  · rw [ScreenRouting.maxDist_comm]
    exact h y hy x hx
  · contradiction

theorem parts_disjoint (S : CellPairs R N u Q) (z : S.Pair) :
    ∀ i j : Fin 2, i ≠ j → Disjoint (S.parts z i) (S.parts z j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h := S.parts_separated z i j hij x hx x hy
  rw [ScreenChains.maxDist_self] at h
  have := S.width_pos
  omega

theorem parts_no_bond (S : CellPairs R N u Q) (z : S.Pair) :
    ∀ i j : Fin 2, i ≠ j → ∀ x ∈ S.parts z i, ∀ k : Fin 2,
      x + step R R k ∉ S.parts z j := by
  intro i j hij x hx k hy
  have hl := S.parts_separated z i j hij x hx _ hy
  have hr := (ScreenRouting.maxDist_le_dist x (x + step R R k)).trans
    (Bg.PathGeometry.dist_step_le (x, k))
  have := S.width_pos
  omega

theorem region_subset (S : CellPairs R N u Q) (z : S.Pair) : S.region z ⊆ Q := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  fin_cases i
  · exact (S.separated z.val z.property).2.1 hi
  · exact (S.separated z.val z.property).2.2.1 hi

theorem χ_support (S : CellPairs R N u Q) (z : S.Pair) (l : Fin 2 → Site R R) :
    (∃ k, l k ∉ S.region z) → S.χ z l = 0 := by
  rintro ⟨k, hk⟩
  have h₁ : l k ∉ S.Y z.val.1 := fun h =>
    hk (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩)
  have h₂ : l k ∉ S.Y z.val.2 := fun h =>
    hk (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, h⟩)
  fin_cases k
  · change l 0 ∉ S.Y z.val.1 at h₁
    change l 0 ∉ S.Y z.val.2 at h₂
    simp [χ, pairCutoff, S.cutoff_zero h₁, S.cutoff_zero h₂]
  · change l 1 ∉ S.Y z.val.1 at h₁
    change l 1 ∉ S.Y z.val.2 at h₂
    simp [χ, pairCutoff, S.cutoff_zero h₁, S.cutoff_zero h₂]

theorem χ_same_part (S : CellPairs R N u Q) (z : S.Pair) (l : Fin 2 → Site R R)
    (j : Fin 2) (h₀ : l 0 ∈ S.parts z j) (h₁ : l 1 ∈ S.parts z j) : S.χ z l = 0 := by
  fin_cases j
  · have hdis := S.parts_disjoint z 0 1 (by decide)
    have hz₀ : l 0 ∉ S.Y z.val.2 := fun h => Finset.disjoint_left.mp hdis h₀ h
    have hz₁ : l 1 ∉ S.Y z.val.2 := fun h => Finset.disjoint_left.mp hdis h₁ h
    simp [χ, pairCutoff, S.cutoff_zero hz₀, S.cutoff_zero hz₁]
  · have hdis := S.parts_disjoint z 1 0 (by decide)
    have hz₀ : l 0 ∉ S.Y z.val.1 := fun h => Finset.disjoint_left.mp hdis h₀ h
    have hz₁ : l 1 ∉ S.Y z.val.1 := fun h => Finset.disjoint_left.mp hdis h₁ h
    simp [χ, pairCutoff, S.cutoff_zero hz₀, S.cutoff_zero hz₁]

theorem χ_one (S : CellPairs R N u Q) (z : S.Pair) (l : Fin 2 → Site R R)
    (h : (l 0 ∈ S.E z.val.1 ∧ l 1 ∈ S.E z.val.2) ∨
      (l 0 ∈ S.E z.val.2 ∧ l 1 ∈ S.E z.val.1)) : S.χ z l = 1 := by
  have hdis := S.parts_disjoint z 0 1 (by decide)
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · have hz : l 0 ∉ S.Y z.val.2 :=
      fun h => Finset.disjoint_left.mp hdis (S.E_subset_Y _ h₀) h
    simp [χ, pairCutoff, S.cutoff_one h₀, S.cutoff_one h₁, S.cutoff_zero hz]
  · have hz : l 0 ∉ S.Y z.val.1 :=
      fun h => Finset.disjoint_left.mp hdis h (S.E_subset_Y _ h₀)
    simp [χ, pairCutoff, S.cutoff_one h₀, S.cutoff_one h₁, S.cutoff_zero hz]

theorem χ_sq (S : CellPairs R N u Q) (l : Fin 2 → Site R R) :
    ∑ z : S.Pair, S.χ z l ^ 2 ≤ 2500 := by
  classical
  have h := pairCutoff_sum_sq S.cutoff S.pairs 25 (by norm_num)
    (cellCutoff_sum_sq S.width_pos S.width_le S.origin S.disjoint) l
  change ∑ z ∈ S.pairs.attach, pairCutoff S.cutoff z.val l ^ 2 ≤ _
  rw [Finset.sum_attach (f := fun z => pairCutoff S.cutoff z l ^ 2)]
  exact h.trans_eq (by norm_num)

theorem χ_diff (S : CellPairs R N u Q) (x y : Site R R) (hxy : siteDist x y = 1)
    (l : Fin 1 → Site R R) :
    ∑ z : S.Pair, cutoffDiff (S.χ z) x y l ^ 2 ≤ (100 / (u : ℝ)) ^ 2 := by
  classical
  have h := pairCutoff_sum_diff S.cutoff S.pairs 25 (50 / (u : ℝ) ^ 2)
    (by norm_num) (by positivity) (cellCutoff_sum_sq S.width_pos S.width_le S.origin S.disjoint)
    x y l (cellCutoff_sum_diff S.width_pos S.width_le S.origin S.disjoint x y hxy)
  have he : 4 * 25 * (50 / (u : ℝ) ^ 2) ≤ (100 / (u : ℝ)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  change ∑ z ∈ S.pairs.attach, cutoffDiff (pairCutoff S.cutoff z.val) x y l ^ 2 ≤ _
  rw [Finset.sum_attach (f := fun z => cutoffDiff (pairCutoff S.cutoff z) x y l ^ 2)]
  exact h.trans he

end CellPairs

end SigmaModel.CostExteriorTwo
