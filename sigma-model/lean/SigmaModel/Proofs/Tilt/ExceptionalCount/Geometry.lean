module

public import SigmaModel.Defs.Tilt.Replay
import SigmaModel.Proofs.Hist.WordCount.Lattice
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! # Patch geometry for `TiltExceptionalCount` (P2:L5695–5704) -/

public section

namespace SigmaModel.TiltExceptionalCount

open Compact Hist Tilt
open HistoryWordCount (card_siteDist_le exists_walk siteDist_le_of_mem_ball)

noncomputable section

variable {g : Grid} [LinearOrder g.TestLabel] {n P : ℕ} {C c₀ cPath : ℝ}
  {d : StepData g.X g.Y g.Y g.TestLabel n}

abbrev patchRadius (C : ℝ) (P : ℕ) (b : ℝ) : ℕ := ⌈logarithmic C P b⌉₊

abbrev labelBound (C : ℝ) (P : ℕ) (b : ℝ) : ℕ :=
  ⌊C⌋₊ * (16 * patchRadius C P b + 1) ^ 2

def labelsNear (d : StepData g.X g.Y g.Y g.TestLabel n)
    (C : ℝ) (P : ℕ) (x : g.Y) : Finset g.TestLabel :=
  Finset.univ.filter fun j => siteDist x (d.rules j).centre ≤ 8 * patchRadius C P d.b

private theorem patch_dist (hp : RuleProperties d C P c₀ cPath)
    {j : g.TestLabel} {x : g.Y} (hx : x ∈ (d.rules j).patch) :
    siteDist (d.rules j).centre x ≤ 2 * patchRadius C P d.b :=
  siteDist_le_of_mem_ball (hp.patch j hx)

private theorem neighbour_dist (hp : RuleProperties d C P c₀ cPath) {j k : g.TestLabel}
    (hk : k ∈ neighbours d.rules j) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 4 * patchRadius C P d.b := by
  classical
  let : DecidableEq g.TestLabel := LinearOrder.toDecidableEq
  unfold neighbours at hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · simp [siteDist]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hk).2
  obtain ⟨hxj, hxk⟩ := Finset.mem_inter.mp hx
  have hj := patch_dist hp hxj
  have hk := patch_dist hp hxk
  rw [Bg.PathGeometry.dist_comm] at hk
  have ht := Bg.PathGeometry.dist_triangle (d.rules j).centre x (d.rules k).centre
  omega

private theorem square_dist (hp : RuleProperties d C P c₀ cPath) {j k : g.TestLabel}
    (h : squareAdjacent d.rules j k) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 8 * patchRadius C P d.b := by
  let : DecidableEq g.TestLabel := LinearOrder.toDecidableEq
  obtain ⟨a, ha⟩ := h
  obtain ⟨hj, hk⟩ := Finset.mem_inter.mp ha
  have hj := neighbour_dist hp hj
  have hk := neighbour_dist hp hk
  rw [Bg.PathGeometry.dist_comm] at hk
  have ht := Bg.PathGeometry.dist_triangle (d.rules j).centre (d.rules a).centre (d.rules k).centre
  omega

omit [LinearOrder g.TestLabel] in
theorem mem_labelsNear_of_dist {j : g.TestLabel} {y : g.Y}
    (hy : siteDist y (d.rules j).centre ≤ 8 * patchRadius C P d.b) :
    j ∈ labelsNear d C P y :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩

theorem mem_labelsNear_of_touch (hp : RuleProperties d C P c₀ cPath)
    {j : g.TestLabel} {y : g.Y} (hy : y ∈ (d.rules j).patch) :
    j ∈ labelsNear d C P y := by
  have hd := patch_dist hp hy
  rw [Bg.PathGeometry.dist_comm] at hd
  exact mem_labelsNear_of_dist (by omega)

theorem card_labelsNear (hp : RuleProperties d C P c₀ cPath) (y : g.Y) :
    (labelsNear d C P y).card ≤ labelBound C P d.b := by
  classical
  let B := Finset.univ.filter fun x => siteDist y x ≤ 8 * patchRadius C P d.b
  have hsub : labelsNear d C P y ⊆
      B.biUnion (fun x => Finset.univ.filter fun j => (d.rules j).centre = x) := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨(d.rules j).centre, by simpa [B, labelsNear] using hj,
      by simp⟩
  refine (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul _ _ ⌊C⌋₊ fun x _ => Nat.le_floor (hp.labelsAt x)).trans ?_)
  have hb := card_siteDist_le y (8 * patchRadius C P d.b)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by simpa only [B, ← Nat.mul_assoc] using hb)

omit [LinearOrder g.TestLabel] in
theorem one_le_labelBound (hC : 1 ≤ C) (P : ℕ) (b : ℝ) : 1 ≤ labelBound C P b := by
  have hf : 1 ≤ ⌊C⌋₊ := Nat.le_floor (by simpa using hC)
  exact one_le_mul_of_one_le_of_one_le hf (Nat.one_le_pow _ _ (by omega))

private theorem card_patch_le (hp : RuleProperties d C P c₀ cPath) (j : g.TestLabel) :
    (d.rules j).patch.card ≤ labelBound C P d.b := by
  have hsub : (d.rules j).patch ⊆
      Finset.univ.filter fun x => siteDist (d.rules j).centre x ≤ 2 * patchRadius C P d.b :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, patch_dist hp hx⟩
  have hf : 1 ≤ ⌊C⌋₊ := Nat.le_floor (by simpa using hp.positive.1)
  calc
    _ ≤ (2 * (2 * patchRadius C P d.b) + 1) ^ 2 :=
      (Finset.card_le_card hsub).trans (card_siteDist_le _ _)
    _ ≤ (16 * patchRadius C P d.b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ labelBound C P d.b := Nat.le_mul_of_pos_left _ (by omega)

private theorem card_neighbours_le (hp : RuleProperties d C P c₀ cPath) (j : g.TestLabel) :
    (neighbours d.rules j).card ≤ labelBound C P d.b := by
  refine (Finset.card_le_card (t := labelsNear d C P (d.rules j).centre) ?_).trans
    (card_labelsNear hp _)
  intro k hk
  have hd := neighbour_dist hp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private theorem card_block_le (hp : RuleProperties d C P c₀ cPath)
    (hblock : d.block = g.index) (y : g.Y) :
    (g.block y).card ≤ labelBound C P d.b := by
  have hsub : (g.block y).card ≤
      (Finset.univ.filter fun z : g.X ⊕ g.Y => d.blockOf z = y).card := by
    refine Finset.card_le_card_of_injOn Sum.inl (fun x hx => ?_) (fun _ _ _ _ h => Sum.inl.inj h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [StepData.blockOf, hblock, Grid.block] using hx⟩
  have hf := Nat.le_floor (hp.blockSize y)
  exact hsub.trans (hf.trans (Nat.le_mul_of_pos_right _ (by positivity)))

/-- The three factors bound the neighbouring labels, patch sites, and children per site. -/
theorem card_componentChildren_le (hp : RuleProperties d C P c₀ cPath)
    (hblock : d.block = g.index) (A : Finset g.TestLabel) :
    (componentChildren d A).card ≤ A.card * labelBound C P d.b ^ 3 := by
  classical
  let : DecidableEq g.TestLabel := LinearOrder.toDecidableEq
  let K := labelBound C P d.b
  have hN : (Hist.neighbourhood d.rules A).card ≤ A.card * K :=
    Finset.card_biUnion_le_card_mul _ _ _ fun j _ => card_neighbours_le hp j
  have hP : (componentPatch d A).card ≤ (A.card * K) * K :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => card_patch_le hp j).trans
      (Nat.mul_le_mul_right _ hN)
  have hsub : componentChildren d A ⊆ (componentPatch d A).biUnion g.block := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨g.index x, (Finset.mem_filter.mp hx).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    _ ≤ (componentPatch d A).card * K := (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => card_block_le hp hblock y)
    _ ≤ (A.card * K * K) * K := Nat.mul_le_mul_right _ hP
    _ = A.card * labelBound C P d.b ^ 3 := by simp only [K, pow_succ, pow_zero, one_mul, mul_assoc]

/-- Connectivity in the square patch graph gives a chain of nearby label centres. -/
theorem reachable_centres (hp : RuleProperties d C P c₀ cPath)
    {A : Finset g.TestLabel} (hA : Hist.connected d.rules A) {j k : g.TestLabel}
    (hj : j ∈ A) (hk : k ∈ A) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧
      siteDist (d.rules u).centre (d.rules v).centre ≤ 8 * patchRadius C P d.b) j k :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, square_dist hp h.2.2⟩)
    _ _ (hA.2 j hj k hk)

omit [LinearOrder g.TestLabel] in
private theorem chain_dist (j : g.TestLabel) (l : List g.TestLabel)
    (hchain : (j :: l).IsChain fun u v =>
      siteDist (d.rules u).centre (d.rules v).centre ≤ 8 * patchRadius C P d.b)
    {k : g.TestLabel} (hk : k ∈ j :: l) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 8 * patchRadius C P d.b * l.length := by
  induction l generalizing j with
  | nil =>
    simp only [List.mem_singleton] at hk
    subst k
    simp [siteDist]
  | cons u l ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [siteDist]
    obtain ⟨hju, hu⟩ := List.isChain_cons_cons.mp hchain
    have huk := ih u hu hk
    have ht := Bg.PathGeometry.dist_triangle (d.rules j).centre (d.rules u).centre
      (d.rules k).centre
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- An exceptional child is within a distance linear in the size of its connected set. -/
theorem componentChildren_dist_le (hp : RuleProperties d C P c₀ cPath)
    {A : Finset g.TestLabel} (hA : Hist.connected d.rules A)
    {j : g.TestLabel} (hj : j ∈ A) {y : g.Y} (hy : y ∈ (d.rules j).patch)
    {z : g.X} (hz : z ∈ componentChildren d A) :
    siteDist (g.index z) y ≤ 24 * patchRadius C P d.b * A.card := by
  let : DecidableEq g.TestLabel := LinearOrder.toDecidableEq
  have hzP : g.index z ∈ componentPatch d A := (Finset.mem_filter.mp hz).2
  obtain ⟨u, hu, hz⟩ := Finset.mem_biUnion.mp hzP
  obtain ⟨k, hk, hku⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨l, hlen, hchain, hset⟩ := exists_walk
    (fun u v => siteDist (d.rules u).centre (d.rules v).centre ≤ 8 * patchRadius C P d.b)
    (fun u => by simp [siteDist]) (fun _ _ h => by rwa [Bg.PathGeometry.dist_comm])
    A j hj (fun v hv => reachable_centres hp hA hj hv) le_rfl
  have hjk := chain_dist j l hchain (List.mem_toFinset.mp (hset ▸ hk))
  have hku := neighbour_dist hp hku
  have hy := patch_dist hp hy
  have hz := patch_dist hp hz
  rw [Bg.PathGeometry.dist_comm] at hjk hku hz
  rw [hlen, ← Nat.mul_assoc, show (8 * patchRadius C P d.b) * 2 =
    16 * patchRadius C P d.b by ring] at hjk
  have h₁ := Bg.PathGeometry.dist_triangle (g.index z) (d.rules u).centre (d.rules k).centre
  have h₂ := Bg.PathGeometry.dist_triangle (g.index z) (d.rules k).centre (d.rules j).centre
  have h₃ := Bg.PathGeometry.dist_triangle (g.index z) (d.rules j).centre y
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hcard : 8 * patchRadius C P d.b ≤ 8 * patchRadius C P d.b * A.card :=
    Nat.le_mul_of_pos_right _ hpos
  rw [show 24 * patchRadius C P d.b * A.card =
    16 * patchRadius C P d.b * A.card + 8 * patchRadius C P d.b * A.card by ring]
  omega

end

end SigmaModel.TiltExceptionalCount
