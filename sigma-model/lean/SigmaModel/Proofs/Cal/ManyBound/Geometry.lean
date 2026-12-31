module

public import SigmaModel.Statements.Cal.SimulatorSteps
public import SigmaModel.Proofs.Hist.WordCount.Lattice
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Distances between labels and the number of label paths
For `CalManyBound`, P2:L4780–4793. The patches of the labels have diameter at most 4ρ, where ρ is
the radius of P2:L1482–1506. Two labels adjacent at distance two therefore lie within a fixed
multiple of ρ, and the paths of labels of a given length which start at a window are counted by
their first label and the number of successors of a label.
-/

public section

namespace SigmaModel.CalManyBound

open Compact Hist HistoryWordCount

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

omit [NeZero R] in
theorem siteDist_symm (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

omit [NeZero R] in
theorem siteDist_zero (x : Site R R) : siteDist x x = 0 := by simp [siteDist]

/-- The patches are nonempty and lie in the coordinate balls of radius ρ around the centres, and a
bounded number of labels has a given centre. -/
structure Shape (d : StepData X Y (Site R R) J n) (ρ K : ℕ) : Prop where
  nonempty : ∀ j, (d.rules j).patch.Nonempty
  ball : ∀ j, (d.rules j).patch ⊆ Compact.ball (d.rules j).centre ρ
  labels : ∀ x, (Finset.univ.filter fun j => (d.rules j).centre = x).card ≤ K

theorem shape_of [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (h : RuleProperties d C P c₀ cPath) :
    Shape d ⌈logarithmic C P d.b⌉₊ ⌊C⌋₊ where
  nonempty j := (h.moving j).1.mono (h.locality j).1
  ball := h.patch
  labels x := Nat.le_floor (h.labelsAt x)

variable {d : StepData X Y (Site R R) J n} {ρ K : ℕ}

omit [LinearOrder J] in
theorem dist_patch (h : Shape d ρ K) {j : J} {y z : Site R R} (hy : y ∈ (d.rules j).patch)
    (hz : z ∈ (d.rules j).patch) : siteDist y z ≤ 4 * ρ := by
  have h1 := siteDist_le_of_mem_ball (h.ball j hy)
  have h2 := siteDist_le_of_mem_ball (h.ball j hz)
  have h3 := CompactLocalCentres.siteDist_triangle y (d.rules j).centre z
  rw [siteDist_symm y (d.rules j).centre] at h3
  omega

omit [NeZero R] in
theorem mem_neighbours_symm {j k : J} (h : k ∈ neighbours d.rules j) :
    j ∈ neighbours d.rules k := by
  classical
  unfold neighbours at h ⊢
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have h' := (Finset.mem_filter.mp h).2
    unfold Compact.adjacent at h' ⊢
    rwa [Finset.inter_comm]

/-- A step to a neighbour adds at most one diameter. -/
theorem near_neighbour (h : Shape d ρ K) {j k : J} (hk : k ∈ neighbours d.rules j)
    {x : Site R R} {D : ℕ} (hj : ∀ y ∈ (d.rules j).patch, siteDist x y ≤ D) :
    ∀ w ∈ (d.rules k).patch, siteDist x w ≤ D + 4 * ρ := by
  classical
  intro w hw
  unfold neighbours at hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact (hj w hw).trans (Nat.le_add_right _ _)
  · have h' := (Finset.mem_filter.mp hk).2
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr h'
    rw [Finset.mem_inter] at hz
    exact (CompactLocalCentres.siteDist_triangle x z w).trans
      (Nat.add_le_add (hj z hz.1) (dist_patch h hz.2 hw))

theorem near_adjacent (h : Shape d ρ K) {j k : J} (hk : squareAdjacent d.rules j k)
    {x : Site R R} {D : ℕ} (hj : ∀ y ∈ (d.rules j).patch, siteDist x y ≤ D) :
    ∀ w ∈ (d.rules k).patch, siteDist x w ≤ D + 8 * ρ := by
  obtain ⟨m, hm⟩ := hk
  rw [Finset.mem_inter] at hm
  intro w hw
  have h1 := near_neighbour h (mem_neighbours_symm hm.2) (near_neighbour h hm.1 hj) w hw
  omega

/-- All labels of a path lie near its first label. -/
theorem near_chain (h : Shape d ρ K) {x : Site R R} :
    ∀ (t : List J) (j : J) (D : ℕ), (j :: t).IsChain (squareAdjacent d.rules) →
      (∀ y ∈ (d.rules j).patch, siteDist x y ≤ D) →
      ∀ k ∈ j :: t, ∀ w ∈ (d.rules k).patch, siteDist x w ≤ D + 8 * ρ * t.length := by
  intro t
  induction t with
  | nil =>
    intro j D _ hj k hk w hw
    rw [List.mem_singleton] at hk
    subst hk
    exact (hj w hw).trans (Nat.le_add_right _ _)
  | cons a t ih =>
    intro j D hc hj k hk w hw
    rw [List.isChain_cons_cons] at hc
    have e : D + 8 * ρ * (a :: t).length = D + 8 * ρ + 8 * ρ * t.length := by
      rw [List.length_cons]; ring
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (hj w hw).trans (Nat.le_add_right _ _)
    · rw [e]
      exact ih a _ hc.2 (near_adjacent h hc.1 hj) k hk w hw

/-- The labels adjacent at distance two. -/
noncomputable def successors (d : StepData X Y (Site R R) J n) (j : J) : Finset J := by
  classical
  exact Finset.univ.filter fun k => squareAdjacent d.rules j k

omit [NeZero R] in
theorem mem_successors {j k : J} : k ∈ successors d j ↔ squareAdjacent d.rules j k := by
  classical
  simp [successors]

theorem card_near (h : Shape d ρ K) (z : Site R R) (s : ℕ) (S : Finset J)
    (hS : ∀ j ∈ S, ∃ y ∈ (d.rules j).patch, siteDist z y ≤ s) :
    S.card ≤ K * (2 * (s + 2 * ρ) + 1) ^ 2 := by
  classical
  let B := Finset.univ.filter fun x : Site R R => siteDist z x ≤ s + 2 * ρ
  have hsub : S ⊆ B.biUnion fun x => Finset.univ.filter fun j => (d.rules j).centre = x := by
    intro j hj
    obtain ⟨y, hy, hzy⟩ := hS j hj
    refine Finset.mem_biUnion.mpr ⟨(d.rules j).centre, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h1 := siteDist_le_of_mem_ball (h.ball j hy)
    have h2 := CompactLocalCentres.siteDist_triangle z y (d.rules j).centre
    rw [siteDist_symm y (d.rules j).centre] at h2
    omega
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ K fun x _ => h.labels x).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (card_siteDist_le z _)

/-- The bound on the number of successors. -/
@[expose] def degree (ρ K : ℕ) : ℕ := K * (28 * ρ + 1) ^ 2

theorem card_successors (h : Shape d ρ K) (j : J) : (successors d j).card ≤ degree ρ K := by
  obtain ⟨z, hz⟩ := h.nonempty j
  have := card_near h z (12 * ρ) (successors d j) fun k hk => by
    obtain ⟨w, hw⟩ := h.nonempty k
    refine ⟨w, hw, ?_⟩
    have := near_adjacent h (mem_successors.mp hk) (fun y hy => dist_patch h hz hy) w hw
    omega
  refine this.trans (le_of_eq ?_)
  unfold degree
  ring

/-- The paths of N labels which start at a label whose patch meets A. -/
noncomputable def paths (d : StepData X Y (Site R R) J n) (A : Finset (Site R R))
    (N : ℕ) : Finset (List J) :=
  (Finset.univ.filter fun j => ((d.rules j).patch ∩ A).Nonempty).biUnion
    fun j => walks (successors d) (N - 1) j

theorem card_paths (h : Shape d ρ K) (A : Finset (Site R R)) {N : ℕ} (hN : 1 ≤ N) :
    (paths d A N).card ≤ A.card * degree ρ K ^ N := by
  classical
  have hstart : (Finset.univ.filter fun j => ((d.rules j).patch ∩ A).Nonempty).card ≤
      A.card * degree ρ K := by
    have hsub : (Finset.univ.filter fun j => ((d.rules j).patch ∩ A).Nonempty) ⊆
        A.biUnion fun z => Finset.univ.filter fun j => z ∈ (d.rules j).patch := by
      intro j hj
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_inter] at hz
      exact Finset.mem_biUnion.mpr ⟨z, hz.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ?_)
    refine (card_near h z 0 _ fun j hj => ⟨z, (Finset.mem_filter.mp hj).2,
      (siteDist_zero z).le⟩).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have e : degree ρ K ^ N = degree ρ K * degree ρ K ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  rw [e, ← mul_assoc]
  exact (Finset.card_biUnion_le_card_mul _ _ (degree ρ K ^ (N - 1)) fun j _ =>
    card_walks_le _ (card_successors h) _ _).trans (Nat.mul_le_mul_right _ hstart)

omit [NeZero R] in
theorem mem_paths {A : Finset (Site R R)} {j : J} {t : List J} {N : ℕ}
    (hc : (j :: t).IsChain (squareAdjacent d.rules)) (hA : ((d.rules j).patch ∩ A).Nonempty)
    (hlen : (j :: t).length = N) : j :: t ∈ paths d A N := by
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, ?_⟩
  have e : N - 1 = t.length := by rw [← hlen, List.length_cons, Nat.add_sub_cancel]
  rw [e]
  exact mem_walks _ _ _ (hc.imp fun _ _ hab => mem_successors.mpr hab)

/-- A set of diameter at most D has boundedly many sites. -/
theorem card_window {A : Finset (Site R R)} {D : ℕ} (hA : A.Nonempty)
    (hD : Hist.setDiameter A ≤ D) : A.card ≤ (2 * D + 1) ^ 2 := by
  classical
  obtain ⟨x, hx⟩ := hA
  refine (Finset.card_le_card fun y hy => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩).trans (card_siteDist_le x D)
  refine le_trans ?_ hD
  unfold Hist.setDiameter
  exact (Finset.le_sup (f := fun y => siteDist x y) hy).trans
    (Finset.le_sup (f := fun x => A.sup fun y => siteDist x y) hx)

end SigmaModel.CalManyBound
