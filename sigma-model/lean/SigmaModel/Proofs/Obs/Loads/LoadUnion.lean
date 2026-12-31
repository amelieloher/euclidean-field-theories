module

public import SigmaModel.Statements.Obs.Loads
import SigmaModel.Proofs.Bg.Polymer.Count.Tour
import SigmaModel.Proofs.Obs.Loads.Cover
import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# LoadUnion (L1053–L1055)

Sample each walk at intervals of `M`. Intersections join the corresponding
chains of sampled centres. A closed tour of the resulting finite graph visits
every centre with at most twice as many steps as centres.
-/

public section

namespace SigmaModel

open ObsLoads
open scoped Classical

private theorem reachable_of_fibres {ι : Type} {V : ι → Type}
    (I : SimpleGraph ι) (H : SimpleGraph (Σ i, V i))
    (b : ∀ i, V i) (hI : I.Connected)
    (hf : ∀ i (x : V i), H.Reachable ⟨i, b i⟩ ⟨i, x⟩)
    (he : ∀ {i j}, I.Adj i j → ∃ (x : V i) (y : V j), H.Reachable ⟨i, x⟩ ⟨j, y⟩) :
    H.Connected := by
  have hb {i j : ι} (h : Relation.ReflTransGen I.Adj i j) :
      H.Reachable ⟨i, b i⟩ ⟨j, b j⟩ := by
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ hij ih =>
      obtain ⟨x, y, he'⟩ := he hij
      exact ih.trans ((hf _ x).trans (he'.trans (hf _ y).symm))
  have : Nonempty (Σ i, V i) := hI.nonempty.map fun i => ⟨i, b i⟩
  refine ⟨fun x y => ?_⟩
  exact (hf x.1 x.2).symm.trans
    ((hb ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hI.preconnected _ _))).trans
      (hf y.1 y.2))

private theorem overlap_point {ι G : Type} {P : ι → Finset G} {i j : ι}
    (h : (Bg.Polymer.overlapGraph P).Adj i j) : ∃ x ∈ P i, x ∈ P j := by
  rw [Bg.Polymer.overlapGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact Finset.not_disjoint_iff.mp h
  · obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨x, hy, hx⟩

private theorem sample_cover {G : Type} [AddCommGroup G] (T : Periods G) {c : ℕ → G}
    {P : Finset G} {M h : ℕ} (hM : 1 ≤ M)
    (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1)
    (hP : ∀ x ∈ P, ∃ i ≤ M * h, T.graphDist x (c i) ≤ M)
    {x : G} (hx : x ∈ P) :
    ∃ j : Fin (h + 1), T.graphDist (c (M * j)) x ≤ 2 * M := by
  obtain ⟨i, hi, hd⟩ := hP x hx
  have hdiv : i / M < h + 1 := by
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    rw [Nat.add_mul, one_mul, Nat.mul_comm h M]
    omega
  refine ⟨⟨i / M, hdiv⟩, ?_⟩
  have hs := sample_near hc hM i
  have ht := graphDist_triangle T (c (M * (i / M))) (c i) x
  rw [graphDist_symm T (c i) x] at ht
  change T.graphDist (c (M * (i / M))) x ≤ 2 * M
  omega

private theorem sample_chain_connected {G : Type} [AddCommGroup G] (T : Periods G)
    {ι : Type} (h : ι → ℕ) (c : ι → ℕ → G) (M : ℕ)
    (hc : ∀ i j, T.graphDist (c i j) (c i (j + 1)) ≤ 1)
    (H : SimpleGraph (Σ i, Fin (h i + 1)))
    (reach : ∀ a b, T.graphDist (c a.1 (M * a.2)) (c b.1 (M * b.2)) ≤ 4 * M →
      H.Reachable a b) (i : ι) (j : Fin (h i + 1)) :
    H.Reachable ⟨i, 0⟩ ⟨i, j⟩ := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ j ih =>
    have hlt : j < h i + 1 := by omega
    refine (ih hlt).trans (reach ⟨i, ⟨j, hlt⟩⟩ ⟨i, ⟨j + 1, hj⟩⟩ ?_)
    have hd := graphDist_along T (hc i) (M * j) M
    simp only [one_mul, ← Nat.mul_succ] at hd
    exact hd.trans (by omega)

private theorem centres_tour {G ι : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
    (P : ι → Finset G) (D : Finset ι) (hM : 1 ≤ M) (hD : Bg.Polymer.connected P D) :
    ∃ (f : ℕ → G) (N : ℕ),
      (∀ j, T.graphDist (f j) (f (j + 1)) ≤ 4 * M) ∧
      (∀ i ∈ D, ∀ x ∈ P i, ∃ j ≤ N, T.graphDist (f j) x ≤ 2 * M) ∧
      N + 1 ≤ 4 * ∑ i ∈ D, T.load M (P i) := by
  let I := (Bg.Polymer.overlapGraph P).induce (D : Set ι)
  let h (i : (D : Set ι)) := T.load M (P i)
  choose c hc hP using fun i : (D : Set ι) => (load_eligible (T := T) hM (P i)).2
  let V := Σ i, Fin (h i + 1)
  let atCentre (v : V) := c v.1 (M * v.2)
  let H : SimpleGraph V :=
    { Adj := fun v w => v ≠ w ∧ T.graphDist (atCentre v) (atCentre w) ≤ 4 * M
      symm := by
        constructor
        intro v w hvw
        exact ⟨hvw.1.symm, (graphDist_symm T (atCentre w) (atCentre v)).le.trans hvw.2⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have reach (a b : V) (hd : T.graphDist (atCentre a) (atCentre b) ≤ 4 * M) :
      H.Reachable a b := by
    by_cases he : a = b
    · subst b
      exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (show H.Adj a b from ⟨he, hd⟩)
  have hs (i : (D : Set ι)) {x : G} (hx : x ∈ P i) :
      ∃ j : Fin (h i + 1), T.graphDist (atCentre ⟨i, j⟩) x ≤ 2 * M :=
    sample_cover T hM (hc i) (hP i) hx
  have hH : H.Connected := by
    refine reachable_of_fibres I H (fun _ => 0) hD
      (sample_chain_connected T h c M hc H reach) ?_
    intro i j hij
    obtain ⟨x, hxi, hxj⟩ := overlap_point (show (Bg.Polymer.overlapGraph P).Adj i j from hij)
    obtain ⟨v, hv⟩ := hs i hxi
    obtain ⟨w, hw⟩ := hs j hxj
    refine ⟨v, w, reach ⟨i, v⟩ ⟨j, w⟩ ?_⟩
    have ht := graphDist_triangle T (atCentre ⟨i, v⟩) x (atCentre ⟨j, w⟩)
    rw [graphDist_symm T x] at ht
    omega
  obtain ⟨v⟩ := hH.nonempty
  have hall : (H.induce (Finset.univ : Finset V)).Connected := by
    rw [Finset.coe_univ]
    exact ((SimpleGraph.induceUnivIso H).connected_iff).mpr hH
  obtain ⟨p, hp, hsupp⟩ := Bg.SupportTour.proof H Finset.univ v (Finset.mem_univ _) hall
  refine ⟨fun j => atCentre (p.getVert j), p.length, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < p.length
    · exact (show p.getVert j ≠ p.getVert (j + 1) ∧ _ from p.adj_getVert_succ hj).2
    · simp [p.getVert_of_length_le (by omega : p.length ≤ j),
        p.getVert_of_length_le (by omega : p.length ≤ j + 1), graphDist_self]
  · intro i hi x hx
    obtain ⟨j, hj⟩ := hs ⟨i, hi⟩ hx
    have hm : (⟨⟨i, hi⟩, j⟩ : V) ∈ p.support := by
      apply (@List.mem_toFinset V (Classical.decEq V) _ _).mp
      exact hsupp.symm ▸ Finset.mem_univ _
    obtain ⟨k, hk, hk'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
    exact ⟨k, hk', by simpa only [hk] using hj⟩
  · have hcard : (Finset.univ : Finset V).card = ∑ i ∈ D, (T.load M (P i) + 1) := by
      rw [Finset.card_univ, Fintype.card_sigma]
      simp only [Fintype.card_fin, h]
      exact Finset.sum_coe_sort D (fun i => T.load M (P i) + 1)
    have hsum : (∑ i ∈ D, (T.load M (P i) + 1)) ≤ ∑ i ∈ D, 2 * T.load M (P i) :=
      Finset.sum_le_sum fun i _ => by
        have := (load_eligible (T := T) hM (P i)).1
        omega
    rw [← Finset.mul_sum] at hsum
    have hv : 0 < (Finset.univ : Finset V).card := Finset.card_pos.mpr ⟨v, Finset.mem_univ _⟩
    omega

theorem LoadUnion.proof : LoadUnion.Stmt := by
  intro K
  let A := meshCost (K + 4) + (K + 4) + 1
  refine ⟨4 * (A : ℝ), by dsimp [A]; positivity, ?_⟩
  intro G ι _ T M P D U hM hD hU
  obtain ⟨f, N, hf, hcov, hN⟩ := centres_tour T M P D hM hD
  have hstep (j : ℕ) : T.graphDist (f j) (f (j + 1)) ≤ (K + 4) * M :=
    (hf j).trans (Nat.mul_le_mul_right _ (by omega))
  have hcover (y : G) (hy : y ∈ U) : ∃ j ≤ N, T.graphDist (f j) y ≤ (K + 4) * M := by
    obtain ⟨i, hi, x, hx, hxy⟩ := hU y hy
    obtain ⟨j, hj, hdist⟩ := hcov i hi x hx
    refine ⟨j, hj, (graphDist_triangle T _ x _).trans ?_⟩
    rw [Nat.add_mul]
    omega
  have hload := load_le_of_centres T (K + 4) M hM U f N hstep hcover
  have hb : T.load M U ≤ (4 * A) * ∑ i ∈ D, T.load M (P i) := by
    calc
      _ ≤ A * (N + 1) := hload
      _ ≤ A * (4 * ∑ i ∈ D, T.load M (P i)) := Nat.mul_le_mul_left A hN
      _ = _ := by ring
  exact_mod_cast hb

end SigmaModel
