module

public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Obs.Loads.Walk
public import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Bg.Polymer.Count.Animals
import SigmaModel.Proofs.Loc.Difference.FootprintGeometry

/-!
# InitialDensityHalf: bond neighbourhoods

Connected unions of the neighbourhoods in L1096–L1098 and their load bounds.
-/

@[expose] public section

namespace SigmaModel.InitialHalf

open ObsLoads Bg.Polymer
open scoped Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem lattice_in_box {z : Lattice} {r : ℕ} (hz : stepNorm z ≤ r) :
    z ∈ Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ)) := by
  rw [Finset.mem_Icc]
  simp only [stepNorm] at hz
  change (∀ i, -(r : ℤ) ≤ z i) ∧ (∀ i, z i ≤ (r : ℤ))
  have h (i : Fin 2) : (z i).natAbs ≤ r := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> omega
  exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩

/-- The graph metric ball, formed from a finite set of displacements. -/
noncomputable def ball (r : ℕ) (x : G) : Finset G :=
  ((Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ))).filter
    (fun z => stepNorm z ≤ r)).image (fun z => x + T.proj z)

theorem mem_ball {r : ℕ} {x y : G} :
    y ∈ ball T r x ↔ T.graphDist x y ≤ r := by
  unfold ball
  constructor
  · rintro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    exact (graphDist_le T (z := z) (by simp)).trans (Finset.mem_filter.mp hz).2
  · intro h
    obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
    have hb : stepNorm z ≤ r := hn ▸ h
    refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨lattice_in_box hb, hb⟩, ?_⟩
    rw [hz]
    abel

theorem card_ball (r : ℕ) (x : G) : (ball T r x).card ≤ (2 * r + 1) ^ 2 := by
  unfold ball
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (card_lattice_box r).le)

theorem graphDist_tip (e : EdgeOf G) : T.graphDist e.1 (T.tip e) ≤ 1 := by
  refine (graphDist_le T (z := unitStep e.2) ?_).trans_eq (stepNorm_unit _)
  simp [Periods.tip, Periods.step]

/-- Symmetric neighbourhood of a bond (the two balls at its endpoints). -/
noncomputable def neighbourhood (r : ℕ) (e : EdgeOf G) : Finset G :=
  ball T r e.1 ∪ ball T r (T.tip e)

theorem neighbourhood_base (r : ℕ) (e : EdgeOf G) :
    e.1 ∈ neighbourhood T r e :=
  Finset.mem_union_left _ ((mem_ball T).mpr (by simp [graphDist_self]))

theorem neighbourhood_tip (r : ℕ) (e : EdgeOf G) :
    T.tip e ∈ neighbourhood T r e :=
  Finset.mem_union_right _ ((mem_ball T).mpr (by simp [graphDist_self]))

theorem neighbourhood_dist {r : ℕ} {e : EdgeOf G} {x : G}
    (hx : x ∈ neighbourhood T r e) : T.graphDist e.1 x ≤ r + 1 := by
  rcases Finset.mem_union.mp hx with ha | hb
  · exact ((mem_ball T).mp ha).trans (Nat.le_succ r)
  · have h := graphDist_triangle T e.1 (T.tip e) x
    have ht := graphDist_tip T e
    have hd := (mem_ball T).mp hb
    omega

theorem neighbourhood_load {M : ℕ} (hM : 1 ≤ M) (e : EdgeOf G) :
    T.load M (neighbourhood T (M - 1) e) ≤ 1 := by
  refine load_min (by omega) ⟨fun _ => e.1, fun _ => by simp [graphDist_self], ?_⟩
  intro x hx
  have hd := neighbourhood_dist T hx
  rw [show M - 1 + 1 = M by omega] at hd
  exact ⟨0, by omega, by rwa [graphDist_symm T]⟩

private theorem dist_one {x y : G} (h : T.graphDist x y ≤ 1) :
    x = y ∨ T.Adj x y := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
  have hl : (z 0).natAbs + (z 1).natAbs ≤ 1 := by rwa [← hn] at h
  have he : z = 0 ∨ z = unitStep 0 ∨ z = -unitStep 0 ∨
      z = unitStep 1 ∨ z = -unitStep 1 := by
    have hs : ((z 0 = 0 ∧ z 1 = 0) ∨ (z 0 = 1 ∧ z 1 = 0) ∨
        (z 0 = -1 ∧ z 1 = 0) ∨ (z 0 = 0 ∧ z 1 = 1) ∨
        (z 0 = 0 ∧ z 1 = -1)) := by omega
    rcases hs with h | h | h | h | h
    · left
      ext i
      fin_cases i <;> simp [h.1, h.2]
    · right; left
      ext i
      fin_cases i <;> simp [unitStep, h.1, h.2]
    · right; right; left
      ext i
      fin_cases i <;> simp [unitStep, h.1, h.2]
    · right; right; right; left
      ext i
      fin_cases i <;> simp [unitStep, h.1, h.2]
    · right; right; right; right
      ext i
      fin_cases i <;> simp [unitStep, h.1, h.2]
  rcases he with rfl | rfl | rfl | rfl | rfl
  · left
    simpa [eq_comm, sub_eq_zero] using hz
  · right
    exact ⟨0, Or.inl (by unfold Periods.step; rw [hz]; abel)⟩
  · right
    refine ⟨0, Or.inr ?_⟩
    calc
      x = y - (y - x) := by abel
      _ = y + T.step 0 := by rw [← hz, map_neg, sub_neg_eq_add]; rfl
  · right
    exact ⟨1, Or.inl (by unfold Periods.step; rw [hz]; abel)⟩
  · right
    refine ⟨1, Or.inr ?_⟩
    calc
      x = y - (y - x) := by abel
      _ = y + T.step 1 := by rw [← hz, map_neg, sub_neg_eq_add]; rfl

theorem ball_connected (x : G) (r : ℕ) : T.Connected (ball T r x) := by
  let Q := ball T r x
  let adj : G → G → Prop := fun v w => v ∈ Q ∧ w ∈ Q ∧ T.Adj v w
  have hs : Std.Symm adj :=
    ⟨fun _ _ ⟨hv, hw, i, hi⟩ => ⟨hw, hv, i, hi.symm⟩⟩
  have from_center (v : G) (hv : v ∈ Q) : Relation.ReflTransGen adj x v := by
    obtain ⟨p⟩ := route_between ((mem_ball T).mp hv)
    have hmem (i : ℕ) (hi : i ≤ r) : p.atStep i ∈ Q := by
      apply (mem_ball T).mpr
      have hd := graphDist_along T p.step 0 i
      simpa [p.first] using hd.trans (by simpa using hi : 1 * i ≤ r)
    have hreach (i : ℕ) (hi : i ≤ r) : Relation.ReflTransGen adj x (p.atStep i) := by
      induction i with
      | zero => rw [p.first]
      | succ i ih =>
          obtain h | h := dist_one T (p.step i)
          · rw [← h]
            exact ih (by omega)
          · exact (ih (by omega)).tail ⟨hmem i (by omega), hmem _ hi, h⟩
    simpa only [p.finish r le_rfl] using hreach r le_rfl
  intro v hv w hw
  have hr := (@Relation.ReflTransGen.stdSymm _ _ hs).symm _ _ (from_center v hv)
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ (hr.trans (from_center w hw))

theorem neighbourhood_connected {r : ℕ} (hr : 1 ≤ r) (e : EdgeOf G) :
    T.Connected (neighbourhood T r e) :=
  LocRegionDifference.connected_union_of_common T
    (ball_connected T e.1 r) (ball_connected T (T.tip e) r)
    ((mem_ball T).mpr ((graphDist_tip T e).trans hr))
    ((mem_ball T).mpr (by simp [graphDist_self]))

/-- The support assigned to a connected collection of long bonds. -/
noncomputable def support (M : ℕ) (J : Finset (EdgeOf G)) : Finset G :=
  J.biUnion (neighbourhood T (M - 1))

theorem sites_subset_support (M : ℕ) (J : Finset (EdgeOf G)) :
    T.sites J ⊆ support T M J := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨e, he, neighbourhood_base T _ e⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨e, he, neighbourhood_tip T _ e⟩

theorem support_connected {M : ℕ} (hM : 2 ≤ M) {J : Finset (EdgeOf G)}
    (hJ : connected (neighbourhood T (M - 1)) J) :
    T.Connected (support T M J) := by
  let p := neighbourhood T (M - 1)
  let H := (overlapGraph p).induce (J : Set (EdgeOf G))
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
  let adj : G → G → Prop := fun v w => w ∈ support T M J ∧ T.Adj v w
  have lift (i : (J : Set (EdgeOf G))) (v w : G) (hv : v ∈ p i) (hw : w ∈ p i) :
      Relation.ReflTransGen adj v w :=
    Relation.ReflTransGen.mono
      (fun _ _ h => ⟨Finset.mem_biUnion.mpr ⟨i, i.property, h.1⟩, h.2⟩) _ _
      (neighbourhood_connected T (by omega : 1 ≤ M - 1) i v hv w hw)
  have hp := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (hJ.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  have reach (j : (J : Set (EdgeOf G)))
      (hj : Relation.ReflTransGen H.Adj ⟨a, ha⟩ j) :
      ∀ v ∈ p j, Relation.ReflTransGen adj x v := by
    induction hj with
    | refl => exact fun v hv => lift ⟨a, ha⟩ x v hxa hv
    | @tail i j _ hij ih =>
        intro v hv
        change (overlapGraph p).Adj i.val j.val at hij
        rw [overlapGraph, SimpleGraph.fromRel_adj] at hij
        have h : ¬ Disjoint (p i) (p j) := by
          rcases hij.2 with h | h
          · exact h
          · exact fun hd => h hd.symm
        obtain ⟨w, hwi, hwj⟩ := Finset.not_disjoint_iff.mp h
        exact (ih w hwi).trans (lift j w v hwj hv)
  exact reach ⟨b, hb⟩ hp y hyb

/-- Number of possible neighbouring marked bonds, including a possible first mark. -/
def branching (M : ℕ) : ℕ := 2 * (4 * M + 1) ^ 2

private noncomputable def around (r : ℕ) (x : G) : Finset (EdgeOf G) :=
  ball T r x ×ˢ Finset.univ

private theorem card_around (r : ℕ) (x : G) : (around T r x).card ≤ 2 * (2*r+1)^2 := by
  unfold around
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (card_ball T r x)

private theorem adj_near {M : ℕ} (hM : 1 ≤ M) {e f : EdgeOf G}
    (h : (overlapGraph (neighbourhood T (M - 1))).Adj e f) :
    f ∈ around T (2 * M) e.1 := by
  rw [overlapGraph, SimpleGraph.fromRel_adj] at h
  have hnd : ¬ Disjoint (neighbourhood T (M - 1) e) (neighbourhood T (M - 1) f) := by
    rcases h.2 with h | h
    · exact h
    · exact fun hd => h hd.symm
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hnd
  have h₁ := neighbourhood_dist T hx
  have h₂ := neighbourhood_dist T hx'
  have ht := graphDist_triangle T e.1 x f.1
  rw [graphDist_symm T x f.1] at ht
  exact Finset.mem_product.mpr ⟨(mem_ball T).mpr (by omega), Finset.mem_univ _⟩

theorem support_count {M : ℕ} (hM : 1 ≤ M) (x : G) (j : ℕ) :
    ∃ A : Finset (Finset (EdgeOf G)), (∀ J, J ∈ A ↔
      J.card = j ∧ x ∈ support T M J ∧ connected (neighbourhood T (M - 1)) J) ∧
      A.card ≤ branching M ^ (2 * j) := by
  let H := overlapGraph (neighbourhood T (M - 1))
  let R := around T (2 * M) x
  let : H.LocallyFinite := fun e =>
    ((around T (2 * M) e.1).finite_toSet.subset
      (fun f hf => adj_near T hM (show H.Adj e f from hf))).fintype
  have hd (e : EdgeOf G) : H.degree e ≤ branching M := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card (s := H.neighborFinset e)
      (t := around T (2 * M) e.1) fun f hf =>
        adj_near T hM ((SimpleGraph.mem_neighborFinset _ _ _).mp hf)).trans ?_
    simpa [branching, ← Nat.mul_assoc] using card_around T (2 * M) e.1
  obtain ⟨A, hA, hc⟩ := Bg.TourCount.proof H (branching M) hd R j
  refine ⟨A.filter (fun J => x ∈ support T M J), ?_, ?_⟩
  · intro J
    rw [Finset.mem_filter, hA]
    constructor
    · rintro ⟨⟨hj, _, hconn⟩, hx⟩
      exact ⟨hj, hx, hconn⟩
    · rintro ⟨hj, hx, hconn⟩
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      have hdist := neighbourhood_dist T hxe
      rw [graphDist_symm T e.1 x] at hdist
      have heR : e ∈ R := Finset.mem_product.mpr
        ⟨(mem_ball T).mpr (by omega), Finset.mem_univ _⟩
      exact ⟨⟨hj, Finset.not_disjoint_iff.mpr ⟨e, he, heR⟩, hconn⟩, hx⟩
  · by_cases hj : j = 0
    · subst j
      have he : A.filter (fun J => x ∈ support T M J) = ∅ := by
        ext J
        simp only [Finset.mem_filter, hA, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hcard, _, _⟩, hx⟩
        rw [Finset.card_eq_zero.mp hcard, support, Finset.biUnion_empty] at hx
        exact Finset.notMem_empty _ hx
      simp [he]
    · refine (Finset.card_filter_le _ _).trans (hc.trans ?_)
      have hR : R.card ≤ branching M := by
        simpa [R, branching, ← Nat.mul_assoc] using card_around T (2 * M) x
      calc
        _ ≤ branching M * branching M ^ (2 * (j - 1)) := Nat.mul_le_mul_right _ hR
        _ = branching M ^ (2 * (j - 1) + 1) := by rw [pow_succ, Nat.mul_comm]
        _ ≤ branching M ^ (2 * j) := Nat.pow_le_pow_right (by unfold branching; positivity)
          (by omega)

end SigmaModel.InitialHalf

