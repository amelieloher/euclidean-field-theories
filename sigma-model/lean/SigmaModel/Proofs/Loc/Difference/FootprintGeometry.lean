module

public import SigmaModel.Statements.Loc.CoverAssembly
import SigmaModel.Proofs.Obs.Loads.Walk
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-!
# LocRegionDifference, connected enlargements (L2914, L2960–L2965, L2974)

Balls placed at intervals of one load scale cover a support. Intersections
and exterior boundary edges connect these enlargements.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators Classical
open ObsLoads

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem connected_union_of_common {P Q : Finset G} (hP : T.Connected P) (hQ : T.Connected Q)
    {v : G} (hvP : v ∈ P) (hvQ : v ∈ Q) : T.Connected (P ∪ Q) := by
  have join {x y : G} {R : Finset G} (hR : R ⊆ P ∪ Q)
      (h : Relation.ReflTransGen (fun a b => b ∈ R ∧ T.Adj a b) x y) :
      Relation.ReflTransGen (fun a b => b ∈ P ∪ Q ∧ T.Adj a b) x y :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hR h.1, h.2⟩) _ _ h
  intro x hx y hy
  have hp : Relation.ReflTransGen (fun a b => b ∈ P ∪ Q ∧ T.Adj a b) x v := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact join Finset.subset_union_left (hP _ hx _ hvP)
    · exact join Finset.subset_union_right (hQ _ hx _ hvQ)
  apply hp.trans
  rcases Finset.mem_union.mp hy with hy | hy
  · exact join Finset.subset_union_left (hP _ hvP _ hy)
  · exact join Finset.subset_union_right (hQ _ hvQ _ hy)

private theorem adj_or_eq_of_dist_le_one {x y : G} (h : T.graphDist x y ≤ 1) :
    x = y ∨ T.Adj x y := by
  open Bg Bg.PathGeometry in
  obtain ⟨z, hz, hlen⟩ := graphDist_witness T x y
  have hle : (coordinatePath z).length ≤ 1 := by rwa [length_coordinatePath, ← stepNorm, hlen]
  generalize hl : coordinatePath z = p at hle
  cases p with
  | nil =>
      have he := offset_end z
      rw [hl] at he
      have hz0 : z = 0 := by simpa [offset_zero] using he.symm
      rw [hz0, map_zero, eq_comm, sub_eq_zero] at hz
      exact Or.inl hz.symm
  | cons u p =>
      have hp : p = [] := List.length_eq_zero_iff.mp (by simpa using hle)
      have he := offset_end z
      have hsucc := offset_succ z (⟨0, by rw [hl]; simp⟩ : Fin (coordinatePath z).length)
      have hlen1 : (coordinatePath z).length = 1 := by simp [hl, hp]
      rw [hlen1] at he
      have hu : pathOffset z 1 = signedStep u := by
        simpa [hl, offset_zero] using hsucc
      rw [hu] at he
      rw [← he] at hz
      right
      rcases u with ⟨i, c⟩
      cases c
      · refine ⟨i, Or.inr ?_⟩
        change T.proj (-unitStep i) = y - x at hz
        rw [map_neg] at hz
        rw [sub_eq_iff_eq_add.mp hz.symm, Periods.step]
        abel
      · refine ⟨i, Or.inl ?_⟩
        change T.proj (unitStep i) = y - x at hz
        simpa only [Periods.step, add_comm] using (sub_eq_iff_eq_add.mp hz.symm)

variable [Fintype G]

private noncomputable def footprintBall (x : G) (r : ℕ) : Finset G :=
  Finset.univ.filter (fun y => T.graphDist x y ≤ r)

private theorem footprintBall_mem {x y : G} {r : ℕ} :
    y ∈ footprintBall T x r ↔ T.graphDist x y ≤ r := by simp [footprintBall]

private theorem footprintBall_connected (x : G) (r : ℕ) :
    T.Connected (footprintBall T x r) := by
  let Q := footprintBall T x r
  let adj : G → G → Prop := fun v w => v ∈ Q ∧ w ∈ Q ∧ T.Adj v w
  have hs : Std.Symm adj :=
    ⟨fun _ _ ⟨hv, hw, i, hi⟩ => ⟨hw, hv, i, hi.symm⟩⟩
  have from_center (v : G) (hv : v ∈ Q) : Relation.ReflTransGen adj x v := by
    obtain ⟨p⟩ := route_between ((footprintBall_mem T).mp hv)
    have hmem (i : ℕ) (hi : i ≤ r) : p.atStep i ∈ Q := by
      apply (footprintBall_mem T).mpr
      have hd := graphDist_along T p.step 0 i
      simpa [p.first] using hd.trans (by simpa using hi : 1 * i ≤ r)
    have hreach (i : ℕ) (hi : i ≤ r) : Relation.ReflTransGen adj x (p.atStep i) := by
      induction i with
      | zero => rw [p.first]
      | succ i ih =>
          obtain h | h := adj_or_eq_of_dist_le_one T (p.step i)
          · rw [← h]
            exact ih (by omega)
          · exact (ih (by omega)).tail ⟨hmem i (by omega), hmem _ hi, h⟩
    simpa only [p.finish r le_rfl] using hreach r le_rfl
  intro v hv w hw
  have hr := (@Relation.ReflTransGen.stdSymm _ _ hs).symm _ _ (from_center v hv)
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ (hr.trans (from_center w hw))

theorem load_connected_enlargement {M : ℕ} (hM : 1 ≤ M) (P : Finset G) :
    ∃ Q : Finset G, P ⊆ Q ∧ Q.Nonempty ∧ T.Connected Q ∧
      Q.card ≤ 50 * M ^ 2 * T.load M P := by
  let h := T.load M P
  obtain ⟨hh, c, hc, hcov⟩ := load_eligible (T := T) hM P
  let B := fun j : ℕ => footprintBall T (c (j * M)) (2 * M)
  let Q := fun j : ℕ => (Finset.range (j + 1)).biUnion B
  have hcenter (j : ℕ) : c (j * M) ∈ B j := by
    apply (footprintBall_mem T).mpr
    simp [graphDist_self]
  have hconn (j : ℕ) : T.Connected (Q j) := by
    induction j with
    | zero => simpa [Q, B] using footprintBall_connected T (c 0) (2 * M)
    | succ j ih =>
        dsimp only [Q]
        have hr : Finset.range (j + 1 + 1) = insert (j + 1) (Finset.range (j + 1)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert]
          omega
        rw [hr, Finset.biUnion_insert]
        have hs : c ((j + 1) * M) ∈ B j := by
          apply (footprintBall_mem T).mpr
          rw [Nat.add_mul, one_mul]
          exact (graphDist_along T hc _ M).trans (by omega)
        exact connected_union_of_common T (footprintBall_connected T _ _) ih (hcenter _)
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hs⟩)
  refine ⟨Q h, ?_, ⟨c 0, Finset.mem_biUnion.mpr ⟨0, by simp, by simpa using hcenter 0⟩⟩,
    hconn h, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := hcov x hx
    have hdiv : i / M ≤ h := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hi)
    have hj : i / M * M ≤ i := Nat.div_mul_le_self _ _
    have hrem : i - i / M * M ≤ M := by
      have he := Nat.mod_add_div i M
      have hlt := Nat.mod_lt i (by omega : 0 < M)
      rw [Nat.mul_comm M] at he
      omega
    have hd := (graphDist_along_le T hc hj).trans (by simpa using hrem : 1 * (i - i / M * M) ≤ M)
    refine Finset.mem_biUnion.mpr ⟨i / M, Finset.mem_range.mpr (by omega), ?_⟩
    apply (footprintBall_mem T).mpr
    have hb := graphDist_triangle T (c (i / M * M)) (c i) x
    rw [graphDist_symm T (c i) x] at hb
    omega
  · have hball (j : ℕ) : (B j).card ≤ 25 * M ^ 2 := by
      apply (LocSiteSums.graphBall_card T (c (j * M)) (2 * M)).trans
      have hp : 2 * (2 * M) + 1 ≤ 5 * M := by omega
      exact (Nat.pow_le_pow_left hp 2).trans_eq (by ring)
    calc
      _ ≤ (h + 1) * (25 * M ^ 2) := by
        simpa only [Q, Finset.card_range] using Finset.card_biUnion_le_card_mul
          (Finset.range (h + 1)) B (25 * M ^ 2) (fun j _ => hball j)
      _ ≤ (2 * h) * (25 * M ^ 2) :=
        Nat.mul_le_mul_right _ (by change 1 ≤ h at hh; omega)
      _ = _ := by dsimp [h]; ring

omit [Fintype G] in
theorem connected_biUnion_of_paths {V : Type} (S : Finset V) (F : V → Finset G)
    (r : V → V → Prop) (hF : ∀ i ∈ S, T.Connected (F i))
    (hover : ∀ i j, r i j → ∃ x, x ∈ F i ∧ x ∈ F j)
    (hpath : ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen
      (fun i j => i ∈ S ∧ j ∈ S ∧ r i j) i j) :
    T.Connected (S.biUnion F) := by
  let Q := S.biUnion F
  let adj : G → G → Prop := fun a b => b ∈ Q ∧ T.Adj a b
  have lift {i x y} (hi : i ∈ S) (hx : x ∈ F i) (hy : y ∈ F i) :
      Relation.ReflTransGen adj x y :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_biUnion.mpr ⟨i, hi, h.1⟩, h.2⟩)
      _ _ (hF i hi x hx y hy)
  intro x hx y hy
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
  have connect {j : V} (p : Relation.ReflTransGen
      (fun i j => i ∈ S ∧ j ∈ S ∧ r i j) i j) :
      ∀ y ∈ F j, Relation.ReflTransGen adj x y := by
    induction p with
    | refl => exact fun _ => lift hi hxi
    | @tail u v _ huv ih =>
        intro y hyv
        obtain ⟨z, hzu, hzv⟩ := hover u v huv.2.2
        exact (ih z hzu).trans (lift huv.2.1 hzv hyv)
  exact connect (hpath i hi j hj) y hyj

theorem exists_boundary_enlargement {R P : Finset G} (hRP : R ⊆ P) (hP : T.Connected P) :
    ∃ Q : Finset G, P ⊆ Q ∧ T.locBoundary R ⊆ (Q : Set G) ∧ T.Connected Q ∧
      Q.card ≤ 9 * P.card := by
  let Q := P.biUnion (fun p => footprintBall T p 1)
  have hPQ : P ⊆ Q := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨x, hx, (footprintBall_mem T).mpr (by simp [graphDist_self])⟩
  have hpath (x : G) (hx : x ∈ P) (y : G) (hy : y ∈ P) :
      Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ T.Adj a b) x y := by
    have lift {y : G} (p : Relation.ReflTransGen (fun a b => b ∈ P ∧ T.Adj a b) x y) :
        y ∈ P ∧ Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ T.Adj a b) x y := by
      induction p with
      | refl => exact ⟨hx, .refl⟩
      | tail _ h ih => exact ⟨h.1, ih.2.tail ⟨ih.1, h.1, h.2⟩⟩
    exact (lift (hP x hx y hy)).2
  have hadj {x y} (h : T.Adj x y) : T.graphDist x y ≤ 1 := by
    have forward (v : G) (i : Fin 2) : T.graphDist v (v + T.step i) ≤ 1 :=
      (graphDist_le T (z := unitStep i) (by simp [Periods.step])).trans_eq (stepNorm_unit _)
    obtain ⟨i, rfl | rfl⟩ := h
    · exact forward _ _
    · rw [graphDist_symm]
      exact forward _ _
  refine ⟨Q, hPQ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, x, hxR, hyx⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨x, hRP hxR,
      (footprintBall_mem T).mpr (by rw [graphDist_symm]; exact hadj hyx)⟩
  · apply connected_biUnion_of_paths T P _ T.Adj (fun x _ => footprintBall_connected T x 1)
    · exact fun x y h => ⟨y, (footprintBall_mem T).mpr (hadj h),
        (footprintBall_mem T).mpr (by simp [graphDist_self])⟩
    · exact hpath
  · rw [Nat.mul_comm]
    exact Finset.card_biUnion_le_card_mul P _ 9
      (fun _ _ => LocSiteSums.graphBall_card T _ 1)

omit [Fintype G] in
theorem connected_union_family (T : Periods G) {V : Type} (S : Finset V)
    (Q : Finset G) (F : V → Finset G) (hQ : T.Connected Q)
    (hF : ∀ v ∈ S, T.Connected (F v))
    (hmeet : ∀ v ∈ S, ∃ x, x ∈ Q ∧ x ∈ F v) :
    T.Connected (Q ∪ S.biUnion F) := by
  induction S using Finset.induction_on with
  | empty => simpa using hQ
  | insert a S ha ih =>
      have hsub := Finset.subset_insert a S
      have hrest := ih (fun v hv => hF v (hsub hv)) (fun v hv => hmeet v (hsub hv))
      obtain ⟨x, hxQ, hxF⟩ := hmeet a (Finset.mem_insert_self _ _)
      rw [Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_comm Q (F a),
        Finset.union_assoc]
      exact connected_union_of_common T (hF a (Finset.mem_insert_self _ _)) hrest
        hxF (Finset.mem_union_left _ hxQ)

end SigmaModel.LocRegionDifference
