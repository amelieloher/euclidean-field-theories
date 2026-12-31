module

public import SigmaModel.Proofs.Exp.LocalTerms.Geometry
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Statements.Exp.Scales

/-! # Widening connected supports and counting positions (L1590, L1596, L1648–L1652). -/

public section

namespace SigmaModel.ExpLocalTerms

open ObsLoads
open scoped Classical Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {g : StepGrid} {T : Periods G} {T' : Periods G'}

theorem blockOf_proj (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (x - T.lift (T.proj x)) = 0 := by simp [T.proj_lift]
  obtain ⟨Y, hY, he⟩ := (hc _).mp hp
  have hx : T.lift (T.proj x) + g.mat *ᵥ Y = x := by rw [← he]; abel
  unfold Periods.blockOf
  have hi := hg.index_add (T.lift (T.proj x)) Y
  rw [hx] at hi
  rw [hi, map_add, hY, add_zero]

theorem tip_dist (T : Periods G) (e : EdgeOf G) : T.graphDist e.1 (T.tip e) ≤ 1 := by
  apply (graphDist_le T (z := unitStep e.2) (by simp [Periods.tip, Periods.step])).trans
  rw [stepNorm_unit]

theorem parent_tip_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') (e : EdgeOf G) :
    T'.graphDist (T.blockOf g T' e.1) (T.blockOf g T' (T.tip e)) ≤ 1 := by
  have he : T.tip e = T.proj (T.lift e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step, T.proj_lift]
  rw [he, blockOf_proj hg hc, ← T.proj_lift e.1, blockOf_proj hg hc, T.proj_lift]
  exact (graphDist_le T' (z := g.index (T.lift e.1 + unitStep e.2) -
    g.index (T.lift e.1)) (by rw [map_sub])).trans (hg.neighbour _ _)

theorem parent_adj_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') {x y : G}
    (h : T.Adj x y) : T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) ≤ 1 := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact parent_tip_dist hg hc (x, i)
  · rw [graphDist_symm]
    exact parent_tip_dist hg hc (y, i)

theorem connected_wide_image {V : Type} (S : Finset V) (f : V → G') (rel : V → V → Prop)
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hnear : ∀ v w, rel v w → T'.graphDist (f v) (f w) ≤ 1)
    (hpath : ∀ v ∈ S, ∀ w ∈ S, Relation.ReflTransGen
      (fun v w => v ∈ S ∧ w ∈ S ∧ rel v w) v w) :
    T'.Connected (wide g T' M a (S.image f)) := by
  let r := a * M / g.side + 3
  let B (v : V) := (planeBall (T'.lift (f v)) r).image T'.proj
  have hr : 1 ≤ r := by dsimp [r]; linarith [show 0 ≤ a * M / g.side by positivity]
  have he : wide g T' M a (S.image f) = S.biUnion B := by
    ext y
    simp only [wide, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hy⟩
      exact ⟨v, hv, Finset.mem_image.mpr hy⟩
    · rintro ⟨v, hv, hy⟩
      exact ⟨f v, ⟨v, hv, rfl⟩, Finset.mem_image.mp hy⟩
  rw [he]
  apply LocRegionDifference.connected_biUnion_of_paths T' S B rel
    (fun v _ => projected_ball_connected T' _ _) _ hpath
  intro v w hvw
  exact ⟨f w, mem_ball_of_dist T' ((Nat.cast_le.mpr (hnear v w hvw)).trans
    (by simpa using hr)),
    mem_ball_of_dist T' (by rw [graphDist_self]; simpa using hr.trans' zero_le_one)⟩

theorem connected_wide_old (hg : g.IsLawful) (hc : T.IsCoarse g T') (P : Finset G)
    (hP : T.Connected P) (M : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    T'.Connected (wide g T' M a (blocksOf g T T' P)) := by
  apply connected_wide_image P (T.blockOf g T') T.Adj M a ha
    (fun _ _ h => parent_adj_dist hg hc h)
  intro x hx y hy
  have lift {z : G} (p : Relation.ReflTransGen (fun a b => b ∈ P ∧ T.Adj a b) x z) :
      z ∈ P ∧ Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ T.Adj a b) x z := by
    induction p with
    | refl => exact ⟨hx, .refl⟩
    | tail _ h ih => exact ⟨h.1, ih.2.tail ⟨ih.1, h.1, h.2⟩⟩
  exact (lift (hP x hx y hy)).2

theorem connected_wide_pair (x y : G') (hxy : T'.graphDist x y ≤ 1)
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    T'.Connected (wide g T' M a {x, y}) := by
  have he : wide g T' M a {x, y} =
      (planeBall (T'.lift x) (a * M / g.side + 3)).image T'.proj ∪
      (planeBall (T'.lift y) (a * M / g.side + 3)).image T'.proj := by
    simp [wide, Finset.biUnion_insert]
  rw [he]
  have hr : (1 : ℝ) ≤ a * M / g.side + 3 := by linarith [show 0 ≤ a * M / g.side by positivity]
  exact LocRegionDifference.connected_union_of_common T'
    (projected_ball_connected T' _ _) (projected_ball_connected T' _ _)
    (mem_ball_of_dist T' ((Nat.cast_le.mpr hxy).trans (by simpa using hr)))
    (mem_ball_of_dist T' (by rw [graphDist_self]; simpa using hr.trans' zero_le_one))

theorem wide_near (hg : g.IsLawful) {M M' : ℕ} (hM' : 1 ≤ M')
    (hMM' : M ≤ 2 * M') {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 50)
    {P : Finset G'} {y : G'} (hy : y ∈ wide g T' M a P) :
    ∃ x ∈ P, T'.graphDist x y ≤ 206 * M' := by
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
  refine ⟨x, hx, ?_⟩
  have h := ball_dist T' hy
  have hg' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hM : (M : ℝ) ≤ 2 * M' := by exact_mod_cast hMM'
  have hM'' : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  have hr : a * (M : ℝ) / g.side ≤ 100 * M' := by
    calc
      _ ≤ a * M := div_le_self (by positivity) hg'
      _ ≤ 50 * (2 * (M' : ℝ)) := mul_le_mul ha' hM (by positivity) (by norm_num)
      _ = _ := by ring
  exact_mod_cast (show (T'.graphDist x y : ℝ) ≤ 206 * M' by linarith)

noncomputable def graphBox (T : Periods G) (y : G) (r : ℕ) : Finset G :=
  (Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ))).image
    (fun z => y + T.proj z)

theorem mem_graphBox (T : Periods G) {x y : G} {r : ℕ} (h : T.graphDist y x ≤ r) :
    x ∈ graphBox T y r := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness T y x
  refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by rw [hz]; abel⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rw [← hn] at h
    unfold stepNorm at h
    have hd : (z i).natAbs ≤ r := by rcases hi with rfl | rfl <;> omega
    have hd' : |z i| ≤ (r : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact (abs_le.mp hd').1
  · intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rw [← hn] at h
    unfold stepNorm at h
    have hd : (z i).natAbs ≤ r := by rcases hi with rfl | rfl <;> omega
    have hd' : |z i| ≤ (r : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact (abs_le.mp hd').2

theorem graphBox_card (T : Periods G) (y : G) (r : ℕ) :
    (graphBox T y r).card ≤ (2 * r + 1) ^ 2 := by
  exact Finset.card_image_le.trans (card_lattice_box r).le

theorem fine_mem_sitesOf (hg : g.IsLawful) (hc : T.IsCoarse g T') {x : G} {P : Finset G'}
    (hx : T.blockOf g T' x ∈ P) : x ∈ sitesOf g T T' P := by
  let z := T.lift x
  let k := z - g.mat *ᵥ g.index z
  refine Finset.mem_biUnion.mpr ⟨_, hx, Finset.mem_image.mpr
    ⟨k, ObsEnergy.offset_mem hg z, ?_⟩⟩
  have h : T'.proj (T'.lift (T'.proj (g.index z)) - g.index z) = 0 := by
    simp [T'.proj_lift]
  have hp := (hc _).mpr ⟨_, h, rfl⟩
  simp only [Matrix.mulVec_sub, map_sub] at hp
  change T.proj (g.mat *ᵥ T'.lift (T'.proj (g.index z)) + k) = x
  rw [map_add, sub_eq_zero.mp hp, ← map_add]
  simp [k, z, T.proj_lift]

theorem sitesOf_card (P : Finset G') :
    (sitesOf g T T' P).card ≤ P.card * g.block.card := by
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)

end SigmaModel.ExpLocalTerms
