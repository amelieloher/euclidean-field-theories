module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Obs.Loads.LoadProjection
public import SigmaModel.Proofs.Obs.Loads.Cover
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Obs.EdgeLift.Forms
public import SigmaModel.Proofs.Bg.Polymer.Count.Tour
public import SigmaModel.Proofs.Obs.Loads.LoadUnion
public import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# Geometry of kinetic tail paths (L1636–L1640)

Coordinate rectangles are joined along the root edge. Their boundary has length
linear in the total displacement.
-/

public section

namespace SigmaModel.ExpTail

open ObsLoads
open scoped Matrix

private theorem rect_mem (x y : Lattice) : x ∈ pathSites x y := by
  classical
  simp [pathSites, Finset.mem_Icc]

private theorem rect_end (x y : Lattice) : y ∈ pathSites x y := by
  classical
  simp [pathSites, Finset.mem_Icc]

private theorem segment_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (f : ℤ → A) (a b : ℤ)
    (h : ∀ k, min a b ≤ k → k < max a b → R (f k) (f (k + 1))) :
    ∀ k, min a b ≤ k → k ≤ max a b → Relation.ReflTransGen R (f a) (f k) := by
  have hforward (k : ℤ) (hk : min a b ≤ k) (ht : k ≤ max a b) :
      Relation.ReflTransGen R (f (min a b)) (f k) := by
    induction k, hk using Int.leInduction with
    | base => rfl
    | succ k hk ih =>
      exact (ih (by omega)).tail (h k hk (by omega))
  let := Relation.ReflTransGen.stdSymm (r := R)
  intro k hk ht
  exact (symm (hforward a (min_le_left ..) (le_max_left ..))).trans (hforward k hk ht)

private theorem rect_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (f : Lattice → A) (x y : Lattice)
    (h : ∀ z ∈ pathSites x y, ∀ μ, z + unitStep μ ∈ pathSites x y →
      R (f z) (f (z + unitStep μ))) :
    ∀ z ∈ pathSites x y, Relation.ReflTransGen R (f x) (f z) := by
  classical
  have horiz (v : ℤ) (hv : v = x 1 ∨ v = y 1) (k : ℤ)
      (hk : min (x 0) (y 0) ≤ k) (hk' : k ≤ max (x 0) (y 0)) :
      (![k,v] : Lattice) ∈ pathSites x y := by
    rw [pathSites, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact hk
      · change min (x 1) (y 1) ≤ v
        rcases hv with rfl | rfl <;> omega
    · intro i
      fin_cases i
      · exact hk'
      · change v ≤ max (x 1) (y 1)
        rcases hv with rfl | rfl <;> omega
    · exact Or.inr (Or.inr hv)
  have vert (v : ℤ) (hv : v = x 0 ∨ v = y 0) (k : ℤ)
      (hk : min (x 1) (y 1) ≤ k) (hk' : k ≤ max (x 1) (y 1)) :
      (![v,k] : Lattice) ∈ pathSites x y := by
    rw [pathSites, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · change min (x 0) (y 0) ≤ v
        rcases hv with rfl | rfl <;> omega
      · exact hk
    · intro i
      fin_cases i
      · change v ≤ max (x 0) (y 0)
        rcases hv with rfl | rfl <;> omega
      · exact hk'
    · rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr (Or.inl hv)
  have H v hv := segment_reach (fun k => f ![k,v]) (x 0) (y 0) (fun k hk ht => by
    have he : (![k,v] : Lattice) + unitStep 0 = ![k+1,v] := by
      ext i
      fin_cases i <;> simp [unitStep]
    exact he ▸ h _ (horiz v hv k hk (by omega)) 0
      (he.symm ▸ horiz v hv (k+1) (by omega) (by omega)))
  have V v hv := segment_reach (fun k => f ![v,k]) (x 1) (y 1) (fun k hk ht => by
    have he : (![v,k] : Lattice) + unitStep 1 = ![v,k+1] := by
      ext i
      fin_cases i <;> simp [unitStep]
    exact he ▸ h _ (vert v hv k hk (by omega)) 1
      (he.symm ▸ vert v hv (k+1) (by omega) (by omega)))
  have hx : (![x 0,x 1] : Lattice) = x := by ext i; fin_cases i <;> rfl
  intro z hz
  have hmem := Finset.mem_filter.mp hz
  have hbox := Finset.mem_Icc.mp hmem.1
  have hlo (i : Fin 2) : min (x i) (y i) ≤ z i := hbox.1 i
  have hhi (i : Fin 2) : z i ≤ max (x i) (y i) := hbox.2 i
  have hze : (![z 0,z 1] : Lattice) = z := by ext i; fin_cases i <;> rfl
  rw [← hze]
  rcases hmem.2 with hz0 | hz0 | hz1 | hz1
  · rw [hz0]
    simpa only [hx] using V (x 0) (Or.inl rfl) (z 1) (hlo 1) (hhi 1)
  · rw [hz0]
    exact (hx ▸ H (x 1) (Or.inl rfl) (y 0) (min_le_right ..) (le_max_right ..)).trans
      (V (y 0) (Or.inr rfl) (z 1) (hlo 1) (hhi 1))
  · rw [hz1]
    simpa only [hx] using H (x 1) (Or.inl rfl) (z 0) (hlo 0) (hhi 0)
  · rw [hz1]
    exact (hx ▸ V (x 0) (Or.inl rfl) (y 1) (min_le_right ..) (le_max_right ..)).trans
      (H (y 1) (Or.inr rfl) (z 0) (hlo 0) (hhi 0))

private theorem interval_card (a b : ℤ) :
    (Finset.Icc (min a b) (max a b)).card = (b-a).natAbs + 1 := by
  rw [Int.card_Icc]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    omega
  · rw [min_eq_right hba, max_eq_left hba]
    omega

private theorem rectangle_card (x y : Lattice) :
    (pathSites x y).card ≤ 2 * (stepNorm (y-x) + 2) := by
  classical
  let H (v : ℤ) := (Finset.Icc (min (x 0) (y 0)) (max (x 0) (y 0))).image
    (fun k => (![k,v] : Lattice))
  let V (v : ℤ) := (Finset.Icc (min (x 1) (y 1)) (max (x 1) (y 1))).image
    (fun k => (![v,k] : Lattice))
  have hsub : pathSites x y ⊆ H (x 1) ∪ H (y 1) ∪ (V (x 0) ∪ V (y 0)) := by
    intro z hz
    have ⟨hz, hb⟩ := Finset.mem_filter.mp hz
    have ⟨hl, hu⟩ := Finset.mem_Icc.mp hz
    have hH (v : ℤ) (he : z 1 = v) : z ∈ H v := by
      refine Finset.mem_image.mpr ⟨z 0, Finset.mem_Icc.mpr ⟨hl 0, hu 0⟩, ?_⟩
      ext i
      fin_cases i <;> simp [he]
    have hV (v : ℤ) (he : z 0 = v) : z ∈ V v := by
      refine Finset.mem_image.mpr ⟨z 1, Finset.mem_Icc.mpr ⟨hl 1, hu 1⟩, ?_⟩
      ext i
      fin_cases i <;> simp [he]
    simp only [Finset.mem_union]
    rcases hb with hb | hb | hb | hb
    · exact Or.inr (Or.inl (hV _ hb))
    · exact Or.inr (Or.inr (hV _ hb))
    · exact Or.inl (Or.inl (hH _ hb))
    · exact Or.inl (Or.inr (hH _ hb))
  have hH (v : ℤ) : (H v).card ≤ (y 0 - x 0).natAbs + 1 := by
    exact Finset.card_image_le.trans (le_of_eq (interval_card _ _))
  have hV (v : ℤ) : (V v).card ≤ (y 1 - x 1).natAbs + 1 := by
    exact Finset.card_image_le.trans (le_of_eq (interval_card _ _))
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_le (H (x 1)) (H (y 1))
  have h₂ := Finset.card_union_le (V (x 0)) (V (y 0))
  have ha := hH (x 1)
  have hb := hH (y 1)
  have hc := hV (x 0)
  have hd := hV (y 0)
  simp only [stepNorm, Pi.sub_apply]
  omega

private theorem bond_card (e f : EdgeOf Lattice) :
    (bondPathSites e f).card ≤ 8 * (stepNorm (f.1 - e.1) + 4) := by
  have h₁ : stepNorm (f.1 + unitStep f.2 - e.1) ≤ stepNorm (f.1-e.1) + 1 := by
    rw [show f.1 + unitStep f.2 - e.1 = (f.1-e.1) + unitStep f.2 by abel]
    simpa only [stepNorm_unit] using stepNorm_add_le (f.1-e.1) (unitStep f.2)
  have h₂ : stepNorm (f.1 - (e.1 + unitStep e.2)) ≤ stepNorm (f.1-e.1) + 1 := by
    rw [show f.1 - (e.1 + unitStep e.2) = (f.1-e.1) + -unitStep e.2 by abel]
    simpa only [stepNorm_neg, stepNorm_unit] using stepNorm_add_le (f.1-e.1) (-unitStep e.2)
  have h₃ : stepNorm (f.1 + unitStep f.2 - (e.1 + unitStep e.2)) ≤
      stepNorm (f.1-e.1) + 2 := by
    rw [show f.1+unitStep f.2-(e.1+unitStep e.2) =
      (f.1+unitStep f.2-e.1) + -unitStep e.2 by abel]
    have h := stepNorm_add_le (f.1+unitStep f.2-e.1) (-unitStep e.2)
    rw [stepNorm_neg, stepNorm_unit] at h
    omega
  unfold bondPathSites
  have h := Finset.card_union_le
    (pathSites e.1 f.1 ∪ pathSites e.1 (f.1 + unitStep f.2) ∪
      pathSites (e.1 + unitStep e.2) f.1)
    (pathSites (e.1 + unitStep e.2) (f.1 + unitStep f.2))
  have ha := Finset.card_union_le
    (pathSites e.1 f.1 ∪ pathSites e.1 (f.1 + unitStep f.2))
    (pathSites (e.1 + unitStep e.2) f.1)
  have hb := Finset.card_union_le (pathSites e.1 f.1) (pathSites e.1 (f.1 + unitStep f.2))
  have h₄ := rectangle_card e.1 f.1
  have h₅ := rectangle_card e.1 (f.1 + unitStep f.2)
  have h₆ := rectangle_card (e.1 + unitStep e.2) f.1
  have h₇ := rectangle_card (e.1 + unitStep e.2) (f.1 + unitStep f.2)
  omega

/-- The boundary cardinality controls the load of a pair of displacement paths. -/
theorem path_pair_card (e f₁ f₂ : EdgeOf Lattice) :
    (bondPathSites e f₁ ∪ bondPathSites e f₂).card ≤
      8 * (stepNorm (f₁.1-e.1) + stepNorm (f₂.1-e.1) + 8) := by
  have h := Finset.card_union_le (bondPathSites e f₁) (bondPathSites e f₂)
  have h₁ := bond_card e f₁
  have h₂ := bond_card e f₂
  omega

private theorem bond_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (F : Lattice → A) (e f : EdgeOf Lattice)
    (h : ∀ z ∈ bondPathSites e f, ∀ μ, z + unitStep μ ∈ bondPathSites e f →
      R (F z) (F (z + unitStep μ))) :
    ∀ z ∈ bondPathSites e f, Relation.ReflTransGen R (F e.1) (F z) := by
  classical
  let Q₁ := pathSites e.1 f.1
  let Q₂ := pathSites e.1 (f.1 + unitStep f.2)
  let Q₃ := pathSites (e.1 + unitStep e.2) f.1
  let Q₄ := pathSites (e.1 + unitStep e.2) (f.1 + unitStep f.2)
  have h₁ : Q₁ ⊆ bondPathSites e f := by
    intro z hz
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have h₂ : Q₂ ⊆ bondPathSites e f := by
    intro z hz
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have h₃ : Q₃ ⊆ bondPathSites e f := by
    intro z hz
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  have h₄ : Q₄ ⊆ bondPathSites e f := Finset.subset_union_right
  have he : Relation.ReflTransGen R (F e.1) (F (e.1 + unitStep e.2)) :=
    Relation.ReflTransGen.single (h _ (h₁ (rect_mem ..)) _ (h₃ (rect_mem ..)))
  intro z hz
  change z ∈ Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ at hz
  simp only [Finset.mem_union] at hz
  rcases hz with ((hz | hz) | hz) | hz
  · exact rect_reach F _ _ (fun a ha μ hb => h a (h₁ ha) μ (h₁ hb)) z hz
  · exact rect_reach F _ _ (fun a ha μ hb => h a (h₂ ha) μ (h₂ hb)) z hz
  · exact he.trans (rect_reach F _ _ (fun a ha μ hb => h a (h₃ ha) μ (h₃ hb)) z hz)
  · exact he.trans (rect_reach F _ _ (fun a ha μ hb => h a (h₄ ha) μ (h₄ hb)) z hz)

private theorem pair_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (F : Lattice → A) (e f₁ f₂ : EdgeOf Lattice)
    (h : ∀ z ∈ bondPathSites e f₁ ∪ bondPathSites e f₂, ∀ μ,
      z + unitStep μ ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ →
      R (F z) (F (z + unitStep μ))) :
    ∀ z ∈ bondPathSites e f₁ ∪ bondPathSites e f₂,
      Relation.ReflTransGen R (F e.1) (F z) := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact bond_reach F _ _ (fun a ha μ hb =>
      h a (Finset.mem_union_left _ ha) μ (Finset.mem_union_left _ hb)) z hz
  · exact bond_reach F _ _ (fun a ha μ hb =>
      h a (Finset.mem_union_right _ ha) μ (Finset.mem_union_right _ hb)) z hz

private theorem stepNorm_le_two_eucl (z : Lattice) : (stepNorm z : ℝ) ≤ 2 * euclNorm z := by
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith [ObsTorus.coord_abs_le z 0, ObsTorus.coord_abs_le z 1]

theorem block_project {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (g : StepGrid) (T : Periods G) (T' : Periods G') (hg : g.IsLawful)
    (hc : T.IsCoarse g T') (z : Lattice) :
    T.blockOf g T' (T.proj z) = T'.proj (g.index z) := by
  have hp : T.proj (z - T.lift (T.proj z)) = 0 := by rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨Y, hY, he⟩ := (hc _).mp hp
  have hx : T.lift (T.proj z) + g.mat *ᵥ Y = z := by rw [← he]; abel
  unfold Periods.blockOf
  have hi := hg.index_add (T.lift (T.proj z)) Y
  rw [hx] at hi
  rw [hi, map_add, hY, add_zero]

private theorem adj_of_stepNorm {G : Type} [AddCommGroup G] (T : Periods G)
    (x y : Lattice) (h : stepNorm (y-x) ≤ 1) :
    T.proj x = T.proj y ∨ T.Adj (T.proj x) (T.proj y) := by
  by_cases hz : stepNorm (y-x) = 0
  · left
    have he : y-x = 0 := by
      ext i
      unfold stepNorm at hz
      have h0 : (y-x) 0 = 0 := by omega
      have h1 : (y-x) 1 = 0 := by omega
      fin_cases i
      · exact h0
      · exact h1
    rw [sub_eq_zero.mp he]
  · right
    have hn : stepNorm (y-x) = 1 := by omega
    have hcases := (ObsEdgeLift.stepNorm_eq_one _).mp hn
    rcases hcases with he | he | he | he
    · refine ⟨0, Or.inl ?_⟩
      rw [Periods.step, ← map_add, show x + unitStep 0 = y by rw [← he]; abel]
    · refine ⟨0, Or.inr ?_⟩
      rw [Periods.step, ← map_add, show y + unitStep 0 = x by
        have hh := congrArg Neg.neg he
        rw [neg_sub, neg_neg] at hh
        rw [← hh]; abel]
    · refine ⟨1, Or.inl ?_⟩
      rw [Periods.step, ← map_add, show x + unitStep 1 = y by rw [← he]; abel]
    · refine ⟨1, Or.inr ?_⟩
      rw [Periods.step, ← map_add, show y + unitStep 1 = x by
        have hh := congrArg Neg.neg he
        rw [neg_sub, neg_neg] at hh
        rw [← hh]; abel]

open Classical in
private theorem project_connected {G : Type} [AddCommGroup G] (T : Periods G)
    (F : Lattice → G) (hF : ∀ z μ, F z = F (z+unitStep μ) ∨ T.Adj (F z) (F (z+unitStep μ)))
    (e f₁ f₂ : EdgeOf Lattice) :
    T.Connected ((bondPathSites e f₁ ∪ bondPathSites e f₂).image F) := by
  classical
  let Q := bondPathSites e f₁ ∪ bondPathSites e f₂
  let P := Q.image F
  let R : G → G → Prop := fun a b => a ∈ P ∧ b ∈ P ∧ (a = b ∨ T.Adj a b)
  let : Std.Symm R := ⟨fun a b ⟨ha, hb, hh⟩ => ⟨hb, ha, hh.elim
    (fun he => Or.inl he.symm) (fun ⟨μ, hμ⟩ => Or.inr ⟨μ, hμ.symm⟩)⟩⟩
  have hstep (z : Lattice) (hz : z ∈ Q) (μ : Fin 2) (hw : z + unitStep μ ∈ Q) :
      R (F z) (F (z+unitStep μ)) :=
    ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩, Finset.mem_image.mpr ⟨_,hw,rfl⟩, hF z μ⟩
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  have h : Relation.ReflTransGen R (F x) (F y) :=
    ((@Relation.ReflTransGen.stdSymm _ _ (inferInstance : Std.Symm R)).symm _ _
      (pair_reach F e f₁ f₂ hstep x hx)).trans (pair_reach F e f₁ f₂ hstep y hy)
  have convertReach (a b : G) (h : Relation.ReflTransGen R a b) :
      Relation.ReflTransGen (fun a b => b ∈ P ∧ T.Adj a b) a b := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b h hab ih =>
      rcases hab.2.2 with he | he
      · simpa only [← he] using ih
      · exact ih.tail ⟨hab.2.1,he⟩
  exact convertReach _ _ h

open Classical in
theorem coarse_path_connected {G : Type} [AddCommGroup G] (T : Periods G)
    (e f₁ f₂ : EdgeOf Lattice) :
    T.Connected ((bondPathSites e f₁ ∪ bondPathSites e f₂).image T.proj) :=
  project_connected T T.proj (fun z μ => adj_of_stepNorm T z (z+unitStep μ) (by
    rw [add_sub_cancel_left, stepNorm_unit])) e f₁ f₂

open Classical in
theorem fine_path_connected {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid)
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (e f₁ f₂ : EdgeOf Lattice) :
    T'.Connected (blocksOf g T T' ((bondPathSites e f₁ ∪ bondPathSites e f₂).image T.proj)) := by
  rw [blocksOf, Finset.image_image]
  apply project_connected
  intro z μ
  simp only [Function.comp_apply, block_project g T T' hg hc]
  exact adj_of_stepNorm T' _ _ (hg.neighbour z μ)

private def siteGraph {G : Type} [AddCommGroup G] (T : Periods G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ T.Adj x y
  symm := ⟨fun _ _ ⟨hne, i, h⟩ => ⟨hne.symm,i,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem induce_connected {G : Type} [AddCommGroup G] (T : Periods G)
    {P : Finset G} {x : G} (hx : x ∈ P) (hP : T.Connected P) :
    ((siteGraph T).induce (P : Set G)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x,hx⟩, ?_⟩
  rintro ⟨y,hy⟩
  have h := hP x hx y hy
  revert hy
  induction h with
  | refl => intro; exact SimpleGraph.Reachable.refl _
  | @tail a b h hab ih =>
    intro hb
    have ha : a ∈ P := by
      cases h with
      | refl => exact hx
      | tail _ ha => exact ha.1
    by_cases he : a = b
    · subst b
      exact ih ha
    · exact (ih ha).trans (SimpleGraph.Adj.reachable (G := (siteGraph T).induce (P : Set G))
        ⟨he,hab.2⟩)

private theorem neighbour_dist {G : Type} [AddCommGroup G] (T : Periods G)
    {x y : G} (h : T.Adj x y) : T.graphDist x y ≤ 1 := by
  have forward (a : G) (i : Fin 2) : T.graphDist a (a + T.step i) ≤ 1 := by
    rw [← stepNorm_unit i]
    exact graphDist_le T (z := unitStep i) (by simp [Periods.step])
  obtain ⟨i,rfl | rfl⟩ := h
  · exact forward _ _
  · rw [graphDist_symm]
    exact forward _ _

private theorem wide_near {G : Type} [AddCommGroup G] (T : Periods G) (g : StepGrid)
    {M M' : ℕ} (hM : M ≤ 2*M') (hM' : 1 ≤ M') (hg : 0 < g.side)
    {P : Finset G} {y : G} (hy : y ∈ wide g T M 20 P) :
    ∃ x ∈ P, T.graphDist x y ≤ 86 * M' := by
  classical
  obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  have hdist := (Finset.mem_filter.mp hz).2
  have hd := graphDist_le T (x := x) (y := T.proj z) (z := z - T.lift x)
    (by simp [T.proj_lift])
  have hc : (T.graphDist x (T.proj z) : ℝ) ≤ 2*(20*M/g.side+3) :=
    (Nat.cast_le.mpr hd).trans ((stepNorm_le_two_eucl _).trans (by linarith))
  have hg' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg
  have hM₁ : (M : ℝ) ≤ 2*M' := by exact_mod_cast hM
  have hM₂ : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  have hdiv : 20*(M:ℝ)/g.side ≤ 20*M :=
    div_le_self (by positivity) hg'
  exact ⟨x,hx,by exact_mod_cast (show (T.graphDist x (T.proj z) : ℝ) ≤ 86*M' by linarith)⟩

theorem wide_load {G : Type} [AddCommGroup G] (T : Periods G)
    (g : StepGrid) {M M' : ℕ} (hM : M ≤ 2*M') (hM' : 1 ≤ M') (hg : 0 < g.side)
    (P : Finset G) (hne : P.Nonempty) (hP : T.Connected P) :
    (T.load M' (wide g T M 20 P) : ℝ) ≤
      (meshCost 87 + 87 + 1 : ℕ) * (1 + 2 * (P.card : ℝ) / M') := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,hp,hs⟩ := Bg.SupportTour.proof (siteGraph T) P x hx (induce_connected T hx hP)
  have hstep (j : ℕ) : T.graphDist (p.getVert j) (p.getVert (j+1)) ≤ 1 := by
    by_cases hj : j < p.length
    · exact neighbour_dist T (p.adj_getVert_succ hj).2
    · simp [p.getVert_of_length_le (by omega : p.length ≤ j),
        p.getVert_of_length_le (by omega : p.length ≤ j+1), graphDist_self]
  let c (i : ℕ) := p.getVert (M' * i)
  have hc (i : ℕ) : T.graphDist (c i) (c (i+1)) ≤ 87*M' := by
    have h := graphDist_along T hstep (M'*i) M'
    simp only [one_mul, ← Nat.mul_succ] at h
    exact h.trans (by omega)
  have hu (y : G) (hy : y ∈ wide g T M 20 P) :
      ∃ i ≤ p.length/M', T.graphDist (c i) y ≤ 87*M' := by
    obtain ⟨a,ha,hdy⟩ := wide_near T g hM hM' hg hy
    have hm : a ∈ p.support := List.mem_toFinset.mp (hs.symm ▸ ha)
    obtain ⟨j,hj,hj'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
    have hmod := Nat.mod_lt j hM'
    have hdiv := Nat.div_add_mod j M'
    have hle : M'*(j/M') ≤ j := by omega
    have h := graphDist_along_le T hstep hle
    rw [one_mul] at h
    refine ⟨j/M', Nat.div_le_div_right hj', ?_⟩
    rw [← hj] at hdy
    exact (graphDist_triangle T _ a _).trans (by rw [← hj]; dsimp [c]; omega)
  have hl := load_le_of_centres T 87 M' hM' _ c (p.length/M') hc hu
  have hdiv : ((p.length/M' : ℕ) : ℝ) ≤ (2*(P.card:ℝ))/M' := by
    apply (le_div_iff₀ (by exact_mod_cast hM' : (0:ℝ) < M')).mpr
    exact_mod_cast (Nat.div_mul_le_self p.length M').trans (by omega : p.length ≤ 2*P.card)
  have hh : (T.load M' (wide g T M 20 P) : ℝ) ≤
      ((meshCost 87 + 87 + 1 : ℕ) : ℝ) * ((p.length/M' : ℕ) + 1) := by
    exact_mod_cast hl
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

private theorem ball_mem {c z : Lattice} {r : ℝ} :
    z ∈ planeBall c r ↔ euclNorm (z-c) ≤ r := by
  classical
  rw [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_,?_⟩,h⟩⟩
  all_goals
    intro i
    have hi := (ObsTorus.coord_abs_le (z-c) i).trans (h.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at hi
    rw [abs_le] at hi
    first
    | exact_mod_cast (show (c i:ℝ) - ⌈r⌉₊ ≤ z i by linarith [hi.1])
    | exact_mod_cast (show (z i:ℝ) ≤ c i + ⌈r⌉₊ by linarith [hi.2])

open Classical in
private theorem ball_connected {G : Type} [AddCommGroup G] (T : Periods G)
    (c : Lattice) (r : ℝ) :
    T.Connected ((planeBall c r).image T.proj) := by
  classical
  let P := (planeBall c r).image T.proj
  let R : G → G → Prop := fun a b => a ∈ P ∧ b ∈ P ∧ T.Adj a b
  let : Std.Symm R := ⟨fun _ _ ⟨ha,hb,i,h⟩ => ⟨hb,ha,i,h.symm⟩⟩
  have reach (z : Lattice) (hz : z ∈ planeBall c r) :
      Relation.ReflTransGen R (T.proj c) (T.proj z) := by
    generalize hk : stepNorm (z-c) = k
    induction k using Nat.strong_induction_on generalizing z with
    | h k ih =>
      by_cases he : z = c
      · rw [he]
      have hne : ∃ i, z i ≠ c i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i,hi⟩ := hne
      let d : ℤ := if z i < c i then 1 else -1
      let w := z + Pi.single i d
      have hlt : |w i-c i| < |z i-c i| := by
        simp only [w, Pi.add_apply, Pi.single_eq_same, d]
        split <;> rename_i ht
        · rw [abs_of_nonpos (by omega : z i + 1 - c i ≤ 0),
            abs_of_neg (by omega : z i - c i < 0)]
          omega
        · rw [abs_of_nonneg (by omega : z i + -1 - c i ≥ 0),
            abs_of_pos (by omega : z i - c i > 0)]
          omega
      have hle (j : Fin 2) : |(w-c) j| ≤ |(z-c) j| := by
        by_cases hj : j = i
        · subst j
          exact hlt.le
        · simp [w,hj]
      have hw : w ∈ planeBall c r := ball_mem.mpr
        ((ObsTorus.euclNorm_mono hle).trans (ball_mem.mp hz))
      have hlt' : ((w-c) i).natAbs < ((z-c) i).natAbs := by
        rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
        exact hlt
      have hle' (j : Fin 2) : ((w-c) j).natAbs ≤ ((z-c) j).natAbs := by
        rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
        exact hle j
      have hnorm : stepNorm (w-c) < stepNorm (z-c) := by
        unfold stepNorm
        have h : i = 0 ∨ i = 1 := by omega
        rcases h with rfl | rfl <;> have := hle' 0 <;> have := hle' 1 <;> omega
      apply (ih _ (hk ▸ hnorm) w hw rfl).tail
      refine ⟨Finset.mem_image.mpr ⟨w,hw,rfl⟩, Finset.mem_image.mpr ⟨z,hz,rfl⟩,i,?_⟩
      have hstep : Pi.single i d = unitStep i ∨ Pi.single i d = -unitStep i := by
        dsimp [d]
        split
        · exact Or.inl rfl
        · right
          ext j
          by_cases hj : j=i <;> simp [unitStep,hj]
      rcases hstep with h | h
      · exact Or.inr (by simp [w,h,Periods.step])
      · exact Or.inl (by simp [w,h,Periods.step])
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact Relation.ReflTransGen.mono (r := R) (fun _ _ h => h.2) _ _
    (((@Relation.ReflTransGen.stdSymm _ _ (inferInstance : Std.Symm R)).symm _ _
      (reach x hx)).trans (reach y hy))

theorem wide_connected {G : Type} [AddCommGroup G] (T : Periods G) (g : StepGrid)
    (M : ℕ) (P : Finset G) (hP : T.Connected P) :
    T.Connected (wide g T M 20 P) := by
  classical
  let r : ℝ := 20*M/g.side+3
  let B (x : G) := (planeBall (T.lift x) r).image T.proj
  let Q := wide g T M 20 P
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcentre (x : G) : x ∈ B x :=
    Finset.mem_image.mpr ⟨T.lift x,ball_mem.mpr (by simp [euclNorm,hr]), T.proj_lift x⟩
  have hsub (x : G) (hx : x ∈ P) : B x ⊆ Q := fun y hy =>
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have hPsub : P ⊆ Q := fun x hx => hsub x hx (hcentre x)
  have hball (x : G) (hx : x ∈ P) (a b : G) (ha : a ∈ B x) (hb : b ∈ B x) :
      Relation.ReflTransGen (fun a b => b ∈ Q ∧ T.Adj a b) a b :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hsub x hx h.1,h.2⟩) _ _
      (ball_connected T (T.lift x) r a ha b hb)
  intro a ha b hb
  obtain ⟨x,hx,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨y,hy,hb⟩ := Finset.mem_biUnion.mp hb
  exact (hball x hx a x ha (hcentre x)).trans
    ((Relation.ReflTransGen.mono (fun _ _ h => ⟨hPsub h.1,h.2⟩) _ _ (hP x hx y hy)).trans
      (hball y hy y b (hcentre y) hb))

open Classical in
theorem wide_base_mem {G : Type} [AddCommGroup G] (T : Periods G) (g : StepGrid)
    (M : ℕ) (P : Finset G) {x : G} (hx : x ∈ P) : x ∈ wide g T M 20 P := by
  refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨T.lift x,?_,T.proj_lift x⟩⟩
  apply ball_mem.mpr
  rw [sub_self]
  simp only [euclNorm, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, Real.sqrt_zero]
  positivity

open Classical in
/-- A finite integer box contains every site within the indicated graph distance. -/
noncomputable def graphBox {G : Type} [AddCommGroup G] (T : Periods G) (y : G) (r : ℕ) :
    Finset G :=
  (Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ))).image
    (fun z => y + T.proj z)

open Classical in
theorem graphBox_card {G : Type} [AddCommGroup G] (T : Periods G) (y : G) (r : ℕ) :
    (graphBox T y r).card ≤ (2*r+1)^2 := by
  unfold graphBox
  exact Finset.card_image_le.trans (le_of_eq (ObsLoads.card_lattice_box r))

open Classical in
theorem mem_graphBox {G : Type} [AddCommGroup G] (T : Periods G) (y x : G) (r : ℕ)
    (h : T.graphDist y x ≤ r) : x ∈ graphBox T y r := by
  obtain ⟨z,hz,hn⟩ := graphDist_witness T y x
  refine Finset.mem_image.mpr ⟨z,?_, by rw [hz]; abel⟩
  rw [Finset.mem_Icc]
  have hstep : stepNorm z ≤ r := hn ▸ h
  have hc (i : Fin 2) : (z i).natAbs ≤ r := by
    unfold stepNorm at hstep
    have h0 : (z 0).natAbs ≤ r := by omega
    have h1 : (z 1).natAbs ≤ r := by omega
    fin_cases i
    · exact h0
    · exact h1
  constructor
  · intro i
    have := hc i
    change -(r:ℤ) ≤ z i
    omega
  · intro i
    have := hc i
    change z i ≤ (r:ℤ)
    omega

theorem pair_endpoints (e f₁ f₂ : EdgeOf Lattice) :
    e.1 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    e.1 + unitStep e.2 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₁.1 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₁.1 + unitStep f₁.2 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₂.1 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ ∧
    f₂.1 + unitStep f₂.2 ∈ bondPathSites e f₁ ∪ bondPathSites e f₂ := by
  have h (f : EdgeOf Lattice) :
      e.1 ∈ bondPathSites e f ∧ e.1 + unitStep e.2 ∈ bondPathSites e f ∧
        f.1 ∈ bondPathSites e f ∧ f.1 + unitStep f.2 ∈ bondPathSites e f := by
    unfold bondPathSites
    refine ⟨?_,?_,?_,?_⟩
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (rect_mem ..)))
    · exact Finset.mem_union_right _ (rect_mem ..)
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (rect_end ..)))
    · exact Finset.mem_union_right _ (rect_end ..)
  exact ⟨Finset.mem_union_left _ (h f₁).1, Finset.mem_union_left _ (h f₁).2.1,
    Finset.mem_union_left _ (h f₁).2.2.1, Finset.mem_union_left _ (h f₁).2.2.2,
    Finset.mem_union_right _ (h f₂).2.2.1, Finset.mem_union_right _ (h f₂).2.2.2⟩

end SigmaModel.ExpTail
