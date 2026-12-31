module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph
public import SigmaModel.Proofs.Obs.Loads.LoadProjection
public import SigmaModel.Proofs.Obs.Loads.Walk
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Loads of polynomial supports (L1642–L1646). The tour construction follows the
site-graph argument in this repository's SigmaModel/Proofs/Loc/Sparse/Probability.lean. -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical SimpleGraph ObsLoads LocSiteSums
open scoped Matrix

variable {G : Type} [AddCommGroup G] (T : Periods G)

private def siteGraph : SimpleGraph G where
  Adj x y := x ≠ y ∧ T.Adj x y
  symm := ⟨fun _ _ ⟨hne, i, hi⟩ => ⟨hne.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem induce_connected {E : Finset G} {x : G} (hx : x ∈ E)
    (hE : T.Connected E) : ((siteGraph T).induce (E : Set G)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  have h := hE x hx y hy
  revert hy
  induction h with
  | refl => intro; exact Reachable.refl _
  | @tail a z _ haz ih =>
    intro hz
    have ha : a ∈ E := by
      rename_i hxa
      cases hxa with
      | refl => exact hx
      | tail _ ha => exact ha.1
    apply (ih ha).trans
    by_cases he : a = z
    · subst z
      exact Reachable.refl _
    · exact Adj.reachable (G := (siteGraph T).induce (E : Set G)) ⟨he, haz.2⟩

private theorem graphDist_le_one {x y : G} (h : T.Adj x y) :
    T.graphDist x y ≤ 1 := by
  have forward (a : G) (i : Fin 2) : T.graphDist a (a + T.step i) ≤ 1 := by
    rw [← ObsLoads.stepNorm_unit i]
    exact ObsLoads.graphDist_le T (z := unitStep i) (by simp [Periods.step])
  obtain ⟨i, rfl | rfl⟩ := h
  · exact forward _ _
  · rw [ObsLoads.graphDist_symm]
    exact forward _ _

theorem fine_load {Q : Finset G} {x : G} (hx : x ∈ Q) (hc : T.Connected Q)
    (M : ℕ) (hM : 0 < M) : T.load M Q ≤ 1 + 2 * Q.card / M := by
  obtain ⟨p,hp,hs⟩ := Bg.SupportTour.proof (siteGraph T) Q x hx (induce_connected T hx hc)
  have hstep (j : ℕ) : T.graphDist (p.getVert j) (p.getVert (j+1)) ≤ 1 := by
    by_cases hj : j < p.length
    · exact graphDist_le_one T (p.adj_getVert_succ hj).2
    · simp [p.getVert_of_length_le (by omega : p.length ≤ j),
        p.getVert_of_length_le (by omega : p.length ≤ j+1), ObsLoads.graphDist_self]
  refine load_min (Nat.le_add_right 1 _) ⟨p.getVert,hstep,?_⟩
  intro y hy
  have hm : y ∈ p.support := List.mem_toFinset.mp (hs.symm ▸ hy)
  obtain ⟨j,hj,hj'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
  refine ⟨j, ?_, by simp [hj, ObsLoads.graphDist_self]⟩
  have hdiv := Nat.div_add_mod (2 * Q.card) M
  have hmod := Nat.mod_lt (2 * Q.card) hM
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem fine_load_real {Q : Finset G} {x : G} (hx : x ∈ Q) (hc : T.Connected Q)
    (M : ℕ) (hM : 0 < M) : (T.load M Q : ℝ) ≤ 1 + 2 * Q.card / M := by
  have h := fine_load T hx hc M hM
  have h' : (T.load M Q : ℝ) ≤ 1 + ((2 * Q.card / M : ℕ) : ℝ) := by exact_mod_cast h
  refine h'.trans (add_le_add_right ?_ _)
  apply (le_div_iff₀ (by exact_mod_cast hM : (0:ℝ) < M)).mpr
  exact_mod_cast Nat.div_mul_le_self (2 * Q.card) M

variable {G' : Type} [AddCommGroup G'] {T' : Periods G'} {g : StepGrid}

theorem blockOf_project (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by simp [T.proj_lift]
  obtain ⟨Y, hY, he⟩ := (hc _).mp hp
  change T'.proj (g.index (T.lift (T.proj x))) = _
  rw [show T.lift (T.proj x) = x + g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

theorem block_dist_le (hg : g.IsLawful) (hc : T.IsCoarse g T') (x y : G) :
    (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) ≤
      4 * (1 + (T.graphDist x y : ℝ) / g.side) := by
  obtain ⟨z,hz,hn⟩ := ObsLoads.graphDist_witness T x y
  let u := T.lift x
  have hu : T.proj u = x := T.proj_lift x
  have hv : T.proj (u + z) = y := by rw [map_add, hu, hz]; abel
  have hd := ObsLoads.graphDist_le T' (z := g.index (u + z) - g.index u) (by rw [map_sub])
  have hd' : (T'.graphDist (T'.proj (g.index u)) (T'.proj (g.index (u + z))) : ℝ) ≤
      stepNorm (g.index (u + z) - g.index u) := by exact_mod_cast hd
  rw [← blockOf_project T hg hc u, ← blockOf_project T hg hc (u + z), hu, hv] at hd'
  have hi := (IndexSpread.proof g hg (u + z) u).1
  rw [show u + z - u = z by abel] at hi
  exact hd'.trans (hi.trans (by gcongr; simpa only [hn] using euclNorm_le_stepNorm z))

theorem norm_le_two_eucl (z : Lattice) : (stepNorm z : ℝ) ≤ 2 * euclNorm z := by
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith [ObsTorus.coord_abs_le z 0, ObsTorus.coord_abs_le z 1]

theorem ball_mem_iff (c z : Lattice) (r : ℝ) :
    z ∈ planeBall c r ↔ euclNorm (z - c) ≤ r := by
  rw [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ?_⟩
  have hb (i : Fin 2) : c i - (⌈r⌉₊ : ℤ) ≤ z i ∧ z i ≤ c i + (⌈r⌉₊ : ℤ) := by
    have hi := (ObsTorus.coord_abs_le (z - c) i).trans (hz.trans (Nat.le_ceil r))
    change |((z i - c i : ℤ) : ℝ)| ≤ (⌈r⌉₊ : ℝ) at hi
    have hi' : |z i - c i| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast hi
    obtain ⟨hl,hu⟩ := abs_le.mp hi'
    constructor <;> omega
  exact ⟨⟨fun i => (hb i).1, fun i => (hb i).2⟩,hz⟩

theorem mem_wide_distance {M : ℕ} {t : ℝ} {P : Finset G'} {y : G'}
    (hy : y ∈ wide g T' M t P) :
    ∃ Y ∈ P, (T'.graphDist Y y : ℝ) ≤ 2 * (t * M / g.side + 3) := by
  obtain ⟨Y,hY,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨Y,hY,?_⟩
  have hd := ObsLoads.graphDist_le T' (x := Y) (y := T'.proj z)
    (z := z - T'.lift Y) (by simp [T'.proj_lift])
  exact (Nat.cast_le.mpr hd).trans ((norm_le_two_eucl _).trans
    (mul_le_mul_of_nonneg_left ((ball_mem_iff ..).mp hz) (by norm_num)))

theorem mem_wide_of_graphDist {M : ℕ} {t : ℝ} {P : Finset G'} {Y y : G'}
    (hY : Y ∈ P) (hy : (T'.graphDist Y y : ℝ) ≤ t * M / g.side + 3) :
    y ∈ wide g T' M t P := by
  obtain ⟨z,hz,hn⟩ := ObsLoads.graphDist_witness T' Y y
  refine Finset.mem_biUnion.mpr ⟨Y,hY,Finset.mem_image.mpr
    ⟨T'.lift Y + z, (ball_mem_iff ..).mpr ?_, ?_⟩⟩
  · rw [add_sub_cancel_left]
    exact (euclNorm_le_stepNorm z).trans (by rw [hn]; exact hy)
  · rw [map_add,T'.proj_lift,hz]
    abel

end SigmaModel.ExpPolynomialTerms
