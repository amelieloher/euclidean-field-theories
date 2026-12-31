module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Loads.LoadSize
import SigmaModel.Proofs.Bg.Polymer.Count.Tour

/-!
# Geometry of the raw block graph (L1621–L1625)

An elementary matrix link projects to a short edge of the raw block graph.
The margin in the support makes the union of balls connected, and the graph
has quadratic degree and ball bounds.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open ObsLoads

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem mem_planeBall_iff (c x : Lattice) (r : ℝ) :
    x ∈ planeBall c r ↔ euclNorm (x - c) ≤ r := by
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hx => ⟨⟨?_, ?_⟩, hx⟩⟩
  all_goals
    intro i
    have h := (ObsTorus.coord_abs_le (x - c) i).trans (hx.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at h
    have hab := abs_le.mp h
    first
    | exact_mod_cast (show (c i : ℝ) - ⌈r⌉₊ ≤ x i by linarith [hab.1])
    | exact_mod_cast (show (x i : ℝ) ≤ c i + ⌈r⌉₊ by linarith [hab.2])

theorem projected_ball_mem {x y : G} {r : ℝ} (h : (T.graphDist x y : ℝ) ≤ r) :
    y ∈ (planeBall (T.lift x) r).image T.proj := by
  obtain ⟨a, ha, hlen⟩ := graphDist_witness T x y
  refine Finset.mem_image.mpr ⟨T.lift x + a, (mem_planeBall_iff _ _ _).mpr ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (euclNorm_le_stepNorm a).trans (by rwa [hlen])
  · rw [map_add, T.proj_lift, ha]
    abel

theorem projected_ball_distance {x y : G} {r : ℝ}
    (hy : y ∈ (planeBall (T.lift x) r).image T.proj) :
    (T.graphDist x y : ℝ) ≤ 2 * r := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  have hd := graphDist_le T (x := x) (y := T.proj a) (z := a - T.lift x)
    (by simp [T.proj_lift])
  have hstep : (stepNorm (a - T.lift x) : ℝ) ≤ 2 * euclNorm (a - T.lift x) := by
    simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    linarith [ObsTorus.coord_abs_le (a - T.lift x) 0, ObsTorus.coord_abs_le (a - T.lift x) 1]
  exact (Nat.cast_le.mpr hd).trans (hstep.trans
    (mul_le_mul_of_nonneg_left ((mem_planeBall_iff _ _ _).mp ha) (by norm_num)))

/-- The graph-distance ball, retaining a finite set of displacements. -/
noncomputable def graphBall (r : ℕ) (x : G) : Finset G :=
  ((Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ))).filter
    (fun a => stepNorm a ≤ r)).image (fun a => x + T.proj a)

theorem graphBall_mem {r : ℕ} {x y : G} : y ∈ graphBall T r x ↔ T.graphDist x y ≤ r := by
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (graphDist_le T (z := a) (by simp)).trans (Finset.mem_filter.mp ha).2
  · intro h
    obtain ⟨a, ha, hlen⟩ := graphDist_witness T x y
    have hstep : stepNorm a ≤ r := hlen ▸ h
    have hbox : a ∈ Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ)) := by
      rw [Finset.mem_Icc]
      change (∀ i, -(r : ℤ) ≤ a i) ∧ (∀ i, a i ≤ (r : ℤ))
      unfold stepNorm at hstep
      have hi (i : Fin 2) : (a i).natAbs ≤ r := by
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> omega
      exact ⟨fun i => by have := hi i; omega, fun i => by have := hi i; omega⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hbox, hstep⟩, ?_⟩
    rw [ha]
    abel

theorem graphBall_card (r : ℕ) (x : G) : (graphBall T r x).card ≤ (2 * r + 1) ^ 2 := by
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (card_lattice_box r).le)

/-- The finite-range graph for the walk links after projection to blocks. -/
def coarseGraph (r : ℕ) : SimpleGraph G where
  Adj x y := x ≠ y ∧ T.graphDist x y ≤ r
  symm := ⟨fun x y h => ⟨h.1.symm, (graphDist_symm T x y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance coarseGraph_locallyFinite (r : ℕ) : (coarseGraph T r).LocallyFinite :=
  fun x => ((graphBall T r x).finite_toSet.subset fun y hy => by
    change x ≠ y ∧ T.graphDist x y ≤ r at hy
    exact (graphBall_mem T).mpr hy.2).fintype

theorem coarseGraph_degree (r : ℕ) (x : G) :
    (coarseGraph T r).degree x ≤ (2 * r + 1) ^ 2 := by
  refine (Finset.card_le_card (s := (coarseGraph T r).neighborFinset x)
    (t := graphBall T r x) ?_).trans (graphBall_card T r x)
  intro y hy
  have hh := ((coarseGraph T r).mem_neighborFinset x y).mp hy
  exact (graphBall_mem T).mpr hh.2

/-- Widening by the Euclidean margin only changes the graph distance by a constant times M. -/
theorem wide_near (g : StepGrid) (M M' : ℕ) (hside : 1 ≤ g.side) (hM' : 1 ≤ M')
    (hM : M ≤ 2 * M') (P : Finset G) (y : G) (hy : y ∈ wide g T M 20 P) :
    ∃ x ∈ P, T.graphDist x y ≤ 100 * M' := by
  obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
  refine ⟨x, hx, ?_⟩
  have h := projected_ball_distance T hxy
  have hg : (1 : ℝ) ≤ g.side := by exact_mod_cast hside
  have hd : (20 * (M : ℝ)) / g.side ≤ 20 * M :=
    div_le_self (by positivity) hg
  have hM₀ : (M : ℝ) ≤ 2 * M' := by exact_mod_cast hM
  have hM₁ : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  exact_mod_cast (show (T.graphDist x y : ℝ) ≤ 100 * M' by linarith)

end SigmaModel.ResidualWalks
