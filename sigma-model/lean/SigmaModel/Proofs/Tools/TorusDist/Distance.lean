module

public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Loc.SiteSums.Geometry
public import SigmaModel.Defs.Lift.Chords

/-!
Distance inequalities for arbitrary lattice quotients and their parent grids
(L1165–L1188, L3986, L4044–L4048).
Use these with the shortest-lift lemmas in `ObsTorus` and `ObsLoads`;
the square symmetry and polynomial weight bounds apply on the plane.
-/

public section

namespace SigmaModel.Tools

variable {G : Type} [AddCommGroup G]

/-- The shortest Euclidean displacement satisfies the triangle inequality. -/
theorem dist_triangle (T : Periods G) (x y z : G) :
    T.dist x z ≤ T.dist x y + T.dist y z := by
  obtain ⟨u, hu, hu'⟩ := ObsTorus.exists_shortest T x y
  obtain ⟨v, hv, hv'⟩ := ObsTorus.exists_shortest T y z
  rw [← hu', ← hv']
  exact (ObsTorus.dist_le T (z := u + v) (by rw [map_add, hu, hv]; abel)).trans
    (ObsTorus.euclNorm_add_le _ _)

/-- Graph distance satisfies the triangle inequality. -/
theorem graphDist_triangle (T : Periods G) (x y z : G) :
    T.graphDist x z ≤ T.graphDist x y + T.graphDist y z :=
  ObsLoads.graphDist_triangle T x y z

/-- Translation preserves Euclidean quotient distances. -/
theorem dist_translate (T : Periods G) (x y a : G) :
    T.dist (x + a) (y + a) = T.dist x y := by
  change (fun d : G => ⨅ z : {z : Lattice // T.proj z = d}, euclNorm z)
    (y + a - (x + a)) = _
  rw [add_sub_add_right_eq_sub]
  rfl

/-- Translation preserves graph quotient distances. -/
theorem graphDist_translate (T : Periods G) (x y a : G) :
    T.graphDist (x + a) (y + a) = T.graphDist x y := by
  simp only [Periods.graphDist, add_sub_add_right_eq_sub]

/-- Euclidean distance is bounded by graph distance. -/
theorem dist_le_graphDist (T : Periods G) (x y : G) :
    T.dist x y ≤ (T.graphDist x y : ℝ) := by
  obtain ⟨z, hz, hd⟩ := ObsLoads.graphDist_witness T x y
  rw [← hd]
  exact (ObsTorus.dist_le T hz).trans (ObsLoads.euclNorm_le_stepNorm z)

/-- The graph ball fits inside a square of side twice the radius plus one. -/
theorem graphBall_card_le [Fintype G] (T : Periods G) (x : G) (r : ℕ) :
    (open Classical in
      (Finset.univ.filter fun y => T.graphDist x y ≤ r).card) ≤ (2 * r + 1) ^ 2 :=
  LocSiteSums.graphBall_card T x r

/-- A positive coordinate step has graph distance at most one. -/
theorem graphDist_step_le (T : Periods G) (x : G) (μ : Fin 2) :
    T.graphDist x (x + T.step μ) ≤ 1 := by
  rw [← ObsLoads.stepNorm_unit μ]
  exact ObsLoads.graphDist_le T (by simp [Periods.step])

/-- The square symmetries preserve graph length on the plane. -/
theorem stepNorm_sqMap (g : Bool × Bool × Bool) (v : Site 0 0) :
    stepNorm (toLattice (sqMap g v)) = stepNorm (toLattice v) := by
  have hn (x : ZMod 0) : Int.natAbs (-x) = Int.natAbs x :=
    Int.natAbs_neg (x : ℤ)
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, stepNorm, toLattice, coordInt, hn, Nat.add_comm]

/-- Euclidean quotient distance is nonnegative. -/
theorem dist_nonneg (T : Periods G) (x y : G) : 0 ≤ T.dist x y := by
  obtain ⟨z, _, hz⟩ := ObsTorus.exists_shortest T x y
  exact hz ▸ ObsTorus.euclNorm_nonneg z

/-- Euclidean quotient distance is symmetric. -/
theorem dist_symm (T : Periods G) (x y : G) : T.dist x y = T.dist y x := by
  have h (u v : G) : T.dist u v ≤ T.dist v u := by
    obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest T v u
    rw [← he, ← ObsTorus.euclNorm_neg z]
    exact ObsTorus.dist_le T (by rw [map_neg, hz, neg_sub])
  exact le_antisymm (h x y) (h y x)

/-- Graph distance is at most twice Euclidean distance. -/
theorem graphDist_le_two_dist (T : Periods G) (x y : G) :
    (T.graphDist x y : ℝ) ≤ 2 * T.dist x y := by
  obtain ⟨z, hz, hd⟩ := ObsTorus.exists_shortest T x y
  rw [← hd]
  refine (Nat.cast_le.mpr (ObsLoads.graphDist_le T hz)).trans ?_
  have hc (i : Fin 2) : |(z i : ℝ)| ≤ euclNorm z := by
    apply (sq_le_sq₀ (abs_nonneg _) (ObsTorus.euclNorm_nonneg _)).mp
    rw [sq_abs, euclNorm, Real.sq_sqrt (by positivity)]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith [hc 0, hc 1]

open scoped Matrix in
private theorem centre_shift (g : StepGrid) (x Y Z : Lattice) :
    g.centreDist (x + g.mat *ᵥ Z) (Y + Z) = g.centreDist x Y := by
  unfold StepGrid.centreDist StepGrid.centre
  simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]
  congr 1
  ring

private theorem centre_add (g : StepGrid) (x r Y : Lattice) :
    g.centreDist (x + r) Y ≤ g.centreDist x Y + euclNorm r := by
  have h (z : Lattice) : g.centreDist z Y =
      ‖(⟨z 0 - g.centre Y 0, z 1 - g.centre Y 1⟩ : ℂ)‖ := by
    rw [StepGrid.centreDist, Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  rw [h, h, ObsTorus.euclNorm_eq_complex]
  convert norm_add_le (⟨x 0 - g.centre Y 0, x 1 - g.centre Y 1⟩ : ℂ)
    (⟨(r 0 : ℝ), r 1⟩ : ℂ) using 2
  apply Complex.ext <;> simp <;> ring

open scoped Matrix in
/-- Moving the fine anchor costs at most its fine Euclidean quotient distance. -/
theorem parentDist_triangle (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    (x y : X.Grp i) (Y : X.Grp (i + 1)) :
    X.liftParentDist g i x Y ≤ (X.per i).dist x y + X.liftParentDist g i y Y := by
  let T := X.per i
  let U := X.per (i + 1)
  obtain ⟨r, hr, hd⟩ := ObsTorus.exists_shortest T y x
  have hp : T.proj (T.lift x - (T.lift y + r)) = 0 := by
    rw [map_sub, map_add, T.proj_lift, T.proj_lift, hr]
    abel
  obtain ⟨z, hz, he⟩ := (hT _).mp hp
  have he' : T.lift x = T.lift y + r + g.mat *ᵥ z := by
    rw [← he]
    abel
  let S := {v : Lattice // U.proj v = Y}
  let _ : Nonempty S := ⟨⟨U.lift Y, U.proj_lift Y⟩⟩
  have hb (a : X.Grp i) :
      BddBelow (Set.range (fun v : S => g.centreDist (T.lift a) v)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩
  change X.liftParentDist g i x Y ≤ T.dist x y + X.liftParentDist g i y Y
  rw [dist_symm T x y, ← hd]
  apply sub_le_iff_le_add'.mp
  change X.liftParentDist g i x Y - euclNorm r ≤
    ⨅ v : S, g.centreDist (T.lift y) v
  apply le_ciInf
  intro v
  have hv : U.proj (v.val + z) = Y := by rw [map_add, v.property, hz, add_zero]
  have hle := ciInf_le (hb x) (⟨v.val + z, hv⟩ : S)
  change X.liftParentDist g i x Y ≤ g.centreDist (T.lift x) (v.val + z) at hle
  rw [he', centre_shift] at hle
  linarith [centre_add g (T.lift y) r v.val]

/-- Parent distance is nonnegative for every grid. -/
theorem parentDist_nonneg (X : TorusChain) (g : StepGrid) (i : ℕ)
    (x : X.Grp i) (Y : X.Grp (i + 1)) : 0 ≤ X.liftParentDist g i x Y := by
  let _ : Nonempty {z : Lattice // (X.per (i + 1)).proj z = Y} :=
    ⟨⟨(X.per (i + 1)).lift Y, (X.per (i + 1)).proj_lift Y⟩⟩
  apply le_ciInf
  intro z
  exact Real.sqrt_nonneg _

/-- Any representative of the parent gives an upper bound on parent distance. -/
theorem parentDist_le (X : TorusChain) (g : StepGrid) (i : ℕ)
    (x : X.Grp i) (Y : X.Grp (i + 1)) (z : Lattice)
    (hz : (X.per (i + 1)).proj z = Y) :
    X.liftParentDist g i x Y ≤ g.centreDist ((X.per i).lift x) z :=
  ciInf_le (f := fun z : {z : Lattice // (X.per (i + 1)).proj z = Y} =>
    g.centreDist ((X.per i).lift x) z)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨z, hz⟩

/-- Adjacent sites have graph distance at most one, including collapsed quotient edges. -/
theorem graphDist_adj_le (T : Periods G) {x y : G} (h : T.Adj x y) :
    T.graphDist x y ≤ 1 := by
  obtain ⟨i, h | h⟩ := h
  · rw [h]
    exact graphDist_step_le T _ _
  · rw [ObsLoads.graphDist_symm, h]
    exact graphDist_step_le T _ _

open scoped Matrix in
/-- Parent distance is bounded by the centre distance of any pair of representatives. -/
theorem parentDist_le_of_proj (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hT : (X.per i).IsCoarse g (X.per (i + 1))) (x Y : Lattice) :
    X.liftParentDist g i ((X.per i).proj x) ((X.per (i + 1)).proj Y) ≤
      g.centreDist x Y := by
  let T := X.per i
  let U := X.per (i + 1)
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by
    rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨z, hz, he⟩ := (hT _).mp hp
  have he' : T.lift (T.proj x) = x + g.mat *ᵥ z := by rw [← he]; abel
  have hY : U.proj (Y + z) = U.proj Y := by rw [map_add, hz, add_zero]
  refine (parentDist_le X g i (T.proj x) (U.proj Y) (Y + z) hY).trans_eq ?_
  change g.centreDist (T.lift (T.proj x)) (Y + z) = _
  rw [he', centre_shift]

open scoped Matrix in
/-- Translating both a fine site and its parent by a coarse displacement preserves distance. -/
theorem parentDist_translate (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    (x : X.Grp i) (Y : X.Grp (i + 1)) (a : Lattice) :
    X.liftParentDist g i (x + (X.per i).proj (g.mat *ᵥ a))
      (Y + (X.per (i + 1)).proj a) = X.liftParentDist g i x Y := by
  let T := X.per i
  let U := X.per (i + 1)
  have h (x : X.Grp i) (Y : X.Grp (i + 1)) (a : Lattice) :
      X.liftParentDist g i (x + T.proj (g.mat *ᵥ a)) (Y + U.proj a) ≤
        X.liftParentDist g i x Y := by
    let _ : Nonempty {v : Lattice // U.proj v = Y} := ⟨⟨U.lift Y, U.proj_lift Y⟩⟩
    apply le_ciInf
    intro v
    have hh := parentDist_le_of_proj X g i hT (T.lift x + g.mat *ᵥ a) (v.val + a)
    rw [centre_shift, map_add, T.proj_lift, map_add, v.property] at hh
    exact hh
  refine le_antisymm (h x Y a) ?_
  have hh := h (x + T.proj (g.mat *ᵥ a)) (Y + U.proj a) (-a)
  simpa only [Matrix.mulVec_neg, map_neg, add_neg_cancel_right] using hh

end SigmaModel.Tools

