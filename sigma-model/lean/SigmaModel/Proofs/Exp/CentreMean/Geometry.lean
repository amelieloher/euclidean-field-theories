module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Obs.TorusStep.ParentSpread
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import Mathlib.Tactic.NormNum.RealSqrt
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Local geometry for CentreMean (L1244–L1247, L1324–L1328, L1361)
-/

public section

namespace SigmaModel.ExpCentreMean

open ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A displacement of doubled fine coordinates with an explicit period representative. -/
@[expose] def PlaceWithin (T : Periods G) (r : ℝ) (a b : Lattice) : Prop :=
  ∃ p, T.proj p = 0 ∧ euclNorm (a - b + 2 • p) / 2 ≤ r

theorem PlaceWithin.symm {T : Periods G} {r : ℝ} {a b : Lattice} :
    PlaceWithin T r a b → PlaceWithin T r b a := by
  rintro ⟨p, hp, h⟩
  refine ⟨-p, by simp [hp], ?_⟩
  rw [show b - a + 2 • -p = -(a - b + 2 • p) by simp only [two_nsmul]; abel, euclNorm_neg]
  exact h

theorem PlaceWithin.trans {T : Periods G} {r s : ℝ} {a b c : Lattice}
    (hab : PlaceWithin T r a b) (hbc : PlaceWithin T s b c) : PlaceWithin T (r + s) a c := by
  obtain ⟨p, hp, h₁⟩ := hab
  obtain ⟨q, hq, h₂⟩ := hbc
  refine ⟨p + q, by simp [hp, hq], ?_⟩
  rw [show a - c + 2 • (p + q) = (a - b + 2 • p) + (b - c + 2 • q) by
    rw [nsmul_add]; abel]
  linarith [euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q)]

theorem PlaceWithin.mono {T : Periods G} {r s : ℝ} {a b : Lattice}
    (h : PlaceWithin T r a b) (hrs : r ≤ s) : PlaceWithin T s a b := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, h.trans hrs⟩

theorem PlaceWithin.of_plane {T : Periods G} {r : ℝ} {a b : Lattice}
    (h : placeDist a b ≤ r) : PlaceWithin T r a b :=
  ⟨0, map_zero _, by simpa [placeDist] using h⟩

theorem PlaceWithin.shift {T : Periods G} {r : ℝ} {a b p q : Lattice}
    (h : PlaceWithin T r a b) (hp : T.proj p = 0) (hq : T.proj q = 0) :
    PlaceWithin T r (a + 2 • p) (b + 2 • q) := by
  obtain ⟨j, hj, hd⟩ := h
  refine ⟨j + q - p, by simp [hp, hq, hj], ?_⟩
  rw [show a + 2 • p - (b + 2 • q) + 2 • (j + q - p) = a - b + 2 • j by
    rw [nsmul_sub, nsmul_add]; abel]
  exact hd

theorem PlaceWithin.dist_le {T : Periods G} {r : ℝ} {a b : Lattice}
    (h : PlaceWithin T r a b) : T.placeDist a b ≤ r := by
  obtain ⟨p, hp, hd⟩ := h
  refine (ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2) ?_ ⟨p, hp⟩).trans hd
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact div_nonneg (euclNorm_nonneg _) (by norm_num)

private theorem norm_two (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ x y : ℝ, (x + x) ^ 2 + (y + y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private theorem euclNorm_sq_integer (z : Lattice) :
    euclNorm z = √(((z 0).natAbs ^ 2 + (z 1).natAbs ^ 2 : ℕ) : ℝ) := by
  simp [euclNorm, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem PlaceWithin.of_dist_le {T : Periods G} {r : ℝ} {a b : Lattice}
    (h : T.placeDist a b ≤ r) : PlaceWithin T r a b := by
  classical
  let I := {z : Lattice // T.proj z = 0}
  let _ : Nonempty I := ⟨⟨0, map_zero _⟩⟩
  let f (z : I) := ((a - b + 2 • z.val) 0).natAbs ^ 2 +
    ((a - b + 2 • z.val) 1).natAbs ^ 2
  have hex : ∃ m, ∃ z : I, f z = m := ⟨_, ⟨0, map_zero _⟩, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  refine ⟨z, z.property, le_trans ?_ h⟩
  apply le_ciInf
  intro w
  rw [euclNorm_sq_integer, euclNorm_sq_integer]
  have hw := Nat.find_min' hex ⟨w, rfl⟩
  rw [← hz] at hw
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hw)) (by norm_num)

theorem site_within {T : Periods G} {x y : G} {r : ℝ} (h : T.dist x y ≤ r) :
    PlaceWithin T r (T.sitePlace x) (T.sitePlace y) := by
  obtain ⟨z, hz, hnorm⟩ := exists_shortest T x y
  refine ⟨T.lift y - T.lift x - z, by simp [T.proj_lift, hz], ?_⟩
  rw [show T.sitePlace x - T.sitePlace y + 2 • (T.lift y - T.lift x - z) = 2 • -z by
    unfold Periods.sitePlace
    rw [← nsmul_sub, ← nsmul_add]
    congr 1
    abel, norm_two, euclNorm_neg, hnorm]
  linarith

theorem site_dist_of_within {T : Periods G} {x y : G} {r : ℝ}
    (h : PlaceWithin T r (T.sitePlace x) (T.sitePlace y)) : T.dist x y ≤ r := by
  obtain ⟨p, hp, h⟩ := h
  have he : T.sitePlace x - T.sitePlace y + 2 • p = 2 • -(T.lift y - T.lift x - p) := by
    unfold Periods.sitePlace
    rw [← nsmul_sub, ← nsmul_add]
    congr 1
    abel
  rw [he, norm_two, euclNorm_neg] at h
  exact (dist_le T (z := T.lift y - T.lift x - p) (by simp [T.proj_lift, hp])).trans
    (by linarith)

theorem fold_nonzero {U V U' V' : Type*} {L : U' → U} {P : V → V'} {K : U → V → ℝ}
    {x : U'} {y : V'} (h : foldKernel L P K x y ≠ 0) :
    ∃ z, P z = y ∧ K (L x) z ≠ 0 := by
  by_contra! hz
  apply h
  unfold foldKernel
  rw [← tsum_zero (L := SummationFilter.unconditional {z : V // P z = y})]
  exact tsum_congr fun z => hz z z.property

variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

private theorem fineLift_shift (x : Lattice) :
    T.sitePlace (T.proj x) = 2 • x + 2 • (T.lift (T.proj x) - x) := by
  unfold Periods.sitePlace
  rw [← nsmul_add]
  congr 1
  abel

private theorem edge_shift (x p : Lattice) (i : Fin 2) :
    edgePlace (x + p, i) = edgePlace (x, i) + 2 • p := by
  ext j
  simp [edgePlace]
  ring

private theorem block_shift (x p : Lattice) :
    g.blockPlace (x + p) = g.blockPlace x + 2 • (g.mat *ᵥ p) := by
  ext j
  simp [StepGrid.blockPlace, Matrix.mulVec_add]
  ring

private theorem coarse_shift (x p : Lattice) (i : Fin 2) :
    g.coarsePlace (x + p, i) = g.coarsePlace (x, i) + 2 • (g.mat *ᵥ p) := by
  unfold StepGrid.coarsePlace
  rw [edge_shift, Matrix.mulVec_add]
  have he : g.mat *ᵥ (2 • p) = 2 • (g.mat *ᵥ p) := by
    rw [two_nsmul, Matrix.mulVec_add, two_nsmul]
  rw [he]
  ext j
  simp
  ring

theorem bond_lift_within {a x : Lattice} {i : Fin 2} {r : ℝ}
    (h : PlaceWithin T r a (edgePlace (x, i))) :
    PlaceWithin T r a (T.bondPlace (T.proj x, i)) := by
  let p := T.lift (T.proj x) - x
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have hx : T.lift (T.proj x) = x + p := by dsimp [p]; abel
  simpa only [nsmul_zero, add_zero, Periods.bondPlace, hx, edge_shift] using
    h.shift (p := 0) (q := p) (map_zero _) hp

theorem block_lift_within (hc : T.IsCoarse g T') {a Y : Lattice} {r : ℝ}
    (h : PlaceWithin T r a (g.blockPlace Y)) :
    PlaceWithin T r a (g.blockPlace (T'.lift (T'.proj Y))) := by
  let p := T'.lift (T'.proj Y) - Y
  have hp : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, by simp [p, T'.proj_lift], rfl⟩
  have hx : T'.lift (T'.proj Y) = Y + p := by dsimp [p]; abel
  simpa only [nsmul_zero, add_zero, hx, block_shift] using
    h.shift (p := 0) (map_zero _) hp

theorem coarse_lift_within (hc : T.IsCoarse g T') {a Y : Lattice} {i : Fin 2} {r : ℝ}
    (h : PlaceWithin T r a (g.coarsePlace (Y, i))) :
    PlaceWithin T r a (g.coarsePlace (T'.lift (T'.proj Y), i)) := by
  let p := T'.lift (T'.proj Y) - Y
  have hp : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, by simp [p, T'.proj_lift], rfl⟩
  have hx : T'.lift (T'.proj Y) = Y + p := by dsimp [p]; abel
  simpa only [nsmul_zero, add_zero, hx, coarse_shift] using
    h.shift (p := 0) (map_zero _) hp

private theorem edge_displacement (x : Lattice) (i : Fin 2) :
    edgePlace (x, i) = 2 • x + unitStep i := by
  ext j
  simp [edgePlace, two_mul]

private theorem coarse_displacement (Y : Lattice) (i : Fin 2) :
    g.coarsePlace (Y, i) = g.blockPlace Y + g.mat *ᵥ unitStep i := by
  unfold StepGrid.coarsePlace
  rw [edge_displacement, two_nsmul Y, Matrix.mulVec_add, Matrix.mulVec_add, ← two_nsmul]
  ext j
  simp [StepGrid.blockPlace]
  ring

theorem fine_base_within (e : EdgeOf G) :
    PlaceWithin T 1 (T.sitePlace e.1) (T.bondPlace e) := by
  apply PlaceWithin.of_plane
  rw [placeDist, Periods.bondPlace, edge_displacement, Periods.sitePlace,
    sub_add_cancel_left, euclNorm_neg, ObsEnergy.unit_length]
  norm_num

theorem fine_tip_within (e : EdgeOf G) :
    PlaceWithin T 1 (T.sitePlace (T.tip e)) (T.bondPlace e) := by
  let z := T.lift e.1 + unitStep e.2
  have hz : T.proj z = T.tip e := by simp [z, Periods.tip, Periods.step, T.proj_lift]
  rw [← hz, fineLift_shift]
  have hp : T.proj (T.lift (T.proj z) - z) = 0 := by simp [T.proj_lift]
  have h : PlaceWithin T 1 (2 • z) (T.bondPlace e) := by
    apply PlaceWithin.of_plane
    rw [placeDist, Periods.bondPlace, edge_displacement]
    rw [show 2 • z - (2 • T.lift e.1 + unitStep e.2) = unitStep e.2 by
      dsimp [z]; rw [nsmul_add, two_nsmul (unitStep e.2)]; abel, ObsEnergy.unit_length]
    norm_num
  simpa only [nsmul_zero, add_zero] using h.shift hp (map_zero T.proj)

theorem coarse_base_within (hg : g.IsLawful) (e : EdgeOf G') :
    PlaceWithin T g.side (g.blockPlace (T'.lift e.1))
      (g.coarsePlace (T'.lift e.1, e.2)) := by
  apply PlaceWithin.of_plane
  rw [placeDist, coarse_displacement, sub_add_cancel_left, euclNorm_neg,
    norm_mat hg, ObsEnergy.unit_length, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

theorem coarse_tip_within (hg : g.IsLawful) (hc : T.IsCoarse g T') (e : EdgeOf G') :
    PlaceWithin T g.side (g.blockPlace (T'.lift (T'.tip e)))
      (g.coarsePlace (T'.lift e.1, e.2)) := by
  let z := T'.lift e.1 + unitStep e.2
  have hz : T'.proj z = T'.tip e := by simp [z, Periods.tip, Periods.step, T'.proj_lift]
  rw [← hz]
  apply PlaceWithin.symm
  apply block_lift_within hc
  apply PlaceWithin.of_plane
  change euclNorm (g.coarsePlace (T'.lift e.1, e.2) -
    g.blockPlace (T'.lift e.1 + unitStep e.2)) / 2 ≤ g.side
  rw [coarse_displacement, block_shift]
  rw [add_sub_add_left_eq_sub, two_nsmul, sub_add_cancel_left, euclNorm_neg,
    norm_mat hg, ObsEnergy.unit_length, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

theorem centres_of_within (hg : g.IsLawful) (hc : T.IsCoarse g T') {Y Z : G'} {r : ℝ}
    (h : PlaceWithin T r (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))) :
    (g.side : ℝ) * T'.dist Y Z ≤ r := by
  obtain ⟨p, hp, hd⟩ := h
  obtain ⟨q, hq, rfl⟩ := (hc p).mp hp
  have hvec : g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) + 2 • (g.mat *ᵥ q) =
      2 • (g.mat *ᵥ (T'.lift Y - T'.lift Z + q)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, nsmul_add, nsmul_sub]
    ext i
    simp [StepGrid.blockPlace, two_mul]
  rw [hvec, norm_two, norm_mat hg] at hd
  refine (mul_le_mul_of_nonneg_left (dist_le T' (z := -(T'.lift Y - T'.lift Z + q)) ?_)
    (Nat.cast_nonneg _)).trans ?_
  · simp [T'.proj_lift, hq]
  · rw [euclNorm_neg]
    linarith

private theorem centre_displacement_norm (x Y : Lattice) :
    euclNorm (2 • x - g.blockPlace Y) = 2 * g.centreDist x Y := by
  have hc (i : Fin 2) : (((2 • x - g.blockPlace Y : Lattice) i : ℤ) : ℝ) =
      2 * ((x i : ℝ) - g.centre Y i) := by
    simp [StepGrid.centre, StepGrid.blockPlace, Pi.sub_apply]
    ring
  unfold euclNorm StepGrid.centreDist
  rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2) from
    fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

theorem site_parent_within (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    PlaceWithin T g.side (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x))) := by
  apply block_lift_within hc
  apply PlaceWithin.of_plane
  rw [placeDist, Periods.sitePlace, centre_displacement_norm]
  linarith [(IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1]

theorem site_base_within (hg : g.IsLawful) (Y : G') :
    PlaceWithin T g.side (T.sitePlace (T.blockBase g T' Y)) (g.blockPlace (T'.lift Y)) := by
  let z := g.mat *ᵥ T'.lift Y
  have hz : T.blockBase g T' Y = T.proj z := by simp [Periods.blockBase, Periods.siteOf, z]
  rw [hz, fineLift_shift]
  have hp : T.proj (T.lift (T.proj z) - z) = 0 := by simp [T.proj_lift]
  have h : PlaceWithin T g.side (2 • z) (g.blockPlace (T'.lift Y)) := by
    apply PlaceWithin.of_plane
    rw [placeDist, centre_displacement_norm]
    have hh := (IndexSpread.proof g hg (0 : Lattice) 0).2.1
    rw [hg.origin] at hh
    have he : g.centreDist z (T'.lift Y) = g.centreDist 0 0 := by
      unfold StepGrid.centreDist StepGrid.centre
      simp [z]
    rw [he]
    linarith
  simpa only [nsmul_zero, add_zero] using h.shift hp (map_zero T.proj)

theorem mem_wide_of_centres (hg : g.IsLawful) (hc : T.IsCoarse g T') {Y o : G'} {M : ℕ}
    (h : PlaceWithin T M (g.blockPlace (T'.lift o)) (g.blockPlace (T'.lift Y))) :
    Y ∈ wide g T' M 1 {o} := by
  classical
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hd := centres_of_within hg hc h
  obtain ⟨z, hz, hnorm⟩ := exists_shortest T' o Y
  refine Finset.mem_biUnion.mpr ⟨o, Finset.mem_singleton_self _, Finset.mem_image.mpr
    ⟨T'.lift o + z, ?_, by rw [map_add, T'.proj_lift, hz]; abel⟩⟩
  have hle : euclNorm z ≤ (M : ℝ) / g.side := by
    rw [hnorm, le_div_iff₀ hside, mul_comm]
    exact hd
  have hle' : euclNorm (T'.lift o + z - T'.lift o) ≤ 1 * (M : ℝ) / g.side + 3 := by
    rw [add_sub_cancel_left, one_mul]
    linarith
  refine Finset.mem_filter.mpr ⟨?_, hle'⟩
  rw [Finset.mem_Icc]
  constructor <;> intro i
  all_goals
    have hi := (coord_abs_le z i).trans (by simpa using hle')
    have hk := hi.trans (Nat.le_ceil _)
    rw [abs_le] at hk
    simp only [one_mul]
    simp only [Pi.add_apply]
    first
    | exact_mod_cast (show (T'.lift o i : ℝ) - (⌈(M : ℝ) / g.side + 3⌉₊ : ℕ) ≤
          (T'.lift o i : ℝ) + z i by linarith [hk.1])
    | exact_mod_cast (show (T'.lift o i : ℝ) + z i ≤
          (T'.lift o i : ℝ) + (⌈(M : ℝ) / g.side + 3⌉₊ : ℕ) by linarith [hk.2])

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')
    (s : StepState n G G')

/-- The doubled position of a selected row. -/
@[expose] def affinePlace (h : RowOf G ⊕ G') : Lattice :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)

/-- The doubled position of a coarse bond. -/
def outputPlace (e : EdgeOf G') : Lattice :=
  X.g.coarsePlace (X.T'.lift e.1, e.2)

theorem row_not_near {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) :
    ¬ X.Near s.m (5 / 2) (affinePlace X h) := by
  classical
  exact (Finset.mem_filter.mp hh).2

theorem good_output_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) {o : G'}
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o})) {e : EdgeOf G'}
    (hcen : PlaceWithin X.T (X.M / 2 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (outputPlace X e))
    (hrow : PlaceWithin X.T (X.M : ℝ) (affinePlace X h) (outputPlace X e))
    (hside : (X.g.side : ℝ) ≤ X.M / 2) :
    ‖X.T'.diff s.V e‖ ≤ 4 * X.u' := by
  have hbase := hcen.trans (coarse_base_within (T := X.T) hg e).symm
  have htip := hcen.trans (coarse_tip_within hg hc e).symm
  have hm : e ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_wide_of_centres hg hc (hbase.mono (by linarith)), Finset.mem_univ _⟩,
      mem_wide_of_centres hg hc (htip.mono (by linarith))⟩
  apply (hgood e hm ?_).le
  intro hmark
  apply row_not_near X s hh
  refine ⟨Sum.inr (Sum.inr e), hmark, ?_⟩
  change X.T.placeDist (affinePlace X h) (outputPlace X e) ≤ _
  exact hrow.dist_le.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M])

theorem fineRoot_within {e f : EdgeOf G} (h : X.ker.root e f ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (X.T.bondPlace e) (X.T.bondPlace f) := by
  classical
  obtain ⟨⟨z, i⟩, hz, hk⟩ := fold_nonzero h
  change (X.T.proj z, i) = f at hz
  have hs : placeDist (X.T.bondPlace e) (edgePlace (z, i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [← hz]
  exact bond_lift_within (PlaceWithin.of_plane hs)

theorem coarseRoot_within (hc : X.T.IsCoarse X.g X.T') {e f : EdgeOf G'}
    (h : X.ker.root' e f ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (outputPlace X e) (outputPlace X f) := by
  classical
  obtain ⟨⟨z, i⟩, hz, hk⟩ := fold_nonzero h
  change (X.T'.proj z, i) = f at hz
  have hs : placeDist (outputPlace X e) (X.g.coarsePlace (z, i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hs)

theorem isoM_within (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} {r : RowOf G'}
    (hM : X.ker.isoM h r ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (affinePlace X h) (outputPlace X r.2) := by
  classical
  obtain ⟨⟨j, z, i⟩, hz, hk⟩ := fold_nonzero hM
  change (j, X.T'.proj z, i) = r at hz
  have hs : placeDist (affinePlace X h) (X.g.coarsePlace (z, i)) ≤ cutRange X.M := by
    cases h <;> by_contra hn <;> exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hs)

theorem rowK_within (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) {h : RowOf G ⊕ G'} {x : G} (hh : X.rowK h x ≠ 0) :
    PlaceWithin X.T (cutRange X.M + (X.g.side : ℝ) + 2) (affinePlace X h) (X.T.sitePlace x) := by
  classical
  have hg' : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ cutRange X.M := Nat.cast_nonneg _
  cases h with
  | inl r =>
    change rowKer X.T.step X.S.c₀ X.ker.root r x ≠ 0 at hh
    have hgrad {e : EdgeOf G} (he : gradKer X.T.step e x ≠ 0) :
        PlaceWithin X.T 1 (X.T.bondPlace e) (X.T.sitePlace x) := by
      rcases ObsEnergy.gradKer_ne_zero he with rfl | rfl
      · exact (fine_base_within e).symm
      · exact (fine_tip_within e).symm
    unfold rowKer at hh
    split_ifs at hh
    · exact (hgrad (right_ne_zero_of_mul hh)).mono (by linarith)
    · have hex : ∃ f, X.ker.root r.2 f * gradKer X.T.step f x ≠ 0 := by
        by_contra! hz
        exact hh ((tsum_congr hz).trans tsum_zero)
      obtain ⟨f, hf⟩ := hex
      exact ((fineRoot_within X (left_ne_zero_of_mul hf)).trans
        (hgrad (right_ne_zero_of_mul hf))).mono (by linarith)
  | inr Y =>
    have hne : foldKernel X.T'.lift X.T.proj X.g.avg Y x ≠ 0 := by
      intro hn
      apply hh
      have he : X.ker.avg = foldKernel X.T'.lift X.T.proj X.O.avg := rfl
      simp [StepOn.rowK, he, ha, hn]
    let e := ObsEnergy.blockSiteEquiv hg hc
    obtain ⟨⟨Z, k⟩, rfl⟩ := e.surjective x
    rw [ObsEnergy.avg_at_site hg hc] at hne
    have hZY : Z = Y := by by_contra hn; exact hne (ite_eq_right hn)
    subst Z
    have hx : X.T.blockOf X.g X.T' (e (Y, k)) = Y := by
      rw [ObsEnergy.blockSiteEquiv_apply]
      exact LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property
    have hb := site_parent_within hg hc (e (Y, k))
    rw [hx] at hb
    exact hb.symm.mono (by linarith)

theorem range_le : (X.range : ℝ) ≤ (X.M : ℝ) / 100000 := by
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast Nat.div_mul_le_self X.M (10 ^ 5)

theorem cutRange_le : (cutRange X.M : ℝ) ≤ (X.M : ℝ) / 1000000 := by
  have h : cutRange X.M * 1000000 ≤ X.M := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast h

theorem cov_within {x y : G} (h : X.covK s.B s.m x y ≠ 0) :
    PlaceWithin X.T X.range (X.T.sitePlace x) (X.T.sitePlace y) := by
  apply site_within
  by_contra! hfar
  apply h
  classical
  have hfar' : ¬ X.T.dist y x ≤ X.range := by
    rw [ObsEnergy.dist_symm]
    linarith
  have hn : ¬ X.T.dist x y ≤ X.range := by linarith
  simp [StepOn.covK, windowCov, windowInv, window, hn, hfar']

theorem row_near_centre (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {x y : G} {h : RowOf G ⊕ G'} {o : G'}
    (ho : X.T.blockOf X.g X.T' x = o)
    (hC : X.covK s.B s.m x y ≠ 0) (hD : X.rowK h y ≠ 0) :
    PlaceWithin X.T (X.M / 20 : ℝ) (X.g.blockPlace (X.T'.lift o)) (affinePlace X h) := by
  have hx := site_parent_within hg hc x
  rw [ho] at hx
  have hxy := cov_within X s hC
  have hy := rowK_within X hg hc ha hD
  exact ((hx.symm.trans hxy).trans hy.symm).mono
    (by linarith [range_le X, cutRange_le X])

theorem parent_chord_near_row (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) {o : G'}
    (hnear : PlaceWithin X.T (X.M / 20 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (affinePlace X h))
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o})) {e : EdgeOf G}
    (he : PlaceWithin X.T (cutRange X.M) (affinePlace X h) (X.T.bondPlace e))
    (hu : 0 ≤ X.u') :
    ‖(X.parent s.V e.1 : Amb n) - X.parent s.V (X.T.tip e)‖ ≤ 32 * X.u' := by
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hd : X.T.dist e.1 (X.T.tip e) ≤ 1 := by
    refine (dist_le X.T (z := unitStep e.2) ?_).trans (by rw [ObsEnergy.unit_length])
    simp [Periods.tip, Periods.step]
  have hbound := ParentSpread.proof X.g G G' X.T X.T' n s.V e.1 (X.T.tip e)
    1 (4 * X.u') hg hc hd
  have hp : ∀ f : EdgeOf G', X.T.dist e.1 (X.T.blockBase X.g X.T' f.1) ≤
      2 * 1 + 8 * X.g.side → ‖X.T'.diff s.V f‖ ≤ 4 * X.u' := by
    intro f hf
    have h₁ := he.trans (fine_base_within (T := X.T) e).symm
    have h₂ := h₁.trans (site_within hf)
    have h₃ := h₂.trans (site_base_within (T := X.T) hg f.1)
    have h₄ := h₃.trans (coarse_base_within (T := X.T) hg f)
    have hfar := cutRange_le X
    exact good_output_chord X s hg hc hh hgood
      ((hnear.trans h₄).mono (by linarith)) (h₄.mono (by linarith)) (by linarith)
  refine (hbound hp).trans ?_
  have hi : 1 / (X.g.side : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hside
  nlinarith only [mul_le_mul_of_nonneg_right hi hu]

theorem coarse_chord_near_row (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) {o : G'}
    (hnear : PlaceWithin X.T (X.M / 20 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (affinePlace X h))
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o})) {e : EdgeOf G'}
    (he : PlaceWithin X.T (2 * cutRange X.M : ℝ) (affinePlace X h) (outputPlace X e)) :
    ‖X.T'.diff s.V e‖ ≤ 4 * X.u' := by
  have hm := cutRange_le X
  exact good_output_chord X s hg hc hh hgood
    ((hnear.trans he).mono (by linarith)) (he.mono (by linarith)) (by linarith)

end SigmaModel.ExpCentreMean
