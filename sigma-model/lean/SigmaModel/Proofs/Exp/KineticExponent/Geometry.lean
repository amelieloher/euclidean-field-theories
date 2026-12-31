module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Moving places in a truncated row (L1206–L1208, L1450)

The estimate for moving a place uses the triangle inequality on every period lift.
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem place_bound (T : Periods G) (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  let f (z : {z : Lattice // T.proj z = 0}) : ℝ :=
    euclNorm (a - b + 2 • z.val) / 2
  have hf : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact div_nonneg (euclNorm_nonneg _) two_pos.le
  exact ciInf_le (f := f) hf ⟨p, hp⟩

theorem place_move (T : Periods G) (a b c p : Lattice) (hp : T.proj p = 0)
    (r : ℝ) (hr : euclNorm (a - b + 2 • p) / 2 ≤ r) :
    T.placeDist a c ≤ r + T.placeDist b c := by
  have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
  have h : T.placeDist a c - r ≤
      ⨅ q : {z : Lattice // T.proj z = 0}, euclNorm (b - c + 2 • q.val) / 2 := by
    apply le_ciInf
    intro q
    have hq := place_bound T a c (p + q.val) (by simp [hp, q.property])
    rw [show a - c + 2 • (p + q.val) =
      (a - b + 2 • p) + (b - c + 2 • q.val) by abel] at hq
    linarith only [hq, hr, euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q.val)]
  change T.placeDist a c - r ≤ T.placeDist b c at h
  linarith only [h]

theorem place_shift (T : Periods G) (a b c a' b' : Lattice)
    (ha : ∃ p, T.proj p = 0 ∧ a = a' + 2 • p)
    (hb : ∃ p, T.proj p = 0 ∧ b = b' + 2 • p)
    {r : ℝ} (hr : placeDist a' b' ≤ r) :
    T.placeDist a c ≤ r + T.placeDist b c := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  apply place_move T _ _ _ (q - p) (by simp [hp, hq]) r
  rw [show a' + 2 • p - (b' + 2 • q) + 2 • (q - p) = a' - b' by abel]
  exact hr

theorem fine_place_lift (T : Periods G) (f : EdgeOf Lattice) :
    ∃ p, T.proj p = 0 ∧ T.bondPlace (T.projEdge f) = edgePlace f + 2 • p := by
  refine ⟨T.lift (T.proj f.1) - f.1, by simp [T.proj_lift], ?_⟩
  ext i
  simp [Periods.bondPlace, Periods.projEdge, edgePlace]
  ring

theorem coarse_place_lift (g : StepGrid) (T : Periods G) (U : Periods G')
    (hc : T.IsCoarse g U) (f : EdgeOf Lattice) :
    ∃ p, T.proj p = 0 ∧
      g.coarsePlace (U.lift (U.proj f.1), f.2) = g.coarsePlace f + 2 • p := by
  let q := U.lift (U.proj f.1) - f.1
  refine ⟨g.mat *ᵥ q, (hc _).mpr ⟨q, by simp [q, U.proj_lift], rfl⟩, ?_⟩
  have he : edgePlace (U.lift (U.proj f.1), f.2) = edgePlace f + 2 • q := by
    ext i
    simp [edgePlace, q]
    ring
  change g.twiceCentre + g.mat *ᵥ edgePlace (U.lift (U.proj f.1), f.2) =
    (g.twiceCentre + g.mat *ᵥ edgePlace f) + 2 • (g.mat *ᵥ q)
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

theorem coarse_distance (g : StepGrid) (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace f) =
      g.side * placeDist (edgePlace e) (edgePlace f) := by
  change euclNorm ((g.twiceCentre + g.mat *ᵥ edgePlace e) -
      (g.twiceCentre + g.mat *ᵥ edgePlace f)) / 2 =
    g.side * (euclNorm (edgePlace e - edgePlace f) / 2)
  rw [show g.twiceCentre + g.mat *ᵥ edgePlace e -
      (g.twiceCentre + g.mat *ᵥ edgePlace f) =
      g.mat *ᵥ (edgePlace e - edgePlace f) by rw [Matrix.mulVec_sub]; abel,
    norm_mat hg]
  ring

theorem placeDist_comm (a b : Lattice) : placeDist a b = placeDist b a := by
  unfold placeDist
  rw [← neg_sub, euclNorm_neg]

theorem plane_midpoint_le (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace f) ≤
      bondDist (toPlane e.1, e.2) (toPlane f.1, f.2) := by
  have h := ObsLoads.euclNorm_le_stepNorm (edgePlace e - edgePlace f)
  unfold placeDist
  refine (div_le_div_of_nonneg_right h two_pos.le).trans ?_
  unfold bondDist stepNorm
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply]
  have he (i : Fin 2) : ((edgePlace e i - edgePlace f i : ℤ) : ℝ) =
      2 * (((e.1 i - f.1 i : ℤ) : ℝ) +
        ((if e.2 = i then 1 else 0) - if f.2 = i then 1 else 0) / 2) := by
    obtain ⟨x, μ⟩ := e
    obtain ⟨y, ν⟩ := f
    fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
      norm_num [edgePlace, unitStep, Pi.single_apply] <;> ring
  rw [he 0, he 1, abs_mul, abs_mul]
  have hcoord (x : ℤ) : coordInt (Int.cast (R := ZMod 0) x) = x := by
    change Int.cast (R := ℤ) x = x
    exact Int.cast_id
  simp only [toPlane]
  rw [hcoord (e.1 0), hcoord (f.1 0), hcoord (e.1 1), hcoord (f.1 1)]
  push_cast
  rw [show |(2 : ℝ)| = 2 by norm_num]
  linarith

end SigmaModel.KineticExponentIdentity
