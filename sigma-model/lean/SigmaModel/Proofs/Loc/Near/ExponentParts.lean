module

public import SigmaModel.Proofs.Loc.Near.KineticPart
public import SigmaModel.Proofs.Loc.Near.Polynomials
public import SigmaModel.Proofs.Loc.Near.SmoothExponent
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import Mathlib.Tactic.Linarith

/-! The three parts of the local exponent and the truncation at L2864 and L3008
in `LocDerivativeNear`. -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

@[expose] def polyShort (K : StepRules) (u : ℝ) (base : Config G n) (p : ℕ × ℕ)
    (o : G) (r : Fin p.2 → Site 0 0 × Site 0 0) : Prop :=
  IsShort u (polyGraphOn K.sym r (toPlane (T.lift o))) (T.extend base)

open Classical in
@[expose] def polyWithin (K : StepRules) (rad : ℝ) (p : ℕ × ℕ)
    (o : G) (r : Fin p.2 → Site 0 0 × Site 0 0) : Prop :=
  LocWithin Periods.plane rad (Periods.plane.sites
    ((polyGraphOn K.sym r (toPlane (T.lift o))).image fun e => (toLattice e.1, e.2)))

theorem locExponent_parts (K : StepRules) (i : ℕ) (b u : ℝ) (F : TermFamily ℝ n G)
    (restore : Bool) (rad : ℝ) (base q : Config G n) :
    locExponent T K i b u F restore rad base q =
      -b * kineticPart T K.geom i u restore base q -
      polynomialPart T (K.poly i) b K.sym
        (fun p o r => polyShort T K u base p o r ∧ (restore = true → polyWithin T K rad p o r)) q -
      frozenSmooth T F u (fun P => restore = true → LocWithin T rad P) base q := by
  unfold locExponent kineticPart polynomialPart polygonOrder frozenSmooth polyShort polyWithin
  dsimp only
  congr 2
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    refine tsum_congr fun r => ?_
    split <;> simp
  · funext o
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Y _ => ?_
    split <;> simp

theorem locExponent_false_rad (K : StepRules) (i : ℕ) (b u : ℝ) (F : TermFamily ℝ n G)
    (rad : ℝ) (base q : Config G n) :
    locExponent T K i b u F false rad base q = locExponent T K i b u F false 0 base q := by
  classical
  rw [locExponent_parts, locExponent_parts]
  unfold polynomialPart frozenSmooth polygonOrder
  simp only [Bool.false_eq_true, false_implies, and_true]

open Classical in
theorem smooth_partition (F : TermFamily ℝ n G) (u : ℝ) (keep : Finset G → Prop)
    (base p : Config G n) :
    frozenSmooth T F u (fun _ => True) base p =
      frozenSmooth T F u keep base p + frozenSmooth T F u (fun P => ¬ keep P) base p := by
  simp only [frozenSmooth, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun P _ =>
    Finset.sum_congr rfl fun Y _ => ?_
  by_cases hy : T.Short u Y base <;> by_cases hp : keep P <;> simp [hy, hp]

omit [Fintype G] in
theorem dropped_smooth_load {M : ℕ} (hM : 1 ≤ M) {P : Finset G} {rad : ℝ}
    (hd : ¬ LocWithin T rad P) : rad / (3 * M : ℝ) ≤ (T.load M P : ℝ) := by
  have hload := (ObsLoads.load_eligible (T := T) hM P).1
  have H (x y : G) (hx : x ∈ P) (hy : y ∈ P) :
      (T.graphDist x y : ℝ) ≤ 3 * M * T.load M P := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      (Nat.cast_le (α := ℝ)).mpr (LocSiteSums.graphDist_le_of_load T hload rfl hx hy)
  have hr : rad < 3 * (M : ℝ) * T.load M P :=
    lt_of_not_ge (fun h => hd fun x hx y hy => (H x y hx hy).trans h)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end SigmaModel.LocNear
