module

public import SigmaModel.Statements.Exp.Local
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# WeightInvariant: measurable physical fields (L1749–L1750)
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.ExpInvariant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')

@[fun_prop] theorem measurable_spin {I : Type*} {q : Ω → Config I n}
    (hq : Measurable q) (x : I) : Measurable (fun p => (q p x : Amb n)) :=
  measurable_subtype_coe.comp ((measurable_pi_apply x).comp hq)

@[fun_prop] theorem measurable_diff (T : Periods G) {q : Ω → Config G n}
    (hq : Measurable q) (e : EdgeOf G) : Measurable (fun p => T.diff (q p) e) :=
  (measurable_spin hq (T.tip e)).sub (measurable_spin hq e.1)

@[fun_prop] theorem measurable_extend (T : Periods G) {q : Ω → Config G n}
    (hq : Measurable q) : Measurable (fun p => T.extend (q p)) :=
  Measurable.of_eval fun x => (measurable_pi_apply (T.proj (toLattice x))).comp hq

@[fun_prop] theorem measurable_bondDiff {t : ℕ} {q : Ω → Config (Site t t) n}
    (hq : Measurable q) (e : Bond t) : Measurable (fun p => bondDiff (q p) e) :=
  (measurable_spin hq e.tip).sub (measurable_spin hq e.1)

@[fun_prop] theorem measurable_mask (T : Periods G) (R u : ℝ) {q : Ω → Config G n}
    (hq : Measurable q) (e : EdgeOf G) : Measurable (fun p => T.mask R u (q p) e) := by
  classical
  unfold Periods.mask
  refine Measurable.ite ?_ measurable_const measurable_const
  let : Countable (Bond 0) := inferInstanceAs (Countable ((ℤ × ℤ) × Fin 2))
  rw [show {p : Ω | ∀ f : Bond 0, ‖bondDiff (T.extend (q p)) f‖ ≤
    u * Real.exp (bondDist (T.liftBond e) f / R)} =
      ⋂ f : Bond 0, {p | ‖bondDiff (T.extend (q p)) f‖ ≤
        u * Real.exp (bondDist (T.liftBond e) f / R)} by ext p; simp]
  exact MeasurableSet.iInter fun f =>
    measurableSet_le (measurable_bondDiff (measurable_extend T hq) f).norm measurable_const

@[fun_prop] theorem measurable_inner {v w : Ω → Amb n} (hv : Measurable v)
    (hw : Measurable w) : Measurable (fun p => inner ℝ (v p) (w p)) :=
  (continuous_inner.measurable.comp (hv.prodMk hw))

@[fun_prop] theorem measurable_tang {v w : Ω → Amb n} (hv : Measurable v)
    (hw : Measurable w) : Measurable (fun p => tang (v p) (w p)) := by
  unfold tang
  exact hw.sub ((measurable_inner hv hw).smul hv)

@[fun_prop] theorem measurable_parent {V : Ω → Config G' n} (hV : Measurable V) (x : G) :
    Measurable (fun p => X.parent (V p) x) :=
  (measurable_pi_apply _).comp hV

@[fun_prop] theorem measurable_mean {q : Ω → Config G n} (hq : Measurable q) (Y : G') :
    Measurable (fun p => X.g.mean fun k => (q p (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
  unfold StepGrid.mean
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_const (a := X.g.weight k)).smul
      (measurable_spin hq (X.T.siteOf X.g X.T' Y k))

@[fun_prop] theorem measurable_chosen (A : G' → Option Lattice) {q : Ω → Config G n}
    (hq : Measurable q) (Y : G') : Measurable (fun p => X.chosen A (q p) Y) := by
  unfold StepOn.chosen
  cases A Y with
  | some k => exact measurable_spin hq _
  | none =>
    have hm := measurable_mean X hq Y
    exact hm.norm.inv.smul hm

@[fun_prop] theorem measurable_turnSq {V : Ω → Config G' n} {q : Ω → Config G n}
    (hV : Measurable V) (hq : Measurable q) (x : G) :
    Measurable (fun p => X.turnSq (V p) (q p) x) := by
  unfold StepOn.turnSq StepOn.parent
  exact ((measurable_spin hq x).sub (measurable_spin hV _)).norm.pow_const 2

@[fun_prop] theorem measurable_coord {V : Ω → Config G' n} {q : Ω → Config G n}
    (hV : Measurable V) (hq : Measurable q) (x : G) :
    Measurable (fun p => X.coord (V p) (q p) x) := by
  unfold StepOn.coord StepOn.parent
  exact measurable_tang (measurable_spin hV _) (measurable_spin hq _)

@[fun_prop] theorem measurable_cutoff (a b : ℝ) : Measurable (Bg.descendingCutoff a b) := by
  unfold Bg.descendingCutoff
  exact (continuous_const.sub (Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _))).measurable

@[fun_prop] theorem measurable_cutA {z : Ω → ℝ} (hz : Measurable z) :
    Measurable (fun p => X.cutA (z p)) := (measurable_cutoff _ _).comp hz

@[fun_prop] theorem measurable_cutB {z : Ω → ℝ} (hz : Measurable z) :
    Measurable (fun p => X.cutB (z p)) := (measurable_cutoff _ _).comp hz

end SigmaModel.ExpInvariant
