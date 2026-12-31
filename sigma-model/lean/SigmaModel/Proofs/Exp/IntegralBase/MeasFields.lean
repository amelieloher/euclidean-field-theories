module

public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Measurable fields in the physical integrand of SelectionIntegralBase, L1435–L1486. -/

public section

namespace SigmaModel.IntegralBase.MeasFields

open MeasureTheory
open scoped Matrix

variable {Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (V : Ω → Config G' n) (q : Ω → Config G n) (hV : Measurable V) (hq : Measurable q)

include hV in
omit [AddCommGroup G'] in
theorem output (y : G') : Measurable fun z => (V z y : Amb n) :=
  measurable_subtype_coe.comp ((measurable_pi_apply y).comp hV)

include hq in
omit [AddCommGroup G] in
theorem input (x : G) : Measurable fun z => (q z x : Amb n) :=
  measurable_subtype_coe.comp ((measurable_pi_apply x).comp hq)

include hV in
theorem parent (x : G) : Measurable fun z => (X.parent (V z) x : Amb n) :=
  output V hV _

include hV hq in
theorem turnSq (x : G) : Measurable fun z => X.turnSq (V z) (q z) x :=
  ((input q hq x).sub (parent X V hV x)).norm.pow_const 2

include hV hq in
theorem coord (x : G) : Measurable fun z => X.coord (V z) (q z) x := by
  unfold StepOn.coord tang
  exact (input q hq x).sub (((parent X V hV x).inner (𝕜 := ℝ) (input q hq x)).smul
    (parent X V hV x))

theorem measurable_cutoff (a b : ℝ) (hab : a < b) :
    Measurable (Bg.descendingCutoff a b) := by
  obtain ⟨_,_,h⟩ := Bg.RescaledCutoff.proof 0
  exact (h a b hab).1.continuous.measurable

include hV hq in
theorem cutA (hu : 0 < X.u) (hK : 0 < X.Kc) (x : G) :
    Measurable fun z => X.cutA (X.turnSq (V z) (q z) x) :=
  (measurable_cutoff _ _ (by nlinarith [sq_pos_of_pos (mul_pos hK hu)])).comp
    (turnSq X V q hV hq x)

include hV hq in
theorem cutB (hu : 0 < X.u) (hK : 0 < X.Kc) (x : G) :
    Measurable fun z => X.cutB (X.turnSq (V z) (q z) x) :=
  (measurable_cutoff _ _ (by nlinarith [sq_pos_of_pos (mul_pos hK hu)])).comp
    (turnSq X V q hV hq x)

include hq in
theorem mean (Y : G') :
    Measurable fun z => X.g.mean (fun k => (q z (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
  unfold StepGrid.mean
  apply Finset.measurable_sum
  intro k hk
  exact (measurable_const (a := X.g.weight k)).smul (input q hq (X.T.siteOf X.g X.T' Y k))

include hq in
theorem chosen (A : G' → Option Lattice) (Y : G') :
    Measurable fun z => X.chosen A (q z) Y := by
  unfold StepOn.chosen
  split
  · exact (mean X q hq Y).norm.inv.smul (mean X q hq Y)
  · exact input q hq _

include hq in
theorem fine_diff (e : EdgeOf G) : Measurable fun z => X.T.diff (q z) e :=
  (input q hq _).sub (input q hq _)

include hV in
theorem coarse_diff (e : EdgeOf G') : Measurable fun z => X.T'.diff (V z) e :=
  (output V hV _).sub (output V hV _)

theorem mask {ι : Type} [AddCommGroup ι] (T : Periods ι) (R u : ℝ)
    (f : Ω → Config ι n) (hf : Measurable f) (e : EdgeOf ι) :
    Measurable fun z => T.mask R u (f z) e := by
  classical
  unfold Periods.mask
  apply Measurable.ite _ measurable_const measurable_const
  rw [show {z | ∀ b : Bond 0, ‖bondDiff (T.extend (f z)) b‖ ≤
    u * Real.exp (bondDist (T.liftBond e) b / R)} =
    ⋂ b : Bond 0, {z | ‖bondDiff (T.extend (f z)) b‖ ≤
    u * Real.exp (bondDist (T.liftBond e) b / R)} from by ext z; simp]
  let : Countable (Bond 0) := inferInstanceAs (Countable ((ℤ × ℤ) × Fin 2))
  apply MeasurableSet.iInter
  intro b
  have H (x : Site 0 0) : Measurable fun z => (T.extend (f z) x : Amb n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply _).comp hf)
  exact measurableSet_le ((H _).sub (H _)).norm measurable_const

include hV hq in
theorem profile (hu : 0 < X.u) (hW : 0 < X.W) (A : G' → Option Lattice)
    (a : EdgeOf G ⊕ G') :
    Measurable fun z => X.profile (q z) (V z) (X.chosen A (q z)) a := by
  cases a with
  | inl e =>
    exact (measurable_cutoff _ _ (by nlinarith [sq_pos_of_pos hu])).comp
      ((fine_diff X q hq e).norm.pow_const 2)
  | inr Y =>
    exact (measurable_cutoff _ _ (by nlinarith [sq_pos_of_pos (mul_pos hW hu)])).comp
      (((output V hV Y).sub (chosen X q hq A Y)).norm.pow_const 2)

end SigmaModel.IntegralBase.MeasFields



