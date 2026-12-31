module

public import SigmaModel.Proofs.Mob.MeanCloseness.SpinBounds
public import SigmaModel.Proofs.Cost.AngleTensor.Rectangles
public import SigmaModel.Proofs.Mob.RadialReduction.ReferencePrefix
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Weighted

/-! Direction comparison on an observation prefix, L7954. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- The microscopic cell direction compared with its level-k observed spin,
on the law of a longer history. -/
theorem axis_bound {n L k j : ℕ} [NeZero L] {K : StepRules} {β : ℝ}
    {b B : ℕ → ℝ} {p : ℝ≥0} {C : ℝ}
    {t : ℕ} [NeZero t] (hn : 3 ≤ n) (hkj : k ≤ j) {Ag : ℕ → ℝ}
    (hcompat : (rectChain (towerSide L t j) (towerSide L t j)).IsCompatible K.grid j)
    (hreg : ∀ i < j, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (hB₀ : B 0 = β) (hZ : 0 < mobAmplitude n β (B k))
    (haxes : let t' := L ^ (j - k) * t
      letI : NeZero t' := ⟨Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t)⟩
      let X := rectChain (towerSide L t' k) (towerSide L t' k)
      SpinMeanAxes (n := n) K L 1 0 k β b B p C X ∧
      ∀ Y, SpinLpLe (X.locHistoryLaw (n := n) K.grid b β k) p
        (fun q => ‖spinMeanHarmonic 1 0 (L ^ k) (spinAmplitude n 1 (B 0) (B k))
          X Y none (q 0)‖ - 1) (C * spinNoise (b k) ^ 2))
    (Y : Lattice) :
    let X := rectChain (towerSide L t j) (towerSide L t j)
    SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) p
      (fun q => meanDir (q 0)
        (square ((X.per 0).proj (fun i => (L ^ k : ℕ) * Y i)) (L ^ k)) -
        (q ⟨k, by omega⟩ ((X.per k).proj Y) : Amb n)) (2 * (C * spinNoise (b k))) := by
  let f (a c : Fin (k+1) → ℕ) [∀ v, NeZero (a v)] [∀ v, NeZero (c v)]
      (q : ∀ v, Config (Site (a v) (c v)) n) :=
    meanDir (q 0) (square ((Periods.square (a 0) (c 0)).proj
      (fun i => (L ^ k : ℕ) * Y i)) (L ^ k)) -
      (q (Fin.last k) ((Periods.square (a (Fin.last k)) (c (Fin.last k))).proj Y) : Amb n)
  have hf (a c : Fin (k+1) → ℕ) [∀ v, NeZero (a v)] [∀ v, NeZero (c v)] :
      StronglyMeasurable (f a c) := by
    let P := ∀ v, Config (Site (a v) (c v)) n
    let u : P → Amb n := fun q => meanDir (q 0)
      (square ((Periods.square (a 0) (c 0)).proj (fun i => (L ^ k : ℕ) * Y i)) (L ^ k))
    let v : P → Amb n := fun q =>
      q (Fin.last k) ((Periods.square (a (Fin.last k)) (c (Fin.last k))).proj Y)
    have hu : StronglyMeasurable u :=
      ((measurable_meanDir _).comp (measurable_pi_apply (0 : Fin (k+1)))).stronglyMeasurable
    have hv : StronglyMeasurable v :=
      (measurable_subtype_coe.comp ((measurable_pi_apply _).comp
        (measurable_pi_apply (Fin.last k)))).stronglyMeasurable
    change StronglyMeasurable (u - v)
    exact hu.sub hv
  apply MobRadialReduction.tower_prefix_lp hn hkj t t hcompat hreg p
    (2 * (C * spinNoise (b k))) f hf
  let t' := L ^ (j - k) * t
  let : NeZero t' := ⟨Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t)⟩
  have hfit : L ^ k ≤ towerSide L t' k 0 := by
    simp only [towerSide, Nat.sub_zero]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos t')
  exact (MobMeanProof.mean_axis_bounds hfit hfit hB₀ hZ Y haxes.1 (haxes.2 Y)).2

end SigmaModel.FieldValueAnchor
