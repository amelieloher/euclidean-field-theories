module

public import SigmaModel.Proofs.Mob.Nested.HarmonicMean
public import SigmaModel.Proofs.Mass.MeanChord.Geometry
public import SigmaModel.Statements.Spin.Means

/-! From the transverse degree-one moment to the direction moment (L5273, L5282). -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobNested

open CostAngleChord

private theorem dir_bound {n : ℕ} {ι : Type*} (Q : Finset ι) (hQ : 0 < Q.card)
    (q : Config ι n) (e : Sph n) {Z : ℝ} (hZ : 0 < Z) :
    ‖meanDir q Q - (e : Amb n)‖ ≤ 2 * ‖mobMean Z Q q - (e : Amb n)‖ := by
  have hc : 0 < (Z * Q.card : ℝ)⁻¹ := by positivity
  have h := normalized_pos_smul (∑ x ∈ Q, (q x : Amb n)) hc
  change ‖mobMean Z Q q‖⁻¹ • mobMean Z Q q = meanDir q Q at h
  rw [← h]
  exact norm_normalized_sub_le _ _ (by simp)

private theorem axes_at_zero {n L j : ℕ} (K : StepRules) (β : ℝ)
    (b B : ℕ → ℝ) (p : ℝ≥0) (C : ℝ) (X : TorusChain)
    (axes : SpinMeanAxes (n := n) K L 1 0 j β b B p C X) (Y : Lattice) :
    SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) p (fun q =>
      spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none
        (q ⟨0, by omega⟩) -
      harmonic 1 (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y))) (C * spinNoise (b j)) := by
  let estimate (J : ℕ) : Prop :=
    SpinLpLe (X.locHistoryLaw (n := n) K.grid b β J) p (fun q =>
      spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B J)) X Y none
        (q ⟨0, by omega⟩) -
      harmonic 1 (q ⟨J, Nat.lt_succ_self J⟩ ((X.per J).proj Y))) (C * spinNoise (b J))
  have haxes₀ : estimate (0 + j) := (axes Y none).1
  exact (congrArg estimate (Nat.zero_add j)).mp haxes₀

/-- The direction error has twice the transverse mean moment budget. -/
theorem observed_moment {n L j t w : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (K : StepRules) (β : ℝ) (b B : ℕ → ℝ) (p : ℝ≥0) (C : ℝ)
    (hB₀ : 0 < B 0) (hB : 0 < B j)
    (ht : L ^ j ≤ towerSide L t j 0) (hw : L ^ j ≤ towerSide L w j 0)
    (axes : SpinMeanAxes (n := n) K L 1 0 j β b B p C
      (rectChain (towerSide L t j) (towerSide L w j))) :
    let X := rectChain (towerSide L t j) (towerSide L w j)
    ∀ a : X.Grp j,
      let corner := (((L ^ j * a.1.val : ℕ) : ZMod (towerSide L t j 0)),
        ((L ^ j * a.2.val : ℕ) : ZMod (towerSide L w j 0)))
      let μ := X.locHistoryLaw (n := n) K.grid b β j
      eLpNorm (fun q => meanDir (q ⟨0, by omega⟩) (square corner (L ^ j)) -
        (q ⟨j, Nat.lt_succ_self j⟩ a : Amb n)) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (2 * (C * spinNoise (b j))) := by
  intro X a corner μ
  let Y : Lattice := ![(a.1.val : ℤ), (a.2.val : ℤ)]
  let Z := spinAmplitude n 1 (B 0) (B j)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (div_pos hB hB₀) _
  have hproj : (X.per j).proj Y = a := by
    ext <;> simp [X, Y, Periods.square]
  have hcorner : (((((L ^ j : ℕ) : ℤ) * Y 0 : ℤ) : ZMod (towerSide L t j 0)),
      ((((L ^ j : ℕ) : ℤ) * Y 1 : ℤ) : ZMod (towerSide L w j 0))) = corner := by
    ext <;> simp [Y, corner]
  have haxes := axes_at_zero K β b B p C X axes Y

  let f : X.LocHistory j n → Amb n := fun q =>
    meanDir (q ⟨0, by omega⟩) (square corner (L ^ j)) -
      (q ⟨j, Nat.lt_succ_self j⟩ a : Amb n)
  let g : X.LocHistory j n → Tensor n 1 := fun q =>
    degreeOneIso n (mobMean Z (square corner (L ^ j)) (q ⟨0, by omega⟩)) -
      degreeOneIso n (q ⟨j, Nat.lt_succ_self j⟩ a : Amb n)
  have hg (q : X.LocHistory j n) :
      spinMeanHarmonic 1 0 (L ^ j) Z X Y none (q ⟨0, by omega⟩) -
        harmonic 1 (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y)) = g q := by
    rw [hproj, harmonic_one_eq]
    dsimp only [g, X]
    rw [harmonic_mean_eq (towerSide L t j) (towerSide L w j) Y ht hw, hcorner]
  have hge : SpinLpLe μ p g (C * spinNoise (b j)) := by
    have he : (fun q : X.LocHistory j n =>
      spinMeanHarmonic 1 0 (L ^ j) Z X Y none (q ⟨0, by omega⟩) -
        harmonic 1 (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y))) = g := funext hg
    change SpinLpLe μ p _ _ at haxes
    exact he ▸ haxes
  have hf : Measurable f := by
    have h0 : Measurable (fun q : X.LocHistory j n => q ⟨0, by omega⟩) :=
      measurable_pi_apply _
    have hj : Measurable (fun q : X.LocHistory j n => q ⟨j, Nat.lt_succ_self j⟩) :=
      measurable_pi_apply _
    exact ((measurable_meanDir _).comp h0).sub
      (continuous_subtype_val.measurable.comp ((measurable_pi_apply a).comp hj))
  have hcard : 0 < (square corner (L ^ j)).card := by
    rw [ScreenPairScore.square_card (Or.inr ht) (Or.inr hw)]
    exact pow_pos (pow_pos (NeZero.pos L) j) 2
  have hfg (q : X.LocHistory j n) : ‖f q‖ ≤ ‖(2 : ℝ) • g q‖ := by
    dsimp [f, g]
    rw [norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num, ← map_sub, LinearIsometryEquiv.norm_map]
    exact dir_bound _ hcard _ _ hZ
  change eLpNorm f (p : ℝ≥0∞) μ ≤ _
  calc
    _ ≤ eLpNorm ((2 : ℝ) • g) (p : ℝ≥0∞) μ :=
      eLpNorm_mono hf.aestronglyMeasurable hfg
    _ = ‖(2 : ℝ)‖ₑ * eLpNorm g (p : ℝ≥0∞) μ := eLpNorm_const_smul _ _ _ _
    _ ≤ ‖(2 : ℝ)‖ₑ * ENNReal.ofReal (C * spinNoise (b j)) :=
      mul_le_mul_of_nonneg_left hge.2 zero_le
    _ = _ := by
      rw [← ofReal_norm, show ‖(2 : ℝ)‖ = 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]

end SigmaModel.MobNested
