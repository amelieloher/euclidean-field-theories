module

public import SigmaModel.Proofs.Mob.MeanCloseness.Geometry
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! From Spin mean lengths and axis moments to MobMeanCloseness, L5273 and L5282. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobMeanProof

noncomputable section

/-- A single descendant mean and its comparison to the observed spin. -/
theorem mean_axis_bounds {n L j : ℕ} {K : StepRules} {β : ℝ} {b B : ℕ → ℝ}
    {p : ℝ≥0} {C : ℝ} {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (ht : L ^ j ≤ t 0) (hw : L ^ j ≤ w 0)
    (hB₀ : B 0 = β) (hZ : 0 < mobAmplitude n β (B j))
    (Y : Lattice)
    (haxes : SpinMeanAxes (n := n) K L 1 0 j β b B p C (rectChain t w))
    (hlength : SpinLpLe ((rectChain t w).locHistoryLaw (n := n) K.grid b β j) p
      (fun q => ‖spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j))
        (rectChain t w) Y none (q 0)‖ - 1) (C * spinNoise (b j) ^ 2)) :
    let X := rectChain t w
    let μ := X.locHistoryLaw (n := n) K.grid b β j
    let Q := square ((X.per 0).proj (fun i => (L ^ j : ℕ) * Y i)) (L ^ j)
    let Z := mobAmplitude n β (B j)
    eLpNorm (fun q => mobMean Z Q (q 0) - meanDir (q 0) Q) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (C * spinNoise (b j) ^ 2) ∧
    eLpNorm (fun q => meanDir (q 0) Q - (q (Fin.last j) ((X.per j).proj Y) : Amb n))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2 * (C * spinNoise (b j))) := by
  dsimp only
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β j
  let Q := square ((X.per 0).proj (fun i => (L ^ j : ℕ) * Y i)) (L ^ j)
  let Z := mobAmplitude n β (B j)
  let V (q : X.LocHistory j n) := mobMean Z Q (q 0)
  let U (q : X.LocHistory j n) : Amb n := q (Fin.last j) ((X.per j).proj Y)
  let e (q : X.LocHistory j n) := meanDir (q 0) Q
  let I := CostAngleChord.degreeOneIso n
  have hv : ∀ q : X.LocHistory j n,
      spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none (q 0) =
      I (V q) := by
    intro q
    rw [hB₀]
    exact harmonic_mean_eq ht hw Y Z (q 0)
  have hV : Measurable V := (measurable_mobMean _ _).comp (measurable_pi_apply _)
  have hU : Measurable U := by
    dsimp [U]
    fun_prop
  have he : Measurable e := (measurable_meanDir _).comp (measurable_pi_apply _)
  have hlen : eLpNorm (fun q => ‖V q‖ - 1) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (C * spinNoise (b j) ^ 2) := by
    have h := hlength.2
    change eLpNorm (fun q : X.LocHistory j n =>
      ‖spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none (q 0)‖ - 1)
      _ μ ≤ _ at h
    rw [show (fun q : X.LocHistory j n =>
        ‖spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none (q 0)‖ - 1) =
        (fun q => ‖V q‖ - 1) by funext q; rw [hv, I.norm_map]] at h
    exact h
  have haxis : eLpNorm (V - U) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (C * spinNoise (b j)) := by
    let P (k : ℕ) : Prop := eLpNorm (fun q : X.LocHistory k n =>
      spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B k)) X Y none (q 0) -
        harmonic 1 (q (Fin.last k) ((X.per k).proj Y))) (p : ℝ≥0∞)
      (X.locHistoryLaw K.grid b β k) ≤ ENNReal.ofReal (C * spinNoise (b k))
    have h₀ : P (0 + j) := (haxes Y none).1.2
    have h : P j := by simpa only [Nat.zero_add] using h₀
    dsimp only [P] at h
    have heq : (fun q : X.LocHistory j n =>
        spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none (q 0) -
        harmonic 1 (q (Fin.last j) ((X.per j).proj Y))) = fun q => I (V q - U q) := by
      funext q
      rw [hv, CostAngleChord.harmonic_one_eq, map_sub]
    rw [heq] at h
    refine (eLpNorm_congr_norm_ae ((hV.sub hU).aestronglyMeasurable)
      (I.continuous.measurable.comp (hV.sub hU)).aestronglyMeasurable
      (.of_forall fun q => (I.norm_map (V q - U q)).symm)).trans_le h
  have hed (q : X.LocHistory j n) : e q = ‖V q‖⁻¹ • V q :=
    dir_eq_normalized_mean hZ Q (q 0)
  change eLpNorm (V - e) _ μ ≤ _ ∧ eLpNorm (e - U) _ μ ≤ _
  refine ⟨?_, ?_⟩
  · refine (eLpNorm_mono_real ((hV.sub he).aestronglyMeasurable)
      (g := fun q => |‖V q‖ - 1|) ?_).trans ?_
    · intro q
      change ‖V q - e q‖ ≤ |‖V q‖ - 1|
      rw [hed]
      exact norm_sub_normalized_le _
    · rw [show (fun q => |‖V q‖ - 1|) = fun q => ‖‖V q‖ - 1‖ by simp]
      have hf : Measurable (fun q => ‖V q‖ - 1) := hV.norm.sub measurable_const
      rwa [eLpNorm_norm _ hf.aestronglyMeasurable]
  · refine (eLpNorm_mono_real ((he.sub hU).aestronglyMeasurable)
      (g := (2 : ℝ) • fun q => ‖V q - U q‖) ?_).trans ?_
    · intro q
      change ‖e q - U q‖ ≤ 2 * ‖V q - U q‖
      rw [hed]
      exact norm_normalized_sub_le _ _ (by simp [U])
    · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      change ENNReal.ofReal 2 * eLpNorm (fun q => ‖(V - U) q‖) _ μ ≤ _
      rw [eLpNorm_norm _ (hV.sub hU).aestronglyMeasurable, ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_right haxis _

end

end SigmaModel.MobMeanProof
