module

public import SigmaModel.Statements.Spin.VarianceAssembly

public import SigmaModel.Statements.Spin.Inverse
public import SigmaModel.Statements.Model.HarmonicNorm
public import SigmaModel.Statements.Spin.Means
public import SigmaModel.Statements.Spin.VarianceSum
public import SigmaModel.Statements.Spin.Output
public import SigmaModel.Statements.Spin.Errors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Assembly steps for the predictions, means and variance

p.spin.prediction (L3514–L3518), p.spin.means (L3619–L3642),
t.spin.variance (L3796–L3802) and e.spin.flow (L3351–L3356).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

/-- Joint measurability of the actual series from the background theorem. -/
theorem spin_inverse_measurable (h : Bg.GaussianNeumannMeasurable.Stmt.{0, 0}) :
    SpinInverseMeasurable.Stmt := by
  classical
  intro Ω I _ _ _ P m W f J hm hf hW
  have terms := @h Ω I _ _ _ P m f (fun a z i => Bg.coordDeriv i (W a) z) hm hf hW
  apply measurable_pi_iff.mpr
  intro i
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_iff.mp (terms j).2) i

/-- The pathwise telescope in L3516. No probabilistic premises are needed. -/
theorem spin_prediction_telescope {E : Type} [AddCommGroup E] [Module ℝ E]
    (F : ℕ → E) (a : ℕ → ℝ) (j : ℕ) :
    F 0 =
      (∏ i ∈ Finset.range j, a i) • F j +
      ∑ i ∈ Finset.range j, (∏ h ∈ Finset.range i, a h) • (F i - a i • F (i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_smul, smul_sub]
    calc
      F 0 = (∏ i ∈ Finset.range j, a i) • F j +
          ∑ i ∈ Finset.range j, (∏ h ∈ Finset.range i, a h) • (F i - a i • F (i + 1)) := ih
      _ = _ := by abel

/-- L3630, the pointwise passage from the longitudinal and transverse estimates to length. -/
theorem spin_mean_length {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v e : E) (he : ‖e‖ = 1) :
    |‖v‖ - 1| ≤ 2 * |inner ℝ v e - 1| + ‖v - e‖ ^ 2 := by
  have hs := norm_sub_sq_real v e
  rw [he, one_pow] at hs
  have hEq : (‖v‖ - 1) * (‖v‖ + 1) = 2 * (inner ℝ v e - 1) + ‖v - e‖ ^ 2 := by
    linarith
  calc
    |‖v‖ - 1| ≤ |‖v‖ - 1| * (‖v‖ + 1) := by
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg v])
    _ = |2 * (inner ℝ v e - 1) + ‖v - e‖ ^ 2| := by
      rw [← hEq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + 1)]
    _ ≤ 2 * |inner ℝ v e - 1| + ‖v - e‖ ^ 2 := by
      have habs : |‖v - e‖ ^ 2| = ‖v - e‖ ^ 2 := abs_of_nonneg (by positivity)
      have h := abs_add_le (2 * (inner ℝ v e - 1)) (‖v - e‖ ^ 2)
      rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)), habs] at h

/-- The moment form of L3630. This turns the estimates of the two axes into
the length clause using the full estimate at twice the required moment. -/
theorem spin_mean_length_moment {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p)
    (V U : Ω → E) (hV : StronglyMeasurable V) (hu : ∀ x, ‖U x‖ = 1)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hful : SpinLpLe μ (2 * p) (V - U) A)
    (hpar : SpinLpLe μ p (fun x => inner ℝ (V x) (U x) - 1) C) :
    SpinLpLe μ p (fun x => ‖V x‖ - 1) (2 * C + A ^ 2) := by
  let f := fun x => inner ℝ (V x) (U x) - 1
  let g := fun x => ‖(V - U) x‖ ^ (2 : ℕ)
  have hf : StronglyMeasurable f := hpar.1
  have hlen : StronglyMeasurable (fun x => ‖V x‖ - 1) :=
    hV.norm.sub stronglyMeasurable_const
  refine ⟨hlen, ?_⟩
  have hmono : eLpNorm (fun x => ‖V x‖ - 1) (p : ℝ≥0∞) μ ≤
      eLpNorm ((2 : ℝ) • (fun x => ‖f x‖) + g) (p : ℝ≥0∞) μ := by
    apply eLpNorm_mono_real hlen.aestronglyMeasurable
    intro x
    exact spin_mean_length (V x) (U x) (hu x)
  have htri := eLpNorm_add_le (f := (2 : ℝ) • fun x => ‖f x‖) (g := g) (μ := μ)
    (show (1 : ℝ≥0∞) ≤ p by exact_mod_cast hp)
  have hpow : eLpNorm g (p : ℝ≥0∞) μ =
      eLpNorm (V - U) ((2 * p : ℝ≥0) : ℝ≥0∞) μ ^ 2 := by
    simpa only [g, Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat,
      ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm] using
      (eLpNorm_norm_rpow (V - U) hful.1.aestronglyMeasurable
        (show (0 : ℝ) < 2 by norm_num) :
        eLpNorm (fun x => ‖(V - U) x‖ ^ (2 : ℝ)) (p : ℝ≥0∞) μ = _)
  refine hmono.trans (htri.trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_norm _ hf.aestronglyMeasurable, hpow,
    ENNReal.ofReal_add (by positivity : 0 ≤ 2 * C) (sq_nonneg A),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)), ENNReal.ofReal_pow hA]
  simp only [Real.enorm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
  have h₁ := hpar.2
  have h₂ := hful.2
  gcongr

/-- Assemble the length clause of p.spin.means/i from the two axis estimates
on the same history and the normalization of the harmonic. -/
theorem spin_mean_closeness_assembly (h : SpinMeanAxisMoments.Stmt)
    (hH : HarmonicNorm.Stmt) : SpinMeanCloseness.Stmt := by
  intro n hn φ hφ F
  obtain ⟨L₀, hL₀, hL⟩ := h n hn φ hφ F
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hLL hd K σpoly A P D H M₀ hA l p hl hp
  obtain ⟨C', P₀, hC, hP₀, hper⟩ := hL L hLL hd K σpoly A P D H M₀ hA l p hl hp
  let Q := 2 * C' + C' ^ 2
  have hCQ : C' ≤ Q := by
    dsimp [Q]
    linarith [sq_nonneg C']
  refine ⟨Q, P₀, hC.trans_le hCQ, hP₀, ?_⟩
  intro Pper hPper
  obtain ⟨b₀, hb₀, hdata⟩ := hper Pper hPper
  refine ⟨b₀, hb₀, ?_⟩
  intro N β b B Y₀ κ C s hsetup k m hj hB t w _ _ j X hX hmargin
  have hmoment := hdata N β b B Y₀ κ C hsetup k m hj hB t w hX hmargin
  change SpinMeanAxes (n := n) K L l k m β b B p C' X ∧
    SpinMeanAxes (n := n) K L l k m β b B (2 * p) C' X at hmoment
  refine ⟨?_, ?_⟩
  · intro Y line
    obtain ⟨h₁, h₂⟩ := hmoment.1 Y line
    refine ⟨⟨h₁.1, h₁.2.trans ?_⟩, ⟨h₂.1, h₂.2.trans ?_⟩⟩
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCQ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCQ (sq_nonneg _))
  · intro Y line
    let i : Fin (j + 1) := ⟨k, by dsimp [j]; omega⟩
    let J : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
    let Z := spinAmplitude n l (B k) (B j)
    let V := fun q : X.LocHistory j n => spinMeanHarmonic l k (L ^ m) Z X Y line (q i)
    let U := fun q : X.LocHistory j n => harmonic l (q J ((X.per j).proj Y) : Amb n)
    let μ := X.locHistoryLaw (n := n) K.grid b β j
    let g := spinNoise (b j)
    have hful : SpinLpLe μ (2 * p) (V - U) (C' * g) := (hmoment.2 Y line).1
    have hpar : SpinLpLe μ p (fun x => inner ℝ (V x) (U x) - 1) (C' * g ^ 2) :=
      (hmoment.1 Y line).2
    have hU : StronglyMeasurable U := by
      have hq : Measurable (fun q : X.LocHistory j n => (q J ((X.per j).proj Y) : Amb n)) := by
        fun_prop
      exact ((measurable_harmonic l).comp hq).stronglyMeasurable
    have hV : StronglyMeasurable V := by
      simpa using hful.1.add hU
    have hu (x : X.LocHistory j n) : ‖U x‖ = 1 :=
      (hH n l (by omega) hl (x J ((X.per j).proj Y))).2
    convert spin_mean_length_moment μ p hp V U hV hu (C' * g) (C' * g ^ 2)
      (mul_nonneg hC.le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (mul_nonneg hC.le (sq_nonneg _)) hful hpar using 1
    dsimp [Q, g]
    ring

/-- Combine the two descendant estimates, which have different downstream users. -/
theorem spin_means_assembly (h₁ : SpinMeanAxisMoments.Stmt) (hH : HarmonicNorm.Stmt)
    (h₂ : SpinMeanLinearComparison.Stmt) : SpinMeans.Stmt :=
  ⟨spin_mean_closeness_assembly h₁ hH, h₂⟩

/-- p.spin.div, L3305–L3317. The perturbation, transfer and output
bounds serve distinct uses. -/
def SpinLocalPrediction.Stmt : Prop :=
  SpinAuxPotentialBound.Stmt ∧ SpinDivergenceTransfer.Stmt ∧ SpinOutputRegular.Stmt

/-- l.spin.contraction, L3419–L3432. -/
def SpinContraction.Stmt : Prop := SpinCentredContraction.Stmt ∧ SpinContractionSource.Stmt

/-- l.spin.errors, L3556–L3567. -/
def SpinErrors.Stmt : Prop := SpinErrorFields.Stmt ∧ SpinGroupedErrors.Stmt

/-- The weak identity annihilates constants, as used at L3317 and L3537–L3539. -/
theorem spin_weak_mean_zero {X : Type} [Fintype X] {n : ℕ} (μ : Measure (Config X n))
    (U : Config X n → X → Amb n) (f : Config X n → ℝ)
    (h : SpinWeakDivergence μ U f) : (∫ q, f q ∂μ) = 0 := by
  have test : SpinCOne (fun _ : X → Amb n => (1 : ℝ)) :=
    ⟨Set.univ, isOpen_univ, contDiff_const.contDiffOn, fun _ => Set.mem_univ _⟩
  simpa using (h.2.2.2 _ test).2.2.symm

/-- t.spin.variance (L3652–L3659, proof L3740–L3802) with the setup supplied by Drift. -/
theorem spin_variance_from_regular (hSetup : RegularSetupExists.Stmt)
    (hMargin : LocFullPeriodMargin.Stmt) (hSum : SpinVarianceAccumulation.Stmt)
    (hImages : SpinVarianceImages.Stmt) (hRows : SpinCommonRows.Stmt)
    (hPlane : SpinPlanarDecomposition.Stmt) (hTail : SpinPlanarRemainder.Stmt)
    (hFourier : SpinMinusIntegrable.Stmt) (hTrace : TraceRows.Stmt)
    (hCov : Covariance.Stmt) (hRot : Bg.CondLawRotation.Stmt) : SpinVariance.Stmt :=
  spin_variance_assembly (spin_setup_exists hSetup) hMargin hSum hImages hRows hPlane hTail
    hFourier hTrace hCov hRot

end SigmaModel


