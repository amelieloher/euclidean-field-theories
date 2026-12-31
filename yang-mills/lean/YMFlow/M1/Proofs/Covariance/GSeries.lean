module

public import YMFlow.M1.Proofs.Covariance.Series
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: absolutely summable series of the coordinates of a Gaussian field

For a centred Gaussian field `Y` with bounded variances and an absolutely summable family `u`,
`W = Σ_e u_e ⟨t_a, Y_e⟩` converges absolutely almost surely, is centred and square integrable, and
`E[W²] = Σ_{e,e'} u_e u_{e'} Γ(e,a;e',a)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped ENNReal Topology

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A series of measurable functions with summable `L¹` norms is integrable. -/
theorem integrable_tsum_of_lintegral {ι : Type} [Countable ι] {F : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (F i)) (hF : ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂P ≠ ∞) :
    Integrable (fun ω => ∑' i, F i ω) P := by
  refine ⟨(Measurable.tsum hmeas).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ ω, ‖∑' i, F i ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' i, ‖F i ω‖ₑ ∂P :=
        lintegral_mono fun ω => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂P := lintegral_tsum fun i => (hmeas i).enorm.aemeasurable
    _ < ∞ := lt_top_iff_ne_top.2 hF

/-- A series of measurable functions with summable `L¹` norms converges absolutely almost surely. -/
theorem ae_summable_of_lintegral {ι : Type} [Countable ι] {F : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (F i)) (hF : ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Summable fun i => |F i ω| := by
  have h1 : ∫⁻ ω, ∑' i, ‖F i ω‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum fun i => (hmeas i).enorm.aemeasurable]
    exact hF
  have h2 := ae_lt_top (f := fun ω => ∑' i, ‖F i ω‖ₑ)
    (Measurable.tsum fun i => (hmeas i).enorm) h1
  filter_upwards [h2] with ω hω
  have := (tsum_enorm_ne_top_iff_summable_norm).1 hω.ne
  simpa using this

/-- `∫ |y_e y_{e'}| ≤ D`. -/
theorem integral_abs_mul_le [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {D : ℝ} (hD : ∀ e a, Γ (e, a) (e, a) ≤ D)
    (e e' : Link ℤ) (a a' : LieIdx N) :
    ∫ ω, |Lib.Misc.yc Y e a ω * Lib.Misc.yc Y e' a' ω| ∂P ≤ D := by
  have h1 : Integrable (fun ω => Lib.Misc.yc Y e a ω * Lib.Misc.yc Y e' a' ω) P :=
    (Lib.Misc.yc_memLp hY e a).integrable_mul (Lib.Misc.yc_memLp hY e' a')
  have h2 : Integrable (fun ω => Lib.Misc.yc Y e a ω ^ 2) P := (Lib.Misc.yc_memLp hY e a).integrable_sq
  have h3 : Integrable (fun ω => Lib.Misc.yc Y e' a' ω ^ 2) P := (Lib.Misc.yc_memLp hY e' a').integrable_sq
  have h4 : ∫ ω, Lib.Misc.yc Y e a ω ^ 2 ∂P = Γ (e, a) (e, a) := by
    have := Lib.Misc.yc_second hY e e a a
    simpa [sq] using this
  have h5 : ∫ ω, Lib.Misc.yc Y e' a' ω ^ 2 ∂P = Γ (e', a') (e', a') := by
    have := Lib.Misc.yc_second hY e' e' a' a'
    simpa [sq] using this
  calc ∫ ω, |Lib.Misc.yc Y e a ω * Lib.Misc.yc Y e' a' ω| ∂P
      ≤ ∫ ω, (Lib.Misc.yc Y e a ω ^ 2 + Lib.Misc.yc Y e' a' ω ^ 2) / 2 ∂P := by
        refine integral_mono h1.abs ((h2.add h3).div_const 2) fun ω => ?_
        simp only
        rw [abs_mul]
        nlinarith [sq_abs (Lib.Misc.yc Y e a ω), sq_abs (Lib.Misc.yc Y e' a' ω), sq_nonneg (|Lib.Misc.yc Y e a ω| - |Lib.Misc.yc Y e' a' ω|)]
    _ = (Γ (e, a) (e, a) + Γ (e', a') (e', a')) / 2 := by
        rw [integral_div, integral_add h2 h3, h4, h5]
    _ ≤ D := by linarith [hD e a, hD e' a']

/-- The weighted series of the coordinates of a Gaussian field: the first and second moments. -/
theorem gauss_series [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {D : ℝ} (hD : ∀ e a, Γ (e, a) (e, a) ≤ D) (a : LieIdx N)
    {u : Link ℤ → ℝ} (hu : Summable fun e => |u e|) :
    (∀ᵐ ω ∂P, Summable fun e => |u e * Lib.Misc.yc Y e a ω|) ∧
    Integrable (fun ω => ∑' e, u e * Lib.Misc.yc Y e a ω) P ∧
    ∫ ω, ∑' e, u e * Lib.Misc.yc Y e a ω ∂P = 0 ∧
    MemLp (fun ω => ∑' e, u e * Lib.Misc.yc Y e a ω) 2 P ∧
    ∫ ω, (∑' e, u e * Lib.Misc.yc Y e a ω) ^ 2 ∂P =
      ∑' z : Link ℤ × Link ℤ, u z.1 * u z.2 * Γ (z.1, a) (z.2, a) := by
  have hmeas : ∀ e, Measurable (fun ω => u e * Lib.Misc.yc Y e a ω) := fun e =>
    (Lib.Misc.measurable_yc hY.1 e a).const_mul _
  have hDnn : 0 ≤ D := le_trans (by
    have := Lib.Misc.yc_second hY 0 0 a a
    have h0 : 0 ≤ ∫ ω, Lib.Misc.yc Y 0 a ω * Lib.Misc.yc Y 0 a ω ∂P := integral_nonneg fun ω => mul_self_nonneg _
    linarith) (hD 0 a)
  -- first moments
  have hL1 : ∀ e, ∫⁻ ω, ‖u e * Lib.Misc.yc Y e a ω‖ₑ ∂P ≤ ENNReal.ofReal (|u e| * Real.sqrt D) := by
    intro e
    have h := coord_eLpNorm_le hY hD e a
    rw [eLpNorm_one_eq_lintegral_enorm] at h
    calc ∫⁻ ω, ‖u e * Lib.Misc.yc Y e a ω‖ₑ ∂P = ∫⁻ ω, ‖u e‖ₑ * ‖Lib.Misc.yc Y e a ω‖ₑ ∂P := by
          simp only [enorm_mul]
      _ = ‖u e‖ₑ * ∫⁻ ω, ‖Lib.Misc.yc Y e a ω‖ₑ ∂P := lintegral_const_mul' _ _ enorm_ne_top
      _ ≤ ENNReal.ofReal |u e| * ENNReal.ofReal (Real.sqrt D) := by
          refine mul_le_mul' ?_ h
          exact ((Real.enorm_eq_ofReal_abs _)).le
      _ = ENNReal.ofReal (|u e| * Real.sqrt D) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
  have hsumL1 : ∑' e, ∫⁻ ω, ‖u e * Lib.Misc.yc Y e a ω‖ₑ ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hL1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun e => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (hu.mul_right _)]
    exact ENNReal.ofReal_ne_top
  have hint1 : ∀ e, Integrable (fun ω => u e * Lib.Misc.yc Y e a ω) P := fun e =>
    ((Lib.Misc.yc_memLp hY e a).integrable (by norm_num)).const_mul _
  refine ⟨?_, integrable_tsum_of_lintegral hmeas hsumL1, ?_, ?_, ?_⟩
  · filter_upwards [ae_summable_of_lintegral hmeas hsumL1] with ω hω using hω
  · -- the mean
    have hsn : Summable fun e => ∫ ω, ‖u e * Lib.Misc.yc Y e a ω‖ ∂P := by
      refine Summable.of_nonneg_of_le (fun e => integral_nonneg fun ω => norm_nonneg _)
        (fun e => ?_) (hu.mul_right (Real.sqrt D))
      have := hL1 e
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hint1 e)] at this
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).1 this
    rw [← integral_tsum_of_summable_integral_norm hint1 hsn]
    have : ∀ e, ∫ ω, u e * Lib.Misc.yc Y e a ω ∂P = 0 := fun e => by
      rw [integral_const_mul, yc_integral hY e a, mul_zero]
    simp [this]
  all_goals
    have hae := ae_summable_of_lintegral hmeas hsumL1
    set F : Link ℤ × Link ℤ → Ω → ℝ := fun z ω => (u z.1 * Lib.Misc.yc Y z.1 a ω) * (u z.2 * Lib.Misc.yc Y z.2 a ω)
      with hFdef
    have hFmeas : ∀ z, Measurable (F z) := fun z => (hmeas z.1).mul (hmeas z.2)
    have hFint : ∀ z, Integrable (F z) P := fun z =>
      (((Lib.Misc.yc_memLp hY z.1 a).const_mul (u z.1)).integrable_mul ((Lib.Misc.yc_memLp hY z.2 a).const_mul (u z.2)))
    have hFn : ∀ z, ∫ ω, ‖F z ω‖ ∂P ≤ |u z.1| * |u z.2| * D := by
      intro z
      have : ∀ ω, ‖F z ω‖ = |u z.1| * |u z.2| * |Lib.Misc.yc Y z.1 a ω * Lib.Misc.yc Y z.2 a ω| := fun ω => by
        simp only [hFdef, Real.norm_eq_abs, abs_mul]
        ring
      simp only [this]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_mul_le hY hD z.1 z.2 a a)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsumF : Summable fun z : Link ℤ × Link ℤ => |u z.1| * |u z.2| * D :=
      (Summable.mul_of_nonneg hu hu (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right D
    have hsnF : Summable fun z => ∫ ω, ‖F z ω‖ ∂P :=
      Summable.of_nonneg_of_le (fun z => integral_nonneg fun ω => norm_nonneg _) hFn hsumF
    have hlF : ∑' z, ∫⁻ ω, ‖F z ω‖ₑ ∂P ≠ ∞ := by
      have h1 : ∀ z, ∫⁻ ω, ‖F z ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖F z ω‖ ∂P) := fun z =>
        (ofReal_integral_norm_eq_lintegral_enorm (hFint z)).symm
      simp only [h1]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal (hFn z))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (mul_nonneg (abs_nonneg _)
        (abs_nonneg _)) hDnn) hsumF]
      exact ENNReal.ofReal_ne_top
    have hsq : (fun ω => (∑' e, u e * Lib.Misc.yc Y e a ω) ^ 2) =ᵐ[P] fun ω => ∑' z, F z ω := by
      filter_upwards [hae] with ω hω
      have hs : Summable fun e => ‖u e * Lib.Misc.yc Y e a ω‖ := by simpa using hω
      rw [sq, tsum_mul_tsum_of_summable_norm hs hs]
    have hIntF := integrable_tsum_of_lintegral hFmeas hlF
  · exact (memLp_two_iff_integrable_sq (Measurable.tsum hmeas).aestronglyMeasurable).2
      (hIntF.congr hsq.symm)
  · rw [integral_congr_ae hsq, ← integral_tsum_of_summable_integral_norm hFint hsnF]
    refine tsum_congr fun z => ?_
    simp only [hFdef]
    have : ∀ ω, u z.1 * Lib.Misc.yc Y z.1 a ω * (u z.2 * Lib.Misc.yc Y z.2 a ω) =
        (u z.1 * u z.2) * (Lib.Misc.yc Y z.1 a ω * Lib.Misc.yc Y z.2 a ω) := fun ω => by ring
    simp only [this]
    rw [integral_const_mul, Lib.Misc.yc_second hY]

end YMFlow.M1.Covariance
