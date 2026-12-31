module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitProps.Law
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.SHF.LimitProps.MeanKernel
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The mean of a limit point, tested against compactly supported functions

For a reference limit point `Z`, `s < t` and `f ∈ C_c(ℝ² × ℝ²)`, `f ≥ 0`:
`E[∫ f dZ_{s,t}] = ∬ f(x,y) p_{t-s}(y-x) dx dy` (`mean_limit_test`).

Proof (Fatou and uniform integrability). Let `X_k = ∫ f d𝒵^{(k)}_{s,t}`, with mean
`m = ∬ f p_{t-s}` (`mean_lintegral_kernelFlow`). The test `f` is dominated by `A(x) B(y)` with
`A, B` bounded with compact support (`exists_dom`), so `E[X_k³] ≤ K` uniformly once `v_k ≤ 1`
(`cube_lintegral_kernelFlow_le`). For `M > 0`, `x ≤ min(x, M) + x³/M²` gives
`m - K/M² ≤ E[min(X_k, M)] ≤ m`. The truncation `min(·, M)` is a bounded continuous function of
the pairing, so `E[min(X_k, M)] → E[min(X, M)]` with `X = ∫ f dZ_{s,t}`. Hence
`m - K/M² ≤ E[min(X, M)] ≤ m`, and `M → ∞` (monotone convergence) gives `E[X] = m`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal CompactlySupported BoundedContinuousFunction

namespace KPZ.SHF.LimitProps

/-- A compactly supported test is dominated by `A(x) B(y)` with `A, B` bounded with compact
support. -/
theorem exists_dom (f : C_c(Plane × Plane, ℝ)) :
    ∃ A B : Plane → ℝ≥0∞, Measurable A ∧ Measurable B ∧ (∫⁻ x, A x ^ 2) ≠ ⊤ ∧
      (∫⁻ y, B y ^ 2) ≠ ⊤ ∧ (∀ T : ℝ, 0 < T → multiEnds A B T univ ≠ ⊤) ∧
      ∀ z, ENNReal.ofReal (f z) ≤ A z.1 * B z.2 := by
  obtain ⟨c, hc⟩ := (map_continuous f).bounded_above_of_compact_support f.hasCompactSupport
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set D := Metric.closedBall (0 : Plane) R
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDv : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  let A : Plane → ℝ≥0∞ := D.indicator fun _ => ENNReal.ofReal c
  let B : Plane → ℝ≥0∞ := D.indicator fun _ => 1
  have hA : Measurable A := measurable_const.indicator hD
  have hB : Measurable B := measurable_const.indicator hD
  have hsq (a : ℝ≥0∞) : (fun x => D.indicator (fun _ => a) x ^ 2) =
      D.indicator fun _ => a ^ 2 := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  refine ⟨A, B, hA, hB, ?_, ?_, fun T hT => ?_, fun z => ?_⟩
  · rw [hsq, lintegral_indicator_const hD]
    exact ENNReal.mul_ne_top (by simp) hDv
  · rw [hsq, lintegral_indicator_const hD]
    exact ENNReal.mul_ne_top (by simp) hDv
  · rw [multiEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine ne_top_of_le_ne_top (b := (∫⁻ z : Plane × Plane, A z.1 * B z.2) *
      ENNReal.ofReal (2 * Real.pi * T)⁻¹) ?_ ?_
    · have hprod : ∫⁻ z : Plane × Plane, A z.1 * B z.2 = (∫⁻ x, A x) * ∫⁻ y, B y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hA.aemeasurable hB.aemeasurable
      rw [hprod, lintegral_indicator_const hD, lintegral_indicator_const hD]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDv)
        (ENNReal.mul_ne_top ENNReal.one_ne_top hDv)) ENNReal.ofReal_ne_top
    · have hm : Measurable fun z : Plane × Plane => A z.1 * B z.2 :=
        (hA.comp measurable_fst).mul (hB.comp measurable_snd)
      rw [← lintegral_mul_const _ hm]
      exact lintegral_mono fun z => by
        gcongr
        exact heatKernel_le hT _
  · by_cases hz : z ∈ tsupport f
    · have hz' : ‖z‖ ≤ R := by simpa using hR hz
      have h₁ : z.1 ∈ D := by simpa [D] using (norm_fst_le z).trans hz'
      have h₂ : z.2 ∈ D := by simpa [D] using (norm_snd_le z).trans hz'
      simp only [A, B, indicator_of_mem h₁, indicator_of_mem h₂, mul_one]
      exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hc z))
    · rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero]
      exact zero_le

/-- `x ≤ min(x, M) + x³/M²`. -/
theorem le_min_add_cube (x : ℝ≥0∞) {M : ℝ} (hM : 0 < M) :
    x ≤ min x (ENNReal.ofReal M) + x ^ 3 / ENNReal.ofReal (M ^ 2) := by
  rcases le_total x (ENNReal.ofReal M) with h | h
  · rw [min_eq_left h]
    exact le_self_add
  · refine le_add_left ?_
    have hM2 : ENNReal.ofReal (M ^ 2) ≤ x ^ 2 := by
      rw [ENNReal.ofReal_pow hM.le]
      gcongr
    have hpos : ENNReal.ofReal (M ^ 2) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)]
    calc x * ENNReal.ofReal (M ^ 2) ≤ x * x ^ 2 := by gcongr
      _ = x ^ 3 := by ring

/-- The truncation `x ↦ min(max(x, 0), M)` as a bounded continuous function. -/
noncomputable def truncate (M : ℝ) (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (max x 0) M, by fun_prop⟩ M fun x y => by
    have hx : min (max x 0) M ∈ Icc 0 M := ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩
    have hy : min (max y 0) M ∈ Icc 0 M := ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩
    simpa using Real.dist_le_of_mem_Icc hx hy

theorem truncate_apply (M : ℝ) (hM : 0 ≤ M) (x : ℝ) : truncate M hM x = min (max x 0) M := rfl

/-- The truncation of a finite value in `ℝ≥0∞`. -/
theorem ofReal_truncate {x : ℝ≥0∞} (hx : x ≠ ⊤) {M : ℝ} (hM : 0 ≤ M) :
    ENNReal.ofReal (truncate M hM x.toReal) = min x (ENNReal.ofReal M) := by
  rw [truncate_apply, max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_min,
    ENNReal.ofReal_toReal hx]

/-- The mean of the truncation, through the lower integral. -/
theorem integral_truncate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) (hfin : ∀ᵐ ω ∂μ, X ω ≠ ⊤) {M : ℝ} (hM : 0 ≤ M) :
    ∫ ω, truncate M hM (X ω).toReal ∂μ = (∫⁻ ω, min (X ω) (ENNReal.ofReal M) ∂μ).toReal := by
  refine (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω =>
    (le_min (le_max_right _ _) hM : 0 ≤ min (max (X ω).toReal 0) M))
    ((truncate M hM).continuous.measurable.comp hX.ennreal_toReal).aestronglyMeasurable).trans ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with ω hω
  exact ofReal_truncate hω hM

/-- **The mean of a limit point**, for a nonnegative compactly supported continuous test. -/
public theorem mean_limit_test {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Flow Ω} (hZ : IsRefLimitPoint η P Z) {s t : ℝ} (hst : s < t)
    (f : C_c(Plane × Plane, ℝ)) (hf0 : ∀ z, 0 ≤ f z) :
    ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (f z) ∂(Z s t ω) ∂P =
      ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  obtain ⟨hZr, v, hv, hv0, N, hN⟩ := hZ
  set F : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (f z) with hF_def
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (map_continuous f).measurable
  set m := ∫⁻ z, F z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) with hm_def
  have hm : m ≠ ⊤ := lintegral_test_heat_ne_top f (sub_pos.2 hst)
  have hd (k : ℕ) : 0 < refCutoff (v k) := Real.exp_pos _
  let W (k : ℕ) := kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)
  let X (k : ℕ) (ω : N.Ω k) := ∫⁻ z, F z ∂(W k s t ω)
  let Y (ω : Ω) := ∫⁻ z, F z ∂(Z s t ω)
  have hX (k : ℕ) : Measurable (X k) :=
    measurable_lintegral_kernelFlow' η (N.white k).toIsWhiteNoise (hd k) (hv k).le hst hF
  have hY : Measurable Y := (Measure.measurable_lintegral hF).comp (hZr.measurable s t)
  have hEX (k : ℕ) : ∫⁻ ω, X k ω ∂N.P k = m :=
    mean_lintegral_kernelFlow η (N.white k).toIsWhiteNoise (hd k) (hv k).le hst hF
  have hXfin (k : ℕ) : ∀ᵐ ω ∂N.P k, X k ω ≠ ⊤ :=
    (ae_lt_top (hX k) (by rw [hEX k]; exact hm)).mono fun ω h => h.ne
  have hYfin (ω : Ω) : Y ω ≠ ⊤ := by
    have := hZr.locallyFinite s t hst ω
    exact ((map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
      (μ := Z s t ω)).lintegral_lt_top.ne
  -- the pairings are the real parts of the lower integrals
  let q : FlowTest := ⟨(s, t, f), hst⟩
  have hpW (k : ℕ) (ω : N.Ω k) : flowPairings (W k) q ω = (X k ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0)
      (map_continuous f).aestronglyMeasurable
  have hpZ (ω : Ω) : flowPairings Z q ω = (Y ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0)
      (map_continuous f).aestronglyMeasurable
  -- the uniform third moment
  obtain ⟨C, -, hcube⟩ := cube_lintegral_kernelFlow_le η
  obtain ⟨A, B, hA, hB, hA2, hB2, hAB, hdom⟩ := exists_dom f
  set K := ENNReal.ofReal (Real.exp (C * (t - s))) *
    ((∫⁻ x, A x ^ 2) * ∫⁻ y, B y ^ 2) ^ (3 / 2 : ℝ) with hK_def
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hA2 hB2))
  have hv1 : ∀ᶠ k in atTop, v k ≤ 1 :=
    (hv0.eventually (Iio_mem_nhds one_pos)).mono fun k h => h.le
  have hcubeX : ∀ᶠ k in atTop, ∫⁻ ω, X k ω ^ 3 ∂N.P k ≤ K := by
    filter_upwards [hv1] with k hk
    refine (lintegral_mono fun ω => ?_).trans (hcube (v k) (hv k) hk (N.Ω k) (N.P k) (N.ξ k)
      (N.white k) s t hst A B hA hB (hAB _ (sub_pos.2 hst)))
    exact pow_le_pow_left₀ zero_le (lintegral_mono fun z => hdom z) 3
  -- the truncated means
  have hlow : ∀ᶠ k in atTop, ∀ M : ℝ, 0 < M →
      m ≤ ∫⁻ ω, min (X k ω) (ENNReal.ofReal M) ∂N.P k + K / ENNReal.ofReal (M ^ 2) := by
    filter_upwards [hcubeX] with k hk M hM
    calc m = ∫⁻ ω, X k ω ∂N.P k := (hEX k).symm
      _ ≤ ∫⁻ ω, (min (X k ω) (ENNReal.ofReal M) + X k ω ^ 3 / ENNReal.ofReal (M ^ 2)) ∂N.P k :=
        lintegral_mono fun ω => le_min_add_cube _ hM
      _ = ∫⁻ ω, min (X k ω) (ENNReal.ofReal M) ∂N.P k +
          (∫⁻ ω, X k ω ^ 3 ∂N.P k) / ENNReal.ofReal (M ^ 2) := by
        rw [lintegral_add_left ((hX k).min measurable_const)]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ ((hX k).pow_const 3)]
      _ ≤ _ := by gcongr
  have hup (k : ℕ) (M : ℝ) : ∫⁻ ω, min (X k ω) (ENNReal.ofReal M) ∂N.P k ≤ m :=
    (lintegral_mono fun ω => min_le_left _ _).trans (hEX k).le
  -- passing to the limit
  have hlim (M : ℝ) (hM : 0 < M) :
      ∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P ≤ m ∧
      m ≤ ∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P + K / ENNReal.ofReal (M ^ 2) := by
    have ht := tendsto_integral_of_fddTendsto hN (fun _ : Fin 1 => q)
      ((truncate M hM.le).compContinuous ⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at ht
    have e₁ (k : ℕ) : ∫ ω, truncate M hM.le (flowPairings (W k) q ω) ∂N.P k =
        (∫⁻ ω, min (X k ω) (ENNReal.ofReal M) ∂N.P k).toReal := by
      simp_rw [hpW]
      exact integral_truncate (hX k) (hXfin k) hM.le
    have e₂ : ∫ ω, truncate M hM.le (flowPairings Z q ω) ∂P =
        (∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P).toReal := by
      simp_rw [hpZ]
      exact integral_truncate hY (Eventually.of_forall hYfin) hM.le
    have ht' : Tendsto (fun k => (∫⁻ ω, min (X k ω) (ENNReal.ofReal M) ∂N.P k).toReal) atTop
        (𝓝 (∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P).toReal) := by
      rw [← e₂]
      simp_rw [← e₁]
      exact ht
    have hfinY : ∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top
        ((lintegral_mono fun ω => min_le_right _ _).trans
          (by rw [lintegral_const, measure_univ, mul_one]))
    have hKM : K / ENNReal.ofReal (M ^ 2) ≠ ⊤ :=
      ENNReal.div_ne_top hK (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
    have hu : (∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P).toReal ≤ m.toReal :=
      le_of_tendsto ht' (Eventually.of_forall fun k =>
        ENNReal.toReal_mono hm (hup k M))
    have hl : m.toReal ≤ (∫⁻ ω, min (Y ω) (ENNReal.ofReal M) ∂P).toReal +
        (K / ENNReal.ofReal (M ^ 2)).toReal := by
      refine ge_of_tendsto (ht'.add_const _) ?_
      filter_upwards [hlow] with k hk
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hm (hup k M)) hKM]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hm (hup k M), hKM⟩)
        (hk M hM)
    refine ⟨(ENNReal.toReal_le_toReal hfinY hm).1 hu, ?_⟩
    rw [← ENNReal.toReal_add hfinY hKM] at hl
    exact (ENNReal.toReal_le_toReal hm (ENNReal.add_ne_top.2 ⟨hfinY, hKM⟩)).1 hl
  -- monotone convergence
  have hsup : ∫⁻ ω, Y ω ∂P = ⨆ n : ℕ, ∫⁻ ω, min (Y ω) (n : ℝ≥0∞) ∂P := by
    rw [← lintegral_iSup (fun n => hY.min measurable_const)
      (fun a b hab ω => min_le_min_left _ (Nat.cast_le.2 hab))]
    refine lintegral_congr fun ω => ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hn (n : ℕ) : ∫⁻ ω, min (Y ω) (n : ℝ≥0∞) ∂P = ∫⁻ ω, min (Y ω) (ENNReal.ofReal n) ∂P := by
    rw [ENNReal.ofReal_natCast]
  change ∫⁻ ω, Y ω ∂P = m
  refine le_antisymm ?_ ?_
  · rw [hsup]
    refine iSup_le fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [hn]
      exact (hlim n (Nat.cast_pos.2 hn0)).1
  · have hYm : ∫⁻ ω, Y ω ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top hm ?_
      rw [hsup]
      refine iSup_le fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · rw [hn]
        exact (hlim n (Nat.cast_pos.2 hn0)).1
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn1, hnε⟩ : ∃ n : ℕ, 0 < n ∧ K / ENNReal.ofReal ((n : ℝ) ^ 2) < ε := by
      have hεr : (0 : ℝ) < ε := hε
      obtain ⟨n, hn⟩ := exists_nat_gt (K.toReal / ε + 1)
      have hq : 0 ≤ K.toReal / ε := div_nonneg ENNReal.toReal_nonneg hεr.le
      have hn1 : (1 : ℝ) ≤ n := by linarith
      refine ⟨n, by exact_mod_cast (show (0 : ℝ) < n by linarith), ?_⟩
      rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hεr, div_lt_iff₀ (by positivity)]
      have h₁ : K.toReal < ε * n := by
        rw [← div_lt_iff₀' hεr]
        linarith
      have h₂ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h₂ hεr.le]
    calc m ≤ ∫⁻ ω, min (Y ω) (ENNReal.ofReal n) ∂P + K / ENNReal.ofReal ((n : ℝ) ^ 2) :=
          (hlim n (Nat.cast_pos.2 hn1)).2
      _ ≤ ∫⁻ ω, Y ω ∂P + ε := by
        gcongr
        exact min_le_left _ _

end KPZ.SHF.LimitProps
