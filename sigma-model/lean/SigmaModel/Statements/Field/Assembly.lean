module

public import SigmaModel.Statements.Main
public import SigmaModel.Statements.Bg.Lattice.PlaneHeat
public import SigmaModel.Statements.Bg.Laws.PathCalculus
public import SigmaModel.Statements.Bg.Paths.Isonormal
public import SigmaModel.Statements.Bg.Process.Torus
public import SigmaModel.Statements.Field.LimitLaws
public import SigmaModel.Statements.Field.LimitPaths
public import SigmaModel.Statements.Field.Rates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # t.field and u.model.kernel-l2 (L495–L525, L8146–L8153, L8308–L8314)

Assemble the fixed Theorem G from the process, the field versions and the two rate
statements. The main statement uses one cutoff at a time.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace SigmaModel

/-- u.model.kernel-l2 (L499–L504), the space-time L² claim in Theorem G for smooth tests of
compact support, from the background estimate of the anchored heat profile. -/
private theorem memLp_limitKernel (past : Bg.PlaneHeatPast.Stmt) {h : E2 → ℝ}
    (hh : IsAnchorWeight h) {t : ℝ} (ht : 0 ≤ t) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E2)) := by
  have hhc : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_contra hn
      exact hx (hh.support x (not_le.mp hn))
  have key : ∀ g : E2 → ℝ, Continuous g → HasCompactSupport g →
      Integrable g ∧ MemLp g 2 volume ∧ Integrable fun x => ‖x‖ * |g x| := fun g hg hgc =>
    ⟨hg.integrable_of_hasCompactSupport hgc, hg.memLp_of_hasCompactSupport hgc,
      (continuous_norm.mul hg.abs).integrable_of_hasCompactSupport hgc.abs.mul_left⟩
  obtain ⟨f₁, f₂, f₃⟩ := key f hf.continuous hc
  obtain ⟨h₁, h₂, h₃⟩ := key h hh.smooth.continuous hhc
  obtain ⟨C, -, H⟩ := past t ht
  exact (H f h f₁ h₁ f₂ h₂ hh.integral _ (by positivity)
    ((f₃.add h₃).congr (ae_of_all _ fun x => (mul_add _ _ _).symm)) le_rfl t ht le_rfl).1

theorem limitData_of_isonormal (noise : Bg.Isonormal.Stmt) (n : ℕ) (hn : 0 < n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W := by
  obtain ⟨Ω, hΩ, P, E, W, hp, hE, hLaw, hW, _, _, _, hChar⟩ := noise n hn
  exact ⟨Ω, hΩ, P, hp, E, W, hE, hLaw, fun g hg => (hW g hg).1, hChar⟩

private theorem integral_sub_le_of_coupled {A S : Type*} [MetricSpace A] [MetricSpace S]
    [MeasurableSpace A] [MeasurableSpace S] [BorelSpace A] [BorelSpace S]
    [SecondCountableTopology A] [SecondCountableTopology S]
    {μ ν : ProbabilityMeasure (A × S)} {c : ℝ}
    (hc : CoupledWithin (μ : Measure (A × S)) (ν : Measure (A × S)) c)
    {f : A × S → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hb : ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) :
    ‖(∫ x, f x ∂(μ : Measure (A × S))) - (∫ x, f x ∂(ν : Measure (A × S)))‖ ≤
      (L : ℝ) * |c| := by
  obtain ⟨π, D, hfst, hsnd, hmeas, hD, hcost⟩ := hc
  have hπ : IsProbabilityMeasure π :=
    ⟨by simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
      congrArg (fun p : Measure (A × S) => p Set.univ) hfst⟩
  let G : BoundedContinuousFunction (A × S) ℝ := ⟨⟨f, hf.continuous⟩, hb⟩
  rw [← hfst, ← hsnd, integral_map measurable_fst.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hf.continuous.aestronglyMeasurable]
  let g := fun p : (A × S) × (A × S) => f p.1 - f p.2
  have hg : AEStronglyMeasurable g π :=
    ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd))
      |>.aestronglyMeasurable
  have hG : Integrable (G : A × S → ℝ) (π.map Prod.fst) := G.integrable _
  have hG' : Integrable (G : A × S → ℝ) (π.map Prod.snd) := G.integrable _
  have h₁ : Integrable (fun p : (A × S) × (A × S) => f p.1) π :=
    hG.comp_measurable measurable_fst
  have h₂ : Integrable (fun p : (A × S) × (A × S) => f p.2) π :=
    hG'.comp_measurable measurable_snd
  rw [← integral_sub h₁ h₂]
  change ‖∫ p, g p ∂π‖ ≤ _
  have hsq : ∀ᵐ p ∂π, ‖g p‖ₑ ^ (2 : ℝ) ≤ (L : ℝ≥0∞) ^ 2 * D p := by
    filter_upwards [hD] with p hp
    have hh := hf.edist_le_mul p.1 p.2
    have he : edist p.1 p.2 ^ 2 ≤
        edist p.1.1 p.2.1 ^ 2 + edist p.1.2 p.2.2 ^ 2 := by
      change max (edist p.1.1 p.2.1) (edist p.1.2 p.2.2) ^ 2 ≤ _
      rcases le_total (edist p.1.1 p.2.1) (edist p.1.2 p.2.2) with h | h
      · rw [max_eq_right h]
        exact le_add_self
      · rw [max_eq_left h]
        exact le_self_add
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
    calc
      ‖g p‖ₑ ^ 2 ≤ ((L : ℝ≥0∞) * edist p.1 p.2) ^ 2 := by
        apply pow_le_pow_left'
        change edist (f p.1) (f p.2) ≤ _
        exact hh
      _ ≤ _ := by rw [mul_pow]; gcongr; exact he.trans hp
  have hbound : eLpNorm g 2 π ≤ ENNReal.ofReal ((L : ℝ) * |c|) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg]
    simp only [ENNReal.toReal_ofNat]
    calc
      _ ≤ ((L : ℝ≥0∞) ^ 2 * ENNReal.ofReal (c ^ 2)) ^ (1 / 2 : ℝ) := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        refine (lintegral_mono_ae hsq).trans ?_
        rw [lintegral_const_mul'' _ hmeas.aemeasurable]
        gcongr
      _ = _ := by
        rw [show (L : ℝ≥0∞) = ENNReal.ofReal (L : ℝ) by simp,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← mul_pow, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg L.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp
    (calc
      ENNReal.ofReal ‖∫ p, g p ∂π‖ = ‖∫ p, g p ∂π‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ∫⁻ p, ‖g p‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm g 1 π := (eLpNorm_one_eq_lintegral_enorm hg).symm
      _ ≤ eLpNorm g 2 π := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ ≤ _ := hbound)

/-- For a fixed limit law, arbitrarily small quadratic coupling cost implies small
errors for each bounded continuous test (L8308–L8309). -/
theorem field_test_of_small_cost {A S : Type*} [MetricSpace A] [MetricSpace S]
    [MeasurableSpace A] [MeasurableSpace S] [BorelSpace A] [BorelSpace S]
    [SecondCountableTopology A] [SecondCountableTopology S]
    (ν : ProbabilityMeasure (A × S)) (G : BoundedContinuousFunction (A × S) ℝ)
    (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (μ : ProbabilityMeasure (A × S)) (c : ℝ), |c| ≤ δ →
        CoupledWithin (μ : Measure (A × S)) (ν : Measure (A × S)) c →
        |(∫ x, G x ∂(μ : Measure (A × S))) - (∫ x, G x ∂(ν : Measure (A × S)))| ≤ η := by
  by_contra! h
  have hδ : ∀ j : ℕ, 0 < (1 : ℝ) / (j + 1) := fun _ => by positivity
  choose μ c hc hC hG using fun j : ℕ => h (1 / (j + 1)) (hδ j)
  have hsmall : Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hweak : Tendsto μ atTop (𝓝 ν) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f hf ⟨L, hL⟩
    have hupper (j : ℕ) :
        ‖(∫ x, f x ∂(μ j : Measure (A × S))) - (∫ x, f x ∂(ν : Measure (A × S)))‖ ≤
          (L : ℝ) * (1 / ((j : ℝ) + 1)) :=
      (integral_sub_le_of_coupled (hC j) hL hf).trans
        (mul_le_mul_of_nonneg_left (hc j) L.coe_nonneg)
    have hzero : Tendsto (fun j : ℕ => (L : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hsmall.const_mul (L : ℝ)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun j => norm_nonneg ((∫ x, f x ∂(μ j : Measure (A × S))) -
        (∫ x, f x ∂(ν : Measure (A × S))))) hupper hzero)
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak G
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η hη
  exact (not_lt_of_ge (le_of_lt (hN N le_rfl))) (by simpa [Real.dist_eq] using hG N)

theorem IsFieldRange.mono {n : ℕ} {a β₀ β₁ M β : ℝ} {R : ℕ} {r B : ℝ} (h : β₀ ≤ β₁)
    (hr : IsFieldRange n a β₁ M β R r B) : IsFieldRange n a β₀ M β R r B :=
  ⟨h.trans hr.1, hr.2⟩

/-- The two parts give `FieldRates`, with the larger of the two thresholds in `β`. -/
theorem fieldRates_of_parts (sobolev : FieldSobolevRate.Stmt) (profiles : FieldProfileRate.Stmt) :
    ∀ n : ℕ, 3 ≤ n → FieldRates n := by
  intro n hn a ha
  obtain ⟨β₁, hβ₁, h₁⟩ := sobolev n hn a ha
  obtain ⟨β₂, -, h₂⟩ := profiles n hn a ha
  refine ⟨max β₁ β₂, lt_max_of_lt_left hβ₁, fun h hh T hT => ⟨?_, ?_⟩⟩
  · intro ε hε χ hχ hχc
    obtain ⟨C, M, hM, H⟩ := h₁ h hh T hT ε hε χ hχ hχc
    exact ⟨C, M, hM, fun β R _ r B hr => H β R r B (hr.mono (le_max_left _ _))⟩
  · intro ρ hρ
    obtain ⟨C, M, hM, H⟩ := h₂ h hh T hT ρ hρ
    exact ⟨C, M, hM, fun β R _ r B hr => H β R r B (hr.mono (le_max_right _ _))⟩

/-- The assembly of the fixed Theorem G from its supporting statements.
The rates are the two parts of p.field.rate (L8243–L8261); their first component gives the nonzero
anchor. The square integrability of the kernels comes directly from `Bg.PlaneHeatPast.Stmt`. -/
theorem assembleTheoremG (process : Bg.TorusProcessExists.Stmt) (noise : Bg.Isonormal.Stmt)
    (separable : Bg.HNegSeparable.Stmt) (past : Bg.PlaneHeatPast.Stmt)
    (cutoff : FieldCutoffPaths.Stmt) (unique : FieldCutoffVersionUnique.Stmt)
    (sobolev : FieldSobolevRate.Stmt) (profiles : FieldProfileRate.Stmt) : TheoremG.Stmt := by
  have rates := fieldRates_of_parts sobolev profiles
  intro n hn
  refine ⟨process n hn, ?_, rates n hn⟩
  intro a ha
  obtain ⟨β₀, hβ₀, hRates⟩ := rates n hn a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro h hh
  obtain ⟨Ω', mΩ', P', hP', E, W, hdata⟩ :=
    limitData_of_isonormal noise n (by omega)
  refine ⟨Ω', mΩ', P', hP', E, W, hdata,
    fun t ht f hf hc => memLp_limitKernel past hh ht hf hc, ?_⟩
  intro T ε hT hε χ hχ hχc
  have := separable n ε
  obtain ⟨_, _, hc⟩ := cutoff n hn h hh T ε hT hε χ hχ hχc
  obtain ⟨Y, hY, hEY, _⟩ := hc Ω' P' E W hdata
  refine ⟨Y, measurable_snd.comp_aemeasurable hEY, hY, ?_⟩
  intro G η hη
  let ν : ProbabilityMeasure (Amb n × PathSpace n ε T) :=
    ⟨P'.map (fun o => (E o, Y o)), (Measure.isProbabilityMeasure_map_iff hEY).2 hP'⟩
  obtain ⟨δ, hδ, hcost⟩ := field_test_of_small_cost ν G η hη
  obtain ⟨C, M, hM, hR⟩ := (hRates h hh T hT).1 ε hε χ hχ hχc
  have hexp : 0 < min 1 ε / 16384 := div_pos (lt_min zero_lt_one hε) (by norm_num)
  have hdec : Tendsto (fun x : ℝ => C * x ^ (-(min 1 ε / 16384))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hexp).const_mul C
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hdec) δ hδ)
  have hgrow := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hgrow.eventually_ge_atTop J)
  refine ⟨max M (max J K), hM.trans (le_max_left _ _), ?_⟩
  intro β hβ R _ hR₃ hRa r B hr hB hrem Ω _ P _ q hq
  have hr' := (le_max_right M (max J K)).trans hr
  have hB' := (le_max_right M (max J K)).trans hB
  have hRange : IsFieldRange n a β₀ M β R r B :=
    ⟨hβ, hR₃, hRa, (le_max_left M (max J K)).trans hr,
      (le_max_left M (max J K)).trans hB, hrem⟩
  obtain ⟨hne, X, Y', hX, hY', hEX, hEY', hcouple⟩ :=
    hR β R r B hRange Ω P q hq Ω' P' E W hdata
  have hYY := unique n ε T hε hT h χ hχc Ω' P' E W Y' Y hY' hY
  have hmap : P'.map (fun o => (E o, Y' o)) = P'.map (fun o => (E o, Y o)) :=
    Measure.map_congr (by filter_upwards [hYY] with o ho; rw [ho])
  rw [hmap] at hcouple
  let μ : ProbabilityMeasure (Amb n × PathSpace n ε T) :=
    ⟨P.map (fun o => (anchorDir β r B h (fun t => q t o), X o)),
      (Measure.isProbabilityMeasure_map_iff hEX).2 inferInstance⟩
  refine ⟨hne, X, measurable_snd.comp_aemeasurable hEX, hX, ?_⟩
  have hmin : J ≤ min r (B ^ (1 / 6 : ℝ)) :=
    le_min ((le_max_left J K).trans hr') (hK B ((le_max_right J K).trans hB'))
  have hbound := hJ _ hmin
  rw [Real.dist_eq, sub_zero] at hbound
  have htest := hcost μ _ hbound.le hcouple
  change |(∫ x, G x ∂P.map (fun o => (anchorDir β r B h (fun t => q t o), X o))) -
    ∫ x, G x ∂P'.map (fun o => (E o, Y o))| ≤ η at htest
  rw [integral_map hEX G.continuous.aestronglyMeasurable,
    integral_map hEY G.continuous.aestronglyMeasurable] at htest
  exact htest

end SigmaModel
