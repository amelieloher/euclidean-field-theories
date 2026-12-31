module

public import KPZ.Defs.SHF.Flows
public import KPZ.Proofs.SHF.Tools.ApproxInLaw
public import KPZ.Proofs.SHF.KernelLimit.MomentsLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithms of positive variables in the limit (Steps 1-3 of Proposition 5.3)

Source: `paper-shf/sections/05-coupling.tex:89-95` (Steps 1-3 of the proof of Proposition 5.3,
`p.meas`): the heat masses `∫ p_b(y - x) ν^{(k)}_t(dx)` converge in law, the limits are positive,
and `F_b = log ∫ p_b(y - ·) dν` passes to the limit, with its moments ("by (e.unif.M) it is
bounded in `L²`, so the means converge").

* `ae_pos_of_fddTendsto`: positive variables `Y_k > 0` with uniformly small probability near `0`
  (`P_k[Y_k ≤ δ] ≤ ε` for small `δ`, large `k`) converge in law only to a.s. positive limits.
* `fddTendsto_log`: under the same tightness, `log Y_k → log Y` in finite-dimensional law.
* `tendsto_integral_of_fddTendsto`: the means of a continuous function of finitely many
  coordinates converge when its second moments are bounded.

The tightness near `0` follows from moment bounds on `log Y_k` by Markov's inequality
(`measure_le_of_log_moment`).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

variable {J : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {P : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω : Type*} [MeasurableSpace Ω] {P' : Measure Ω}
  [IsProbabilityMeasure P']

/-- Finite-dimensional convergence is preserved by coordinatewise continuous maps (as
`KPZ.SHF.FddTendsto.comp_continuous` of `KernelLimit/FunctionsFdd.lean`). -/
theorem fddTendsto_comp_continuous {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto P X P' Y) (φ : J → ℝ → ℝ) (hφ : ∀ j, Continuous (φ j)) :
    FddTendsto P (fun k j ω => φ j (X k j ω)) P' (fun j ω => φ j (Y j ω)) := by
  intro n j
  exact (h n j).continuous_comp (g := fun (u : Fin n → ℝ) i => φ (j i) (u i))
    (continuous_pi fun i => (hφ (j i)).comp (continuous_apply i))

theorem aemeasurable_of_fddTendsto {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto P X P' Y) (j : J) :
    (∀ k, AEMeasurable (X k j) (P k)) ∧ AEMeasurable (Y j) P' := by
  have h1 := h 1 (fun _ => j)
  refine ⟨fun k => ?_, ?_⟩
  · exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (h1.forall_aemeasurable k)
  · exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable h1.aemeasurable_limit

/-- The tightness near `0` of positive variables. -/
def TightNearZero (Y : ∀ k, Ωk k → ℝ) (P : ∀ k, Measure (Ωk k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, P k {ω | Y k ω ≤ δ} ≤ ENNReal.ofReal ε

/-- **Positive limits.** If `Y_k → Y` in law and `Y_k` is tight near `0`, then `Y > 0` a.s. -/
theorem ae_pos_of_fddTendsto {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto P X P' Y) (j : J) (ht : TightNearZero (fun k => X k j) P) :
    ∀ᵐ ω ∂P', 0 < Y j ω := by
  have h1 := h 1 (fun _ => j)
  have hle : ∀ ε : ℝ, 0 < ε → P' {ω | Y j ω ≤ 0} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, hk⟩ := ht ε hε
    have hG : IsOpen {u : Fin 1 → ℝ | u 0 < δ} :=
      isOpen_lt (continuous_apply 0) continuous_const
    have hp := KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf h1 hG
    calc P' {ω | Y j ω ≤ 0} ≤ P' ((fun ω (_ : Fin 1) => Y j ω) ⁻¹' {u | u 0 < δ}) :=
          measure_mono fun ω hω => by
            simp only [mem_preimage, mem_ofPred_eq] at hω ⊢; linarith
      _ ≤ liminf (fun k => P k ((fun ω (_ : Fin 1) => X k j ω) ⁻¹' {u | u 0 < δ})) atTop := hp
      _ ≤ ENNReal.ofReal ε := by
          refine liminf_le_of_frequently_le' (hk.mono fun k hk' => ?_).frequently
          refine (measure_mono fun ω hω => ?_).trans hk'
          simp only [mem_preimage, mem_ofPred_eq] at hω ⊢; exact hω.le
  have h0 : P' {ω | Y j ω ≤ 0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    rw [zero_add]
    simpa using hle ε (by exact_mod_cast hε)
  rw [ae_iff]
  simpa only [not_lt] using h0

/-- The truncated logarithm `log (max u c)`. -/
noncomputable def clipLog (c u : ℝ) : ℝ := Real.log (max u c)

theorem continuous_clipLog {c : ℝ} (hc : 0 < c) : Continuous (clipLog c) :=
  (continuous_id.max continuous_const).log fun _ => (lt_of_lt_of_le hc (le_max_right _ _)).ne'

/-- Almost sure convergence on one space gives convergence in finite-dimensional law (as
`KPZ.SHF.fddTendsto_of_ae_tendsto` of `Polymer/ProductLaw.lean`). -/
theorem fddTendsto_of_ae_tendsto' {X : ℕ → J → Ω → ℝ} {Y : J → Ω → ℝ}
    (hX : ∀ M j, AEMeasurable (X M j) P')
    (h : ∀ j, ∀ᵐ ω ∂P', Tendsto (fun M => X M j ω) atTop (𝓝 (Y j ω))) :
    FddTendsto (fun _ : ℕ => P') X P' Y := by
  intro n j
  have hm : ∀ M, AEMeasurable (fun ω (i : Fin n) => X M (j i) ω) P' := fun M =>
    AEMeasurable.of_eval fun i => hX M (j i)
  have hY : AEMeasurable (fun ω (i : Fin n) => Y (j i) ω) P' :=
    aemeasurable_of_tendsto_metrizable_ae' hm (by
      filter_upwards [ae_all_iff.2 fun i => h (j i)] with ω hω
      exact tendsto_pi_nhds.2 hω)
  refine TendstoInMeasure.tendstoInDistribution_of_aemeasurable ?_ hm hY
  exact tendstoInMeasure_of_tendsto_ae (fun M => (hm M).aestronglyMeasurable) (by
    filter_upwards [ae_all_iff.2 fun i => h (j i)] with ω hω
    exact tendsto_pi_nhds.2 hω)

/-- **Logarithms in the limit.** If `Y_k → Y` in finite-dimensional law and each coordinate
of `Y_k` is a.s. positive and tight near `0`, then `log Y_k → log Y` in finite-dimensional law. -/
theorem fddTendsto_log {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto P X P' Y) (ht : ∀ j, TightNearZero (fun k => X k j) P) :
    FddTendsto P (fun k j ω => Real.log (X k j ω)) P' (fun j ω => Real.log (Y j ω)) := by
  set c : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hc
  have hcpos : ∀ m, 0 < c m := fun m => by positivity
  have hYpos : ∀ j, ∀ᵐ ω ∂P', 0 < Y j ω := fun j => ae_pos_of_fddTendsto h j (ht j)
  refine fddTendsto_of_approx (fun m k j ω => clipLog (c m) (X k j ω))
    (fun m j ω => clipLog (c m) (Y j ω)) (fun k j ω => Real.log (X k j ω))
    (fun j ω => Real.log (Y j ω))
    (fun m => fddTendsto_comp_continuous h (fun _ => clipLog (c m))
      fun _ => continuous_clipLog (hcpos m)) ?_ ?_
    (fun k j => Real.measurable_log.comp_aemeasurable ((aemeasurable_of_fddTendsto h j).1 k))
  · -- the truncation is eventually exact for the limit
    have hYm : ∀ j, AEMeasurable (Y j) P' := fun j => (aemeasurable_of_fddTendsto h j).2
    have hXm : ∀ m j, AEMeasurable (fun ω => clipLog (c m) (Y j ω)) P' := fun m j =>
      (continuous_clipLog (hcpos m)).measurable.comp_aemeasurable (hYm j)
    refine fddTendsto_of_ae_tendsto' hXm fun j => ?_
    filter_upwards [hYpos j] with ω hω
    refine tendsto_const_nhds.congr' ?_
    have hc0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.1 hc0).2 _ hω] with m hm
    simp only [clipLog, max_eq_left hm.le]
  · -- the truncation is uniformly good for the prelimit
    intro j δ hδ ε hε
    obtain ⟨δ₀, hδ₀, hk⟩ := ht j ε hε
    have hc0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.1 hc0).2 _ hδ₀] with m hm
    filter_upwards [hk] with k hk'
    refine (measure_mono fun ω hω => ?_).trans hk'
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    have : clipLog (c m) (X k j ω) = Real.log (X k j ω) := by
      simp only [clipLog, max_eq_left (hm.le.trans hlt.le)]
    rw [this, sub_self, abs_zero] at hω
    linarith

/-- **Markov's inequality for the logarithm**: a bound `E|log Y|^p ≤ M` (`p > 0`) gives
`P[Y ≤ δ] ≤ M/|log δ|^p` for `δ < 1`, up to the null set where `Y ≤ 0`. -/
theorem measure_le_of_log_moment {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (hpos : ∀ᵐ ω ∂μ, 0 < Y ω) {p : ℝ} (hp : 0 < p)
    {M : ℝ≥0∞} (hM : ∫⁻ ω, ‖Real.log (Y ω)‖ₑ ^ p ∂μ ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    μ {ω | Y ω ≤ δ} ≤ M / ENNReal.ofReal (|Real.log δ| ^ p) := by
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hL : 0 < |Real.log δ| ^ p := Real.rpow_pos_of_pos (abs_pos.2 hlog.ne) p
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hL).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ hM
  have hmeas : AEMeasurable (fun ω => ‖Real.log (Y ω)‖ₑ ^ p) μ :=
    (Real.measurable_log.comp_aemeasurable hY).enorm.pow_const p
  calc ENNReal.ofReal (|Real.log δ| ^ p) * μ {ω | Y ω ≤ δ}
      ≤ ENNReal.ofReal (|Real.log δ| ^ p) *
          μ {ω | ENNReal.ofReal (|Real.log δ| ^ p) ≤ ‖Real.log (Y ω)‖ₑ ^ p} := by
        refine mul_le_mul_of_nonneg_left (measure_mono_ae ?_) bot_le
        filter_upwards [hpos] with ω hω h1
        change Y ω ≤ δ at h1
        have hle : Real.log (Y ω) ≤ Real.log δ := Real.log_le_log hω h1
        have habs : |Real.log δ| ≤ |Real.log (Y ω)| := by
          rw [abs_of_neg hlog, abs_of_neg (hle.trans_lt hlog)]; linarith
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) habs hp.le)
    _ ≤ ∫⁻ ω, ‖Real.log (Y ω)‖ₑ ^ p ∂μ := mul_meas_ge_le_lintegral₀ hmeas _

omit [∀ k, IsProbabilityMeasure (P k)] in
/-- Uniform log-moments give tightness near `0`. -/
theorem tightNearZero_of_log_moment {Y : ∀ k, Ωk k → ℝ} (hY : ∀ k, AEMeasurable (Y k) (P k))
    (hpos : ∀ k, ∀ᵐ ω ∂P k, 0 < Y k ω) {p : ℝ} (hp : 0 < p) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ k in atTop, ∫⁻ ω, ‖Real.log (Y k ω)‖ₑ ^ p ∂P k ≤ ENNReal.ofReal M) :
    TightNearZero Y P := by
  intro ε hε
  -- choose `δ < 1` with `M / |log δ|^p ≤ ε`
  set L : ℝ := (M / ε + 1) ^ (1 / p) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Real.exp (-L), Real.exp_pos _, hbound.mono fun k hk => ?_⟩
  have hδ1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine (measure_le_of_log_moment (hY k) (hpos k) hp hk (Real.exp_pos _) hδ1).trans ?_
  rw [Real.log_exp, abs_neg, abs_of_pos hL, hLdef, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
  linarith

/-- **Convergence of the means** of a continuous function of finitely many coordinates, with
bounded second moments. -/
theorem tendsto_integral_of_fddTendsto {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto P X P' Y) {n : ℕ} (j : Fin n → J) {G : (Fin n → ℝ) → ℝ}
    (hG : Continuous G) {M : ℝ≥0∞} (hMtop : M ≠ ⊤)
    (hM : ∀ᶠ k in atTop, ∫⁻ ω, ‖G (fun i => X k (j i) ω)‖ₑ ^ 2 ∂P k ≤ M) :
    Tendsto (fun k => ∫ ω, G (fun i => X k (j i) ω) ∂P k) atTop
      (𝓝 (∫ ω, G (fun i => Y (j i) ω) ∂P')) ∧
    ∫⁻ ω, ‖G (fun i => Y (j i) ω)‖ₑ ^ 2 ∂P' ≤ M := by
  have hc := (h n j).continuous_comp hG
  refine ⟨?_, KPZ.SHF.TendstoInDistribution.lintegral_enorm_pow_le hc hM⟩
  have := KPZ.SHF.TendstoInDistribution.tendsto_integral_of_poly hc (n := 1) hMtop hM
    (Ψ := id) continuous_id (C₀ := 1) (fun g => by simp)
  simpa only [id, Function.comp_def] using this

end KPZ.SHF.MeasurementsProof
