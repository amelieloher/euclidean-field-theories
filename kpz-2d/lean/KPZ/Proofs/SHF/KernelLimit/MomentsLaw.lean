module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Moments under convergence in law (SHF paper, Lemma 2.3(d))

Source: the proof of Lemma 2.3(d), `paper-shf/sections/02-setting.tex:168`: "By (a) they are
bounded in every `L^p`, uniformly in `v`, so that `Ψ(G^b_{s,t}(x,y))` is uniformly integrable".

For real random variables `X k → Y` in law (on varying probability spaces):
* `TendstoInDistribution.lintegral_le_liminf` (Fatou under convergence in law): for continuous
  `f ≥ 0`, `E[f(Y)] ≤ liminf E[f(X k)]` (Mathlib's portmanteau for lower semicontinuity);
* `TendstoInDistribution.lintegral_enorm_pow_le`: a bound on `E|X k|^n` eventually passes to `Y`;
* `TendstoInDistribution.tendsto_integral_of_poly`: if `E|X k|^{n+1} ≤ M` eventually and `Ψ` is
  continuous with `|Ψ(g)| ≤ C₀(1 + |g|^n)`, then `E[Ψ(X k)] → E[Ψ(Y)]` (truncation at `±R`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

section Law

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, Ω k → ℝ} {Y : Ω' → ℝ}

/-- **Fatou under convergence in law.** -/
public theorem TendstoInDistribution.lintegral_le_liminf
    (h : TendstoInDistribution X atTop Y P Q) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) :
    ∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂Q ≤
      liminf (fun k => ∫⁻ ω, ENNReal.ofReal (f (X k ω)) ∂P k) atTop := by
  have hmY := h.aemeasurable_limit
  have hmX := h.forall_aemeasurable
  have hfm : Measurable fun g => ENNReal.ofReal (f g) := ENNReal.measurable_ofReal.comp hf.measurable
  have key := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := Q.map Y) (μs := fun k => (P k).map (X k)) hf hf0 (fun G hG => by
      rw [Measure.map_apply_of_aemeasurable hmY hG.measurableSet]
      simp_rw [Measure.map_apply_of_aemeasurable (hmX _) hG.measurableSet]
      exact KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf h hG)
  rw [lintegral_map' hfm.aemeasurable hmY] at key
  simpa only [lintegral_map' hfm.aemeasurable (hmX _)] using key

/-- A bound on the moments of order `n`, eventually along the sequence, holds in the limit. -/
public theorem TendstoInDistribution.lintegral_enorm_pow_le
    (h : TendstoInDistribution X atTop Y P Q) {n : ℕ} {M : ℝ≥0∞}
    (hM : ∀ᶠ k in atTop, ∫⁻ ω, ‖X k ω‖ₑ ^ n ∂P k ≤ M) : ∫⁻ ω, ‖Y ω‖ₑ ^ n ∂Q ≤ M := by
  have he : ∀ g : ℝ, ‖g‖ₑ ^ n = ENNReal.ofReal (|g| ^ n) := fun g => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg g)]
  simp_rw [he] at hM ⊢
  refine (TendstoInDistribution.lintegral_le_liminf h (f := fun g => |g| ^ n)
    (continuous_abs.pow n) (fun g => by positivity)).trans ?_
  exact liminf_le_of_frequently_le' hM.frequently

/-- The truncation `g ↦ max(-R, min(R, g))`. -/
private noncomputable def clampR (R g : ℝ) : ℝ := max (-R) (min R g)

private theorem abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (g : ℝ) : |clampR R g| ≤ R := by
  unfold clampR
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private theorem clampR_eq {R g : ℝ} (h : |g| ≤ R) : clampR R g = g := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem continuous_clampR (R : ℝ) : Continuous (clampR R) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The pointwise truncation error. -/
private theorem abs_sub_clamp_le {Ψ : ℝ → ℝ} {C₀ : ℝ} (hC0 : 0 ≤ C₀) {n : ℕ}
    (hC : ∀ g, |Ψ g| ≤ C₀ * (1 + |g| ^ n)) {R : ℝ} (hR : 1 ≤ R) (g : ℝ) :
    |Ψ g - Ψ (clampR R g)| ≤ 4 * C₀ / R * |g| ^ (n + 1) := by
  by_cases hg : |g| ≤ R
  · rw [clampR_eq hg, sub_self, abs_zero]
    positivity
  · replace hg := not_le.mp hg
    have hg1 : 1 ≤ |g| := hR.trans hg.le
    have hcl := hC (clampR R g)
    have hcl' : |clampR R g| ^ n ≤ |g| ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) ((abs_clampR_le (by linarith) g).trans hg.le) n
    have h1 : (1 : ℝ) ≤ |g| ^ n := one_le_pow₀ hg1
    have hRpos : 0 < R := by linarith
    calc |Ψ g - Ψ (clampR R g)| ≤ |Ψ g| + |Ψ (clampR R g)| := abs_sub _ _
      _ ≤ C₀ * (1 + |g| ^ n) + C₀ * (1 + |g| ^ n) := by
          gcongr
          · exact hC g
          · exact hcl.trans (by gcongr)
      _ ≤ 4 * C₀ * |g| ^ n := by nlinarith
      _ = 4 * C₀ / R * (R * |g| ^ n) := by field_simp
      _ ≤ 4 * C₀ / R * |g| ^ (n + 1) := by
          rw [pow_succ, mul_comm (|g| ^ n) |g|]
          gcongr

/-- Integrability of `Ψ(Z)` and the truncation error in mean. -/
private theorem abs_integral_sub_clamp_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [IsProbabilityMeasure ν] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z ν) {n : ℕ} {M : ℝ≥0∞}
    (hMtop : M ≠ ⊤) (hM : ∫⁻ ω, ‖Z ω‖ₑ ^ (n + 1) ∂ν ≤ M) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {C₀ : ℝ} (hC0 : 0 ≤ C₀) (hC : ∀ g, |Ψ g| ≤ C₀ * (1 + |g| ^ n)) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun ω => Ψ (Z ω)) ν ∧
      |∫ ω, Ψ (Z ω) ∂ν - ∫ ω, Ψ (clampR R (Z ω)) ∂ν| ≤ 4 * C₀ / R * M.toReal := by
  have hpow : Integrable (fun ω => |Z ω| ^ (n + 1)) ν := by
    refine ⟨(continuous_abs.pow _).comp_aestronglyMeasurable hZ.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt hM hMtop.lt_top)
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (abs_nonneg _),
      ← Real.enorm_eq_ofReal_abs]
  have hΨZ : Integrable (fun ω => Ψ (Z ω)) ν := by
    refine Integrable.mono' ((hpow.const_mul C₀).add (integrable_const (2 * C₀)))
      (hΨ.comp_aestronglyMeasurable hZ.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (hC (Z ω)).trans ?_
    have : |Z ω| ^ n ≤ 1 + |Z ω| ^ (n + 1) := by
      rcases le_total |Z ω| 1 with h | h
      · have := pow_le_one₀ (abs_nonneg (Z ω)) h (n := n)
        have : 0 ≤ |Z ω| ^ (n + 1) := by positivity
        linarith
      · have : |Z ω| ^ n ≤ |Z ω| ^ (n + 1) := pow_le_pow_right₀ h (by omega)
        linarith
    simp only [Pi.add_apply]
    nlinarith
  have hclamp : Integrable (fun ω => Ψ (clampR R (Z ω))) ν := by
    refine Integrable.of_bound ((hΨ.comp (continuous_clampR R)).comp_aestronglyMeasurable
      hZ.aestronglyMeasurable) (C₀ * (1 + R ^ n)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (hC _).trans ?_
    gcongr
    exact abs_clampR_le (by linarith) _
  refine ⟨hΨZ, ?_⟩
  rw [← integral_sub hΨZ hclamp]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hΨZ.sub hclamp).abs (hpow.const_mul (4 * C₀ / R))
    fun ω => abs_sub_clamp_le hC0 hC hR (Z ω)).trans ?_
  rw [integral_const_mul]
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
    hpow.aestronglyMeasurable]
  refine ENNReal.toReal_mono hMtop (le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hM)
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]

/-- **Convergence of the means under convergence in law and bounded moments**: if
`E|X k|^{n+1} ≤ M` eventually and `|Ψ(g)| ≤ C₀(1 + |g|^n)` with `Ψ` continuous, then
`E[Ψ(X k)] → E[Ψ(Y)]`. -/
public theorem TendstoInDistribution.tendsto_integral_of_poly
    (h : TendstoInDistribution X atTop Y P Q) {n : ℕ} {M : ℝ≥0∞} (hMtop : M ≠ ⊤)
    (hM : ∀ᶠ k in atTop, ∫⁻ ω, ‖X k ω‖ₑ ^ (n + 1) ∂P k ≤ M) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {C₀ : ℝ} (hC : ∀ g, |Ψ g| ≤ C₀ * (1 + |g| ^ n)) :
    Tendsto (fun k => ∫ ω, Ψ (X k ω) ∂P k) atTop (𝓝 (∫ ω, Ψ (Y ω) ∂Q)) := by
  have hC0 : 0 ≤ C₀ := by
    have h0 := hC 0
    have : 0 ≤ (1 : ℝ) + |(0 : ℝ)| ^ n := by positivity
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : C₀ * (1 + |(0 : ℝ)| ^ n) < 0 := by
      have h1 : (0 : ℝ) < 1 + |(0 : ℝ)| ^ n := by positivity
      nlinarith
    linarith [abs_nonneg (Ψ 0)]
  have hMY := TendstoInDistribution.lintegral_enorm_pow_le h hM
  have hmX := h.forall_aemeasurable
  have hmY := h.aemeasurable_limit
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m := M.toReal
  obtain ⟨R, hR1, hRε⟩ : ∃ R : ℝ, 1 ≤ R ∧ 4 * C₀ / R * m < ε / 3 := by
    refine ⟨max 1 (12 * C₀ * m / ε + 1), le_max_left _ _, ?_⟩
    have hR : 0 < max 1 (12 * C₀ * m / ε + 1) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    have h2 : 12 * C₀ * m / ε + 1 ≤ max 1 (12 * C₀ * m / ε + 1) := le_max_right _ _
    have h3 : 12 * C₀ * m < ε * (12 * C₀ * m / ε + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
      linarith
    nlinarith
  -- the truncated function is bounded and continuous
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun g => Ψ (clampR R g), hΨ.comp (continuous_clampR R)⟩ (2 * (C₀ * (1 + R ^ n)))
    (fun a b => by
      have hb : ∀ g, |Ψ (clampR R g)| ≤ C₀ * (1 + R ^ n) := fun g => (hC _).trans (by
        gcongr
        exact abs_clampR_le (by linarith) _)
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      calc |Ψ (clampR R a) - Ψ (clampR R b)| ≤ |Ψ (clampR R a)| + |Ψ (clampR R b)| :=
            abs_sub _ _
        _ ≤ _ := by linarith [hb a, hb b])
  have hlimF := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmX hmY).1 h F
  have hYerr := (abs_integral_sub_clamp_le hmY hMtop hMY hΨ hC0 hC hR1).2
  filter_upwards [hM, Metric.tendsto_nhds.1 hlimF (ε / 3) (by positivity)] with k hk hkF
  have hXerr := (abs_integral_sub_clamp_le (hmX k) hMtop hk hΨ hC0 hC hR1).2
  simp only [F, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
    Real.dist_eq] at hkF ⊢
  have h1 := abs_sub_le (∫ ω, Ψ (X k ω) ∂P k) (∫ ω, Ψ (clampR R (X k ω)) ∂P k) (∫ ω, Ψ (Y ω) ∂Q)
  have h2 := abs_sub_le (∫ ω, Ψ (clampR R (X k ω)) ∂P k) (∫ ω, Ψ (clampR R (Y ω)) ∂Q)
    (∫ ω, Ψ (Y ω) ∂Q)
  have h3 := abs_sub_comm (∫ ω, Ψ (clampR R (Y ω)) ∂Q) (∫ ω, Ψ (Y ω) ∂Q)
  linarith

end Law

end KPZ.SHF
