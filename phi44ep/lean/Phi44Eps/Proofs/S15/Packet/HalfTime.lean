module

public import Phi44Eps.Statements.S15.ResponseStatements
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Phi44Eps.Proofs.S15.Dynamics.Main
import Phi44Eps.Proofs.S15.Langevin.TorusLaw
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.Rate.Main
import Phi44Eps.Proofs.S15.Spectrum.Main

/-!
# The half-time of a wave packet

Paper `paper/phi44eps.tex`, `l.vol.packet` (line 5937), the half-time, with its proof (lines 5958–5964). By e.vol.quadratic, e.packet is `Γ_{1/τ}[v_L] = ½V_L`. The function `κ ↦ Γ_κ[v_L]` decreases continuously and strictly from `V_L > 0`
to zero (Lemma 15.10), so there is exactly one solution. By Jensen's inequality `Γ_κ[v_L] ≤ V_L/(1 + κV_L)`, which gives `V_L ≤ τ_L`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace PacketHalfTime

/-! ### Jensen's inequality -/

section Measure

variable {σ : Measure ℝ} [IsFiniteMeasure σ]

omit [IsFiniteMeasure σ] in
private theorem ae_nonneg (h0 : σ (Set.Iio 0) = 0) : ∀ᵐ u ∂σ, 0 ≤ u := by
  rw [ae_iff]
  simp only [not_le]
  exact h0

/-- `∫ u/(u+κ) σ(du) ≤ V/(1+κV)` for a measure of mass `V > 0` with the first moment one. -/
private theorem jensen (h0 : σ (Set.Iio 0) = 0) (hi : Integrable (fun u : ℝ => u) σ) (h1 : ∫ u, u ∂σ = 1) {V : ℝ} (hV : 0 < V) (hσ : σ.real Set.univ = V) {κ : ℝ} (hκ : 0 < κ) :
    (∫ u, u / (u + κ) ∂σ) * (1 + κ * V) ≤ V := by
  have hD : 0 < 1 + κ * V := by positivity
  -- the tangent of `u/(u+κ)` at `1/V`
  have ht {u : ℝ} (hu : 0 ≤ u) : u / (u + κ) ≤ (1 + κ * V ^ 2 * u) / (1 + κ * V) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hκ.le (sq_nonneg (V * u - 1))]
  have hR : Integrable (fun u : ℝ => (1 + κ * V ^ 2 * u) / (1 + κ * V) ^ 2) σ := ((integrable_const 1).add (hi.const_mul _)).div_const _
  have h2 : ∫ u, u / (u + κ) ∂σ ≤ ∫ u, (1 + κ * V ^ 2 * u) / (1 + κ * V) ^ 2 ∂σ := by
    refine integral_mono_of_nonneg ?_ hR ((ae_nonneg h0).mono fun u hu => ht hu)
    filter_upwards [ae_nonneg h0] with u hu
    exact div_nonneg hu (by positivity)
  have h3 : ∫ u, (1 + κ * V ^ 2 * u) / (1 + κ * V) ^ 2 ∂σ = V / (1 + κ * V) := by
    rw [integral_div, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, h1, integral_const, hσ, smul_eq_mul]
    field_simp
  rw [h3] at h2
  exact (le_div_iff₀ hD).1 h2

end Measure

/-! ### The correlation of the packet -/

variable {ε : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}

omit [IsProbabilityMeasure P] in
/-- `𝔼[X_v(0)²]` is the variance for the critical field. -/
private theorem corr_zero (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hφ : IsCriticalDynamics ε g W φ P) {v : Field} (hv : Summable fun x => |v x|) :
    packetCorr φ P v 0 = ∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g := by
  have hL := ((criticalLimitOfMoments ε hε g hg).2.2.2 v v hv hv).1
  have h1 := hφ.data.initial_law.integral_comp (f := fun ψ => fieldPairing v ψ ^ 2) (hL.aestronglyMeasurable.pow 2)
  rw [← h1]
  simp only [packetCorr, observableCorr, Real.toNNReal_zero, Function.comp_def, pow_two]

/-- The sums `X_v(t)` converge almost surely at every time. -/
private theorem summable_at (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hφ : IsCriticalDynamics ε g W φ P) {v : Field} (hv : Summable fun x => |v x|) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Summable fun x => |v x * φ t ω x| := by
  obtain ⟨-, Q, hQ⟩ := criticalDynamicsConstructionSolution ε hε g hg hg'
  obtain ⟨-, -, Z, hZ, hZφ⟩ := hQ.law Ω P W (φ 0) hφ.data φ ae_eq_rfl hφ.solution
  choose Qtor hQtor using fun (lam : ℝ) (n : ℕ+) => (torusDynamicsLawUnique ε hε g hg hg' lam n).1
  have hc := ((criticalDynamicsConstructionLimit ε hε g hg hg' Q Qtor hQ fun lam n => (hQtor lam n _).2 rfl).2 v v hv hv t).1.summable
  rw [← hZ.map_eq] at hc
  filter_upwards [ae_of_ae_map hZ.aemeasurable hc, hZφ] with ω h1 h2
  have h3 := h1.2
  rwa [h2 t] at h3

omit [IsProbabilityMeasure P] in
/-- The integral in e.packet converges. -/
private theorem integrableOn_corr {v : Field} {σ : Measure ℝ} (hσ : IsResponseSpectrum φ P v σ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t => Real.exp (-t / τ) * packetCorr φ P v t) (Set.Ioi 0) := by
  have := hσ.finite
  have hm : StronglyMeasurable fun t : ℝ => ∫ u, Real.exp (-u * t) ∂σ := by
    refine StronglyMeasurable.integral_prod_right (f := fun t u : ℝ => Real.exp (-u * t)) ?_
    exact (by fun_prop : Continuous (Function.uncurry fun t u : ℝ => Real.exp (-u * t))).stronglyMeasurable
  have he : IntegrableOn (fun t : ℝ => Real.exp (-τ⁻¹ * t)) (Set.Ioi 0) := exp_neg_integrableOn_Ioi 0 (inv_pos.2 hτ)
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-t / τ) * ∫ u, Real.exp (-u * t) ∂σ) (Set.Ioi 0) := by
    refine (he.mul_const (σ.real Set.univ)).mono' ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t / τ)).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have e : -t / τ = -τ⁻¹ * t := by ring
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) ?_).trans_eq (by rw [integral_const, smul_eq_mul, mul_one])
    filter_upwards [ae_nonneg hσ.nonneg] with u hu
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    nlinarith
  refine hb.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have h := hσ.corr t.toNNReal
  rw [Real.coe_toNNReal t (le_of_lt ht)] at h
  simp only [packetCorr, h]

omit [IsProbabilityMeasure P] in
/-- The equation e.packet is `Γ_{1/τ}[v] = ½ 𝔼[X_v(0)²]` (paper, line 5783). -/
private theorem isHalfTime_iff {v : Field} {σ : Measure ℝ} (hσ : IsResponseSpectrum φ P v σ) {τ : ℝ} (hτ : 0 < τ) :
    IsHalfTime φ P v τ ↔ responseForm φ P (1 / τ) v = 1 / 2 * packetCorr φ P v 0 := by
  have h := hσ.parts (1 / τ) (by positivity)
  have e : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / τ) * t) * observableCorr φ P (fieldPairing v) (fieldPairing v) t = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / τ) * packetCorr φ P v t := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [packetCorr]
    congr 2
    ring
  rw [e] at h
  change _ = packetCorr φ P v 0 - _ at h
  rw [one_div] at h ⊢
  constructor
  · intro H
    linarith [H.eq]
  · intro H
    exact ⟨hτ, integrableOn_corr hσ hτ, by linarith⟩

/-- A function which decreases continuously and strictly from `V > 0` to zero takes the value `V/2` exactly once. -/
private theorem existsUnique_half {f : ℝ → ℝ} {V : ℝ} (hV : 0 < V) (hc : ContinuousOn f (Set.Ioi 0)) (ha : StrictAntiOn f (Set.Ioi 0)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 V))
    (h1 : Tendsto f atTop (𝓝 0)) : ∃ κ, 0 < κ ∧ f κ = 1 / 2 * V ∧ ∀ κ', 0 < κ' → f κ' = 1 / 2 * V → κ' = κ := by
  obtain ⟨a, ha1, ha0⟩ := ((h0.eventually_const_lt (by linarith : 1 / 2 * V < V)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb1, hab⟩ := ((h1.eventually_lt_const (by linarith : 0 < 1 / 2 * V)).and (eventually_ge_atTop a)).exists
  have ha0 : 0 < a := ha0
  obtain ⟨κ, hκ, hfκ⟩ := intermediate_value_Icc' hab (hc.mono fun x hx => ha0.trans_le hx.1) ⟨hb1.le, ha1.le⟩
  have hκ0 : 0 < κ := ha0.trans_le hκ.1
  exact ⟨κ, hκ0, hfκ, fun κ' h h' => ha.injOn h hκ0 (h'.trans hfκ.symm)⟩

end PacketHalfTime

open PacketHalfTime

/-- **Lemma 15.11, The wave packet**, the half-time (`Phi44Eps.WavePacketResponse.partHalfTime.Stmt`; paper, `l.vol.packet`, line 5937). -/
theorem wavePacketResponseHalfTime : Phi44Eps.WavePacketResponse.partHalfTime.Stmt := by
  obtain ⟨ε₁, hε₁, H⟩ := responseRateDependenceCritical
  refine ⟨min ε₁ (1 / 5), by positivity, fun ε h0 hε g hg hg' Ω _ P _ W φ hφ ψ L hL => ?_⟩
  have hε5 : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, (hε.trans_le (min_le_right _ _)).le⟩
  intro v V
  obtain ⟨_, _, hψ⟩ := packetWaveNorms ψ
  obtain ⟨hv, -, hv1, -⟩ := hψ L hL
  change Summable fun x => |v x| at hv
  change ∑' x, v x ^ 2 = 1 at hv1
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  obtain ⟨σ, hσ⟩ := (responseSpectrum ε hε5 g hg hg').2 Ω P W φ hφ v hv
  have := hσ.finite
  have hcorr : packetCorr φ P v 0 = V := corr_zero hε5 hg hφ hv
  have hmass : σ.real Set.univ = V := by
    have h1 := hσ.corr 0
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h1
    rw [← h1, ← hcorr, packetCorr]
  obtain ⟨hm1, -, hm2⟩ := hσ.first_moment
  rw [hv1] at hm2
  have hV : 0 < V := by
    rw [← hmass]
    refine measureReal_nonneg.lt_of_ne' fun h => ?_
    have h2 : σ = 0 := Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h)
    rw [h2, integral_zero_measure] at hm2
    exact zero_ne_one hm2
  have hiff (τ : ℝ) (hτ : 0 < τ) : IsHalfTime φ P v τ ↔ responseForm φ P (1 / τ) v = 1 / 2 * V := by rw [isHalfTime_iff hσ hτ, hcorr]
  obtain ⟨f1, f2, -, f3, f4⟩ := (H ε h0 (hε.trans_le (min_le_left _ _)) g hg hg' Ω P W φ hφ).1 v hv hv0
  obtain ⟨κ, hκ, hκ1, hκ2⟩ := existsUnique_half hV f1 f2 f3 f4
  refine ⟨⟨summable_at hε5 hg hg' hφ hv, hσ.integrable⟩, hcorr, hV, ⟨1 / κ, (hiff _ (by positivity)).2 (by rwa [one_div_one_div]), fun τ hτ => ?_⟩, fun τ hτ => ⟨hiff τ hτ, fun h => ?_⟩⟩
  · rw [← hκ2 (1 / τ) (one_div_pos.2 hτ.pos) ((hiff τ hτ.pos).1 hτ), one_div_one_div]
  · have hκτ : 0 < 1 / τ := one_div_pos.2 hτ
    have h1 := jensen hσ.nonneg hm1 hm2 hV hmass hκτ
    rw [← hσ.quadratic _ hκτ, (hiff τ hτ).1 h] at h1
    have h2 : V * (1 / τ * V) ≤ V * 1 := by linarith
    have h3 := le_of_mul_le_mul_left h2 hV
    rwa [one_div_mul_eq_div, div_le_one hτ] at h3

end Phi44Eps.Proofs
