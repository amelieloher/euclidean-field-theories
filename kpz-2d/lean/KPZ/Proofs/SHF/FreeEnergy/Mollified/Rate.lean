module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Defs.Strong.Units
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Transform
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Bound
import KPZ.Proofs.Strong.TheoremA
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Foundations.Measurability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The rate of convergence of the free energy (Theorem 6.3(a))

Source: `paper-shf/sections/06-fluctuations.tex:224-228, 262-266` (Theorem 6.3(a) and the end of
its proof).

* `growth_bound`: Theorem A of paper 2 with `S = 1` (where `A = 1`): `A_v(S) ≤ C S^{1/2-δ}` for
  `S ≥ 1`, with `0 < δ < 1/4`;
* `rate`: for `v, ε > 0` and `p ≥ 1`, `‖P_T/T - ε^{-2} p_ρ(v)‖_p ≤ K T^{-(1/2+δ)}` for large `T`
  (from (e.E.goal) in units of `R_*`, `core_bound`, and the growth bound);
* `ae_tendsto_of_tsum`: if `∑ ‖Y_n‖₂² < ∞` then `Y_n → 0` almost surely (Borel-Cantelli in the
  form of the monotone convergence theorem);
* `measurable_freeEnergyVariable`: the three variables are measurable.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.MollifiedEnds

/-- **Theorem A of paper 2 at `S = 1`**: `A_v(S) ≤ C S^{1/2-δ}` for `S ≥ 1` and `0 < v ≤ V`. -/
theorem growth_bound (η : Mollifier) {V : ℝ} (hV : 0 < V) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 1 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ v : ℝ, 0 < v → v ≤ V → ∀ S : ℝ, 1 ≤ S →
        twoEndedGrowthSize η (Strong.starCutoff v) v P ξ S ≤ C * S ^ (1 / 2 - δ) := by
  obtain ⟨δ, C, hδ, hδ4, hC, hA⟩ := Strong.TheoremA.proof η V hV
  refine ⟨δ, C, hδ, hδ4, hC, fun Ω _ P _ ξ hξ v hv hvV S hS => ?_⟩
  have h := (hA Ω P ξ hξ v hv hvV 1 S le_rfl hS).2
  have h1 : Strong.size η v P ξ 1 = 1 := by
    rw [Strong.size_eq_twoEndedGrowthSize hξ]
    exact Strong.twoEndedGrowthSize_eq_one hξ (by norm_num)
  rwa [h1, div_one, div_one, Strong.size_eq_twoEndedGrowthSize hξ] at h

variable {η : Mollifier} {Ω : Type} [MeasurableSpace Ω]

/-- Gains of deterministic laws are measurable. -/
theorem measurable_gainOf {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) (μ : Measure (Plane × Plane))
    [IsProbabilityMeasure μ] : Measurable (gainOf η d v ξ I s t μ) := by
  have hm := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 I hI).2.2 μ
    inferInstance
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp hm.1)

/-- The three variables are measurable. -/
theorem measurable_freeEnergyVariable {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) {ε v : ℝ} (hε : 0 < ε)
    (hv : 0 < v) {T : ℝ} (hT : 0 < T) (i : Fin 3) :
    Measurable (freeEnergyVariable i η ε v ξ T) := by
  obtain ⟨ξ', b, hξ', he⟩ := variable_eq_gainOf (η := η) hξ hε hv hT i
  have hS : 0 < T / (ε * Real.exp (2 * Real.pi / v)) ^ 2 := by positivity
  have := isProbabilityMeasure_coreLaw b hS
  rw [funext he]
  exact measurable_gainOf hξ'.toIsWhiteNoise (Real.exp_pos _) hv.le measurableSet_Icc hS _

/-- `ε^{-2} γ e^{-4π/v} = T⁻¹ γ T/(ε e^{2π/v})²`. -/
theorem limit_eq {ε v : ℝ} (hε : 0 < ε) (γ : ℝ) {T : ℝ} (hT : 0 < T) :
    (ε ^ 2)⁻¹ * (γ * Real.exp (-(4 * Real.pi / v))) =
      T⁻¹ * (γ * (T / (ε * Real.exp (2 * Real.pi / v)) ^ 2)) := by
  have hE : Real.exp (-(4 * Real.pi / v)) = ((Real.exp (2 * Real.pi / v)) ^ 2)⁻¹ := by
    rw [Real.exp_neg, sq, ← Real.exp_add]
    congr 2
    ring
  have := Real.exp_pos (2 * Real.pi / v)
  rw [hE]
  field_simp

/-- **The rate**: `‖P_T/T - ε^{-2} p_ρ(v)‖_p ≤ K T^{-(1/2+δ)}` for `T ≥ T₀`. -/
theorem rate {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) (i : Fin 3) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ K δ T₀ : ℝ, 0 ≤ K ∧ 0 < δ ∧ 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      eLpNorm (fun ω => freeEnergyVariable i η ε v ξ T ω / T -
          (ε ^ 2)⁻¹ * (velocity η (Strong.starCutoff v) v P ξ * Real.exp (-(4 * Real.pi / v))))
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (K * T ^ (-(1 / 2 + δ))) := by
  obtain ⟨δ, C, hδ, hδ4, hC, hG⟩ := growth_bound η hv
  set a := ε * Real.exp (2 * Real.pi / v) with ha_def
  have ha : 0 < a := mul_pos hε (Real.exp_pos _)
  have ha2 : 0 < a ^ 2 := by positivity
  set Kc := MollifiedEnds.coreConst η v p
  have hKc : 0 < Kc := coreConst_pos η hp
  set q := (a ^ 2) ^ (1 / 2 - δ)
  have hq : 0 < q := Real.rpow_pos_of_pos ha2 _
  refine ⟨Kc * (1 / v + C / q), δ, 2 * a ^ 2 + 1, by positivity, hδ, by linarith, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set S := T / a ^ 2 with hS_def
  have hS : 2 ≤ S := by
    rw [hS_def, le_div_iff₀ ha2]
    linarith
  set γ := velocity η (Strong.starCutoff v) v P ξ
  obtain ⟨ξ', b, hξ', he⟩ := variable_eq_gainOf (η := η) hξ hε hv hT0 i
  have hcore := core_bound (η := η) hv hp hv le_rfl hξ' hS b
  have hd : 0 < Strong.starCutoff v := Real.exp_pos _
  rw [Strong.velocity_congr hd hv.le hξ'.toIsWhiteNoise hξ.toIsWhiteNoise,
    Strong.twoEndedGrowthSize_congr hd hv.le hξ'.toIsWhiteNoise hξ.toIsWhiteNoise hS] at hcore
  have hfun : (fun ω => freeEnergyVariable i η ε v ξ T ω / T -
      (ε ^ 2)⁻¹ * (γ * Real.exp (-(4 * Real.pi / v)))) =
      T⁻¹ • fun ω => gainOf η (Strong.starCutoff v) v ξ' (Icc 0 S) 0 S (coreLaw b S) ω -
        γ * S := by
    funext ω
    rw [Pi.smul_apply, he ω, limit_eq hε γ hT0, smul_eq_mul]
    ring
  rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hT0.le)]
  refine (mul_le_mul_right hcore _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hT0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := T ^ (-(1 / 2 + δ))
  have hu : T⁻¹ * T ^ (1 / 2 - δ) = u := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0]
    congr 1
    ring
  have hTu : T⁻¹ ≤ u := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hA := hG Ω P ξ hξ.toIsWhiteNoise v hv le_rfl S (by linarith)
  have hSpow : S ^ (1 / 2 - δ) = T ^ (1 / 2 - δ) / q := Real.div_rpow hT0.le ha2.le _
  have h1 : T⁻¹ * (Kc * (1 / v + twoEndedGrowthSize η (Strong.starCutoff v) v P ξ S)) ≤
      T⁻¹ * (Kc * (1 / v + C * S ^ (1 / 2 - δ))) := by
    gcongr
  have h2 : T⁻¹ * (Kc * (1 / v + C * S ^ (1 / 2 - δ))) =
      Kc * (1 / v * T⁻¹ + C / q * (T⁻¹ * T ^ (1 / 2 - δ))) := by
    rw [hSpow]
    ring
  rw [hu] at h2
  have h3 : Kc * (1 / v * T⁻¹ + C / q * u) ≤ Kc * (1 / v + C / q) * u := by
    rw [show Kc * (1 / v + C / q) * u = Kc * (1 / v * u + C / q * u) by ring]
    gcongr
  linarith

/-- **Borel-Cantelli in `L²`**: if `∑ ‖Y_n‖₂² < ∞` then `Y_n → 0` almost surely. -/
theorem ae_tendsto_of_tsum {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hm : ∀ n, AEMeasurable (Y n) P)
    (hs : ∑' n, eLpNorm (Y n) (ENNReal.ofReal 2) P ^ (2 : ℝ) ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  have hint : ∀ n, ∫⁻ ω, ‖Y n ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm (Y n) (ENNReal.ofReal 2) P ^ (2 : ℝ) := by
    intro n
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := Y n) (p := 2) two_ne_zero
      (hm n).aestronglyMeasurable
    rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
    simpa using h.symm
  have hmeas : ∀ n, AEMeasurable (fun ω => ‖Y n ω‖ₑ ^ (2 : ℝ)) P :=
    fun n => (hm n).enorm.pow_const _
  have hsum : ∫⁻ ω, ∑' n, ‖Y n ω‖ₑ ^ (2 : ℝ) ∂P ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    simp_rw [hint]
    exact hs
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hsum] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun n => ‖Y n ω‖ₑ) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h0
    simp only [Function.comp_def, ← ENNReal.rpow_mul] at this
    norm_num at this
    exact this
  exact tendsto_zero_iff_enorm_tendsto_zero.2 h1

end KPZ.SHF.MollifiedEnds
