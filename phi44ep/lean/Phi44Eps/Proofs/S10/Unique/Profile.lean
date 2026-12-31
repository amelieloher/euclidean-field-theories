module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Proofs.S10.Unique.Late
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S10.Unique.Limit
import Phi44Eps.Proofs.S10.Unique.Moments
import Phi44Eps.Proofs.S10.Unique.ShapeLimit

/-!
# The probability measures `P_R` converge

Paper `paper/phi44eps.tex`, lines 3417 and 3536. `P_R` is `χ̄_R` times the image of `μ_{1,R}` under `z ↦ z₂` (the first point of a configuration is at the origin), so its convergence follows from that of `μ_{1,R}` and `χ̄_R`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

section Lattice

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `μ_{1,R} = P_R/χ̄_R` (line 3417). (The proof is that of `FixedData.runningShape_one_eq`.) -/
private theorem shape_one (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    runningShape ε g lam R 1 = ENNReal.ofReal (scaledChi ε g lam R)⁻¹ • (runningProfile ε g lam R).map displacementConfig := by
  have H := shapeSeries ε g lam R hp hR hχ
  have hb : Function.Bijective FlowSeries.pinnedPair := by
    refine ⟨FlowSeries.pinnedPair_injective, fun x => ⟨x.1 (1 : Fin 2), Subtype.ext (funext fun i => ?_)⟩⟩
    change Fin 2 at i
    fin_cases i
    · exact (x.2 (0 : Fin 2) rfl).symm
    · rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_runningShape, lintegral_smul_measure, lintegral_map hf measurable_displacementConfig, lintegral_runningProfile, smul_eq_mul, ← ENNReal.tsum_mul_left,
    ← (Equiv.ofBijective _ hb).tsum_eq]
  refine tsum_congr fun z => ?_
  have e1 : shapeWeight ε g lam R (FlowSeries.pinnedPair z).1 = (scaledChi ε g lam R)⁻¹ * profileWeight ε g lam R z := by
    have h1 : signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair z).1 = twoPoint (cutLaw ε g lam R 0) z :=
      (FlowRunning.cumulant_pair hp hR _).trans rfl
    have h2 := H.chi_pos.ne'
    have h3 := (Real.rpow_pos_of_pos hR (alphaExp ε)).ne'
    have h4 : (((1 : ℕ) : ℝ) * alphaExp ε - 3 * (((1 : ℕ) : ℝ) - 1)) = alphaExp ε := by push_cast; ring
    rw [shapeWeight_fin, h1, h4, profileWeight, scaledChi, Real.rpow_neg hR.le]
    field_simp
    ring
  have e2 : (fun i => scaledSite R ((FlowSeries.pinnedPair z).1 i)) = displacementConfig (scaledSite R z) := by
    funext i
    change Fin 2 at i
    fin_cases i
    · change scaledSite R 0 = 0
      ext k
      simp [scaledSite, siteToSpace]
    · rfl
  have h0 : 0 ≤ (scaledChi ε g lam R)⁻¹ := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg hR.le _) H.chi_pos.le)
  change ENNReal.ofReal (shapeWeight ε g lam R (FlowSeries.pinnedPair z).1) * f (fun i => scaledSite R ((FlowSeries.pinnedPair z).1 i)) = _
  rw [e1, e2, ENNReal.ofReal_mul h0, mul_assoc]

/-- `P_R` from `μ_{1,R}`. -/
private theorem profile_eq (H : IsLaw ε g lam R) : runningProfile ε g lam R = ENNReal.ofReal (scaledChi ε g lam R) • (runningShape ε g lam R 1).map fun z => z (1 : Fin 2) := by
  have hm : Measurable fun z : Fin 2 → Space => z 1 := measurable_pi_apply 1
  have hX := H.scaledChi_pos
  rw [shape_one H.flow H.pos H.chi]
  change _ = ENNReal.ofReal (scaledChi ε g lam R) • Measure.map (fun z : Fin 2 → Space => z 1) (ENNReal.ofReal (scaledChi ε g lam R)⁻¹ • (runningProfile ε g lam R).map displacementConfig)
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_displacementConfig, smul_smul, ← ENNReal.ofReal_mul hX.le, mul_inv_cancel₀ hX.ne', ENNReal.ofReal_one, one_smul]
  exact Measure.map_id.symm

private theorem profile_univ (H : IsLaw ε g lam R) : runningProfile ε g lam R Set.univ = 1 := by
  obtain ⟨h0, h1⟩ := (shapeSeries ε g lam R H.flow H.pos H.chi).profile
  rw [← lintegral_one, lintegral_runningProfile]
  simp only [mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]

end Lattice

variable {ε : ℝ} {κ : Type} {l : Filter κ} {g : κ → ℝ≥0∞} {lam N : κ → ℝ}

/-- The candidate for `P_*`. -/
private noncomputable def candidate (ε : ℝ) : Measure Space := ENNReal.ofReal (fixedMass ε / cutMass ε 1) • (fixedShape ε 1).map fun z => z (1 : Fin 2)

private theorem finite_candidate (ε : ℝ) : IsFiniteMeasure (candidate ε) := by
  have h : IsFiniteMeasure (fixedShape ε 1) := by unfold fixedShape; infer_instance
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem integral_smul_map (c : ℝ) (hc : 0 ≤ c) (μ : Measure (Fin 2 → Space)) {F : Space → ℝ} (hF : Continuous F) :
    ∫ v, F v ∂(ENNReal.ofReal c • μ.map fun z => z (1 : Fin 2)) = c * ∫ z, F (z 1) ∂μ := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, integral_map (measurable_pi_apply 1).aemeasurable hF.aestronglyMeasurable, smul_eq_mul]

private theorem integrable_smul_map (c : ℝ) {μ : Measure (Fin 2 → Space)} {F : Space → ℝ} (hF : Continuous F) (h : Integrable (fun z : Fin 2 → Space => F (z 1)) μ) :
    Integrable F (ENNReal.ofReal c • μ.map fun z => z (1 : Fin 2)) :=
  ((integrable_map_measure hF.aestronglyMeasurable (measurable_pi_apply 1).aemeasurable).2 h).smul_measure ENNReal.ofReal_ne_top

private theorem tendsto_candidate [l.NeBot] (H : IsGood ε l g lam N) (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε)
    {F : Space → ℝ} (hF : Continuous F) {A : ℝ} {p : ℕ} (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) :
    Integrable F (candidate ε) ∧ (∀ᶠ k in l, Integrable F (runningProfile ε (g k) (lam k) (N k))) ∧
      Tendsto (fun k => ∫ z, F z ∂runningProfile ε (g k) (lam k) (N k)) l (𝓝 (∫ z, F z ∂candidate ε)) := by
  have hx : 0 < fixedMass ε / cutMass ε 1 := div_pos hy (cutMass_one_pos h1)
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have hF' : Continuous fun z : Fin 2 → Space => F (z 1) := hF.comp (continuous_apply 1)
  obtain ⟨a1, a2, a3⟩ := H.tendsto_shape H₁ h1 hy le_rfl (F := fun z : Fin 2 → Space => F (z 1)) hF' (A := A) (p := p) fun z =>
    (hA _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_pi_norm z 1) 1) p) hA0)
  refine ⟨integrable_smul_map _ hF a1, ?_, ?_⟩
  · filter_upwards [H.law, a2] with k k1 k2
    rw [profile_eq k1]
    exact integrable_smul_map _ hF k2
  · rw [candidate, integral_smul_map _ hx.le _ hF]
    refine ((H.tendsto_scaledChi h1).mul a3).congr' ?_
    filter_upwards [H.law] with k k1
    rw [profile_eq k1, integral_smul_map _ k1.scaledChi_pos.le _ hF]

private theorem fixedProfile_eq (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε) : fixedProfile ε = candidate ε := by
  have h : Tendsto (fun R : ℝ => toFinite (runningProfile ε 1 (criticalMass ε 1) R)) atTop (𝓝 ⟨candidate ε, finite_candidate ε⟩) := by
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
    refine (tendsto_candidate H₁ H₁ h1 hy F.continuous (A := ‖F‖) (p := 0) fun z => ?_).2.2.congr' ?_
    · rw [pow_zero, mul_one]
      exact F.norm_coe_le_norm z
    · filter_upwards [H₁.law] with R hR
      rw [toFinite_eq ⟨by rw [profile_univ hR]; exact ENNReal.one_lt_top⟩]
  rw [fixedProfile, h.limUnder_eq]
  rfl

/-- **`P_R` converges to `P_*`**, against continuous functions of polynomial growth, and `P_*` is a probability measure. -/
theorem IsGood.tendsto_profile [l.NeBot] (H : IsGood ε l g lam N) (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1)
    (hy : 0 < fixedMass ε) {F : Space → ℝ} (hF : Continuous F) {A : ℝ} {p : ℕ} (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) :
    Integrable F (fixedProfile ε) ∧ (∀ᶠ k in l, Integrable F (runningProfile ε (g k) (lam k) (N k))) ∧
      Tendsto (fun k => ∫ z, F z ∂runningProfile ε (g k) (lam k) (N k)) l (𝓝 (∫ z, F z ∂fixedProfile ε)) := by
  rw [fixedProfile_eq H₁ h1 hy]
  exact tendsto_candidate H H₁ h1 hy hF hA

theorem isProbabilityMeasure_fixedProfile (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) (h1 : ε < 1) (hy : 0 < fixedMass ε) :
    IsProbabilityMeasure (fixedProfile ε) := by
  have hfin : IsFiniteMeasure (fixedProfile ε) := by unfold fixedProfile; infer_instance
  have h := (H₁.tendsto_profile H₁ h1 hy (F := fun _ => 1) continuous_const (A := 1) (p := 0) fun z => by simp).2.2
  have h2 : ∫ _z, (1 : ℝ) ∂fixedProfile ε = 1 := by
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [H₁.law] with R hR
    rw [integral_const, measureReal_def, profile_univ hR, ENNReal.toReal_one, one_smul]
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h2
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h2⟩

end Phi44Eps.Proofs.FixedUnique
