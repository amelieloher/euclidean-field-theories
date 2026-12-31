module

public import YMFlow.M1.Defs.Lemmas
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc01

/-!
# CondLaw, helper: the noise field has a product density; Haar measure under one-link maps

`noiseField_eq`: the noise field is `c^n` times the product Haar measure with the density `∏ e^{-γρ(ζ_e)}`;
`lintegral_noise_mul`: for fixed `q`, `∫ G(ζ q) dnoise = c^n ∫ G(V) ∏ e^{-γ ρ(V_e q_e⁻¹)} dV`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

/-- The normalisation `c⁻¹` of the noise law with parameter `γ`. -/
def nfac (N : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  (∫⁻ V : SU N, ENNReal.ofReal (Real.exp (-γ * rho V)) ∂haarSU N)⁻¹

theorem lintegral_w_ne (γ : ℝ) :
    (∫⁻ V : SU N, ENNReal.ofReal (Real.exp (-γ * rho V)) ∂haarSU N) ≠ 0 ∧
    (∫⁻ V : SU N, ENNReal.ofReal (Real.exp (-γ * rho V)) ∂haarSU N) ≠ ⊤ := by
  have h := (isProbabilityMeasure_noiseLaw (N := N) γ).measure_univ
  unfold noiseLaw at h
  simp only [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul] at h
  generalize (∫⁻ V : SU N, ENNReal.ofReal (Real.exp (-γ * rho V)) ∂haarSU N) = I at h
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at h; simp at h
  · rw [h0] at h; simp at h

theorem nfac_ne (γ : ℝ) : nfac N γ ≠ 0 ∧ nfac N γ ≠ ⊤ := by
  obtain ⟨h0, h1⟩ := lintegral_w_ne (N := N) γ
  exact ⟨ENNReal.inv_ne_zero.2 h1, ENNReal.inv_ne_top.2 h0⟩

theorem measurable_w (γ : ℝ) :
    Measurable fun V : SU N => ENNReal.ofReal (Real.exp (-γ * rho V)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Lib.Misc.measurable_rho.const_mul _))

theorem w_le (γ : ℝ) (V : SU N) :
    ENNReal.ofReal (Real.exp (-γ * rho V)) ≤ ENNReal.ofReal (Real.exp (|γ| * 2)) := by
  obtain ⟨h0, h2⟩ := rho_mem_Icc V
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : |(-γ) * rho V| ≤ |γ| * 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact (le_abs_self _).trans this

/-- Fubini for a product of bounded functions of the coordinates. -/
theorem lintegral_pi_prod {ι : Type} [Fintype ι] (μ : Measure (SU N)) [IsFiniteMeasure μ]
    (f : ι → SU N → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ≥0, ∀ x, f i x ≤ C) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  have hfin : ∀ i x, f i x ≠ ⊤ := fun i x => by
    obtain ⟨C, hC⟩ := hb i
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x)
  have hg : ∀ i x, f i x = ENNReal.ofReal ((f i x).toReal) := fun i x =>
    (ENNReal.ofReal_toReal (hfin i x)).symm
  have hint : ∀ i, Integrable (fun x => (f i x).toReal) μ := fun i => by
    obtain ⟨C, hC⟩ := hb i
    refine Integrable.of_bound ((hf i).ennreal_toReal.aestronglyMeasurable) (C : ℝ) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal C.2 (by simpa using hC x)
  have h1 : ∀ x : ι → SU N, ∏ i, f i (x i) = ENNReal.ofReal (∏ i, (f i (x i)).toReal) := fun x => by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg]
    exact Finset.prod_congr rfl fun i _ => hg i (x i)
  have h2 : ∀ i, ∫⁻ x, f i x ∂μ = ENNReal.ofReal (∫ x, (f i x).toReal ∂μ) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall fun x =>
      ENNReal.toReal_nonneg)]
    exact lintegral_congr fun x => hg i x
  simp_rw [h1, h2]
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_fintype_prod_eq_prod
      (fun i x => (f i x).toReal), ENNReal.ofReal_prod_of_nonneg]
  · exact fun i _ => integral_nonneg fun x => ENNReal.toReal_nonneg
  · exact Integrable.fintype_prod (fun i => hint i)
  · exact Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg

theorem noiseField_eq (γ : ℝ) :
    noiseField N L γ = (nfac N γ ^ Fintype.card (Link (Torus L))) •
      (haarField L).withDensity fun ζ => ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e))) := by
  haveI := isProbabilityMeasure_haarSU N
  unfold noiseField
  refine Measure.pi_eq fun s hs => ?_
  have hD : Measurable fun ζ : Field (Torus L) (SU N) =>
      ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e))) :=
    Finset.measurable_prod _ fun e _ => (measurable_w γ).comp (measurable_pi_apply e)
  rw [Measure.smul_apply, withDensity_apply _ (MeasurableSet.univ_pi hs), smul_eq_mul,
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ x : Field (Torus L) (SU N),
      (Set.univ.pi s).indicator (fun ζ : Field (Torus L) (SU N) =>
        ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e)))) x =
        ∏ e, (s e).indicator (fun V : SU N => ENNReal.ofReal (Real.exp (-γ * rho V))) (x e) := by
    intro x
    by_cases h : ∀ e, x e ∈ s e
    · have : x ∈ Set.univ.pi s := fun e _ => h e
      simp [Set.indicator_of_mem this, Set.indicator_of_mem (h _)]
    · obtain ⟨e, he⟩ := not_forall.1 h
      have : x ∉ Set.univ.pi s := fun hx => he (hx e (Set.mem_univ _))
      rw [Set.indicator_of_notMem this]
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (Set.indicator_of_notMem he _)).symm
  simp_rw [h1]
  have hH : haarField L = Measure.pi fun _ : Link (Torus L) => haarSU N := rfl
  rw [hH, lintegral_pi_prod (haarSU N) _ ?_ ?_]
  · simp only [noiseLaw, Measure.smul_apply, withDensity_apply _ (hs _), smul_eq_mul,
      ← lintegral_indicator (hs _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rfl
  · exact fun e => (measurable_w γ).indicator (hs e)
  · intro e
    refine ⟨(ENNReal.ofReal (Real.exp (|γ| * 2))).toNNReal, fun x => ?_⟩
    rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact (Set.indicator_le_self' (fun _ _ => zero_le) x).trans (w_le γ x)

theorem haarField_map_mulRight (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (q : Field (Torus L) (SU N)) :
    (haarField L).map (fun ζ e => ζ e * q e) = haarField L := by
  have := Lib.Haar.haarField_map_lr hl hr (fun _ : Link (Torus L) => (1 : SU N)) q
  simpa only [one_mul, haarField] using this

theorem measurable_mulRight (q : Field (Torus L) (SU N)) :
    Measurable fun ζ : Field (Torus L) (SU N) => fun e => ζ e * q e :=
  measurable_pi_lambda _ fun e => (measurable_pi_apply e).mul_const _

theorem lintegral_noise_mul (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (γ : ℝ)
    (q : Field (Torus L) (SU N)) (G : Field (Torus L) (SU N) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ζ, G (fun e => ζ e * q e) ∂noiseField N L γ =
      nfac N γ ^ Fintype.card (Link (Torus L)) *
        ∫⁻ V, G V * ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (V e * (q e)⁻¹))) ∂haarField L := by
  have hD : Measurable fun ζ : Field (Torus L) (SU N) =>
      ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e))) :=
    Finset.measurable_prod _ fun e _ => (measurable_w γ).comp (measurable_pi_apply e)
  have hD' : Measurable fun V : Field (Torus L) (SU N) =>
      ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (V e * (q e)⁻¹))) :=
    Finset.measurable_prod _ fun e _ =>
      (measurable_w γ).comp (((measurable_pi_apply e).mul_const _))
  have hw : ∫⁻ ζ, G (fun e => ζ e * q e) ∂(haarField L).withDensity
      (fun ζ : Field (Torus L) (SU N) => ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e)))) =
      ∫⁻ ζ, (∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e)))) * G (fun e => ζ e * q e)
        ∂haarField L :=
    lintegral_withDensity_eq_lintegral_mul (haarField L) hD (hG.comp (measurable_mulRight q))
  rw [noiseField_eq, lintegral_smul_measure, smul_eq_mul, hw]
  congr 1
  have h1 : ∀ ζ : Field (Torus L) (SU N),
      (fun ζ => ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (ζ e)))) ζ * G (fun e => ζ e * q e) =
        (fun V : Field (Torus L) (SU N) => G V *
          ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (V e * (q e)⁻¹)))) (fun e => ζ e * q e) := by
    intro ζ
    simp only [mul_inv_cancel_right]
    exact mul_comm _ _
  simp_rw [h1]
  have hm := lintegral_map (μ := haarField L)
    (f := fun V : Field (Torus L) (SU N) =>
      G V * ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (V e * (q e)⁻¹)))) (hG.mul hD')
    (measurable_mulRight q)
  rw [haarField_map_mulRight hl hr] at hm
  rw [← hm]

end YMFlow.M1.CondLaw
