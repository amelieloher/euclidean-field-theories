module

public import KPZ.Proofs.Foundations.Information.LogLikelihood
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Relative entropy of an independent redraw

The likelihood ratio on the joint value space is the ratio of the two
conditional masses of the observed discrete variable. Independence identifies
the integration in the redrawn coordinate, as in the proof of Lemma 9.6 and
Step 2 of the proofs of Lemma 9.11 and Lemma 9.15.
-/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω α SG SA : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [mG : MeasurableSpace SG] [mA : MeasurableSpace SA]
    {X : Ω → α} {G : Ω → SG} {A : Ω → SA}

private theorem exists_condLawDiscrete_mass_factor {S : Type} [mS : MeasurableSpace S]
    (U : Ω → S) (hU : Measurable U) (hX : Measurable X) :
    ∃ p : S → α → ℝ≥0∞, (∀ a, Measurable fun u => p u a) ∧
      ∀ ω a, p (U ω) a = condLawDiscrete μ (mS.comap U) X ω {a} := by
  obtain ⟨_, hm, _⟩ :=
    condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX (mS.comap U) hU.comap_le
  have hf (a : α) := (hm {a}).exists_eq_measurable_comp
  choose v hv huv using hf
  exact ⟨fun u a => v a u, hv, fun ω a => (congrFun (huv a) ω).symm⟩

private theorem lintegral_redraw (hX : Measurable X) (hG : Measurable G) (hA : Measurable A)
    (hi : IndepFun G A μ) {q : SG → α → ℝ≥0∞}
    (hqm : ∀ a, Measurable fun g => q g a)
    (hq : ∀ ω a, q (G ω) a = condLawDiscrete μ (mG.comap G) X ω {a})
    {f : (SG × α) × SA → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂(μ.map (fun ω => (G ω, X ω))).prod (μ.map A)) =
      ∫⁻ ω, ∑' a : α, f ((G ω, a), A ω) * q (G ω) a ∂μ := by
  let ν := μ.map A
  let F (z : SG × α) := ∫⁻ a, f (z, a) ∂ν
  have hF : Measurable F := hf.lintegral_prod_right'
  calc
    _ = ∫⁻ ω, F (G ω, X ω) ∂μ := by
      rw [lintegral_prod _ hf.aemeasurable, ← lintegral_map hF (hG.prodMk hX)]
    _ = ∫⁻ ω, ∑' a : α, F (G ω, a) * q (G ω) a ∂μ := by
      have hGF (a : α) : Measurable[mG.comap G] (fun ω => F (G ω, a)) :=
        (hF.comp measurable_prodMk_right).comp (comap_measurable _)
      rw [← lintegral_condLawDiscrete_eval (μ := μ) hX hG.comap_le hGF]
      simp_rw [lintegral_countable', hq]
    _ = _ := by
      have hFx (a : α) : Measurable (fun z : SG × SA => f ((z.1, a), z.2) * q z.1 a) :=
        (hf.comp (by fun_prop)).mul ((hqm a).comp measurable_fst)
      have h1 (a : α) : Measurable (fun ω => F (G ω, a) * q (G ω) a) :=
        ((hF.comp measurable_prodMk_right).comp hG).mul ((hqm a).comp hG)
      have h2 (a : α) : Measurable (fun ω => f ((G ω, a), A ω) * q (G ω) a) :=
        (hFx a).comp (hG.prodMk hA)
      rw [lintegral_tsum (fun a => (h1 a).aemeasurable),
        lintegral_tsum (fun a => (h2 a).aemeasurable)]
      refine tsum_congr fun a => ?_
      let F' (z : SG × SA) := f ((z.1, a), z.2) * q z.1 a
      calc
        _ = ∫⁻ z, F' z ∂(μ.map G).prod ν := by
          rw [lintegral_prod _ (hFx a).aemeasurable,
            lintegral_map ((hFx a).lintegral_prod_right' (ν := ν)) hG]
          exact lintegral_congr fun ω =>
            (lintegral_mul_const'' _ ((show Measurable (fun a' => f ((G ω, a), a')) from
              hf.comp measurable_prodMk_left).aemeasurable)).symm
        _ = _ := by
          rw [← hi.map_prod_eq_prod_map_map hG.aemeasurable hA.aemeasurable,
            lintegral_map (hFx a) (hG.prodMk hA)]

public theorem condMutualInfoRedraw : CondMutualInfoRedraw.Stmt := by
  intro Ω mΩ μ hμ α mα cα sα SA SG mA mG X A G hX hA hG hind
  let g := mG.comap G
  let j := mA.comap A ⊔ g
  let _ : MeasurableSpace Ω := mΩ
  let U : Ω → SG × SA := fun ω => (G ω, A ω)
  let T : Ω → (SG × α) × SA := fun ω => ((G ω, X ω), A ω)
  let P := μ.map T
  let Q := (μ.map fun ω => (G ω, X ω)).prod (μ.map A)
  have hU : Measurable U := hG.prodMk hA
  have hT : Measurable T := (hG.prodMk hX).prodMk hA
  have hj : (mG.prod mA).comap U = j := by
    rw [MeasurableSpace.comap_prodMk]
    exact sup_comm _ _
  have hj' : j ≤ mΩ := sup_le hA.comap_le hG.comap_le
  have hgj : g ≤ j := le_sup_right
  obtain ⟨p, hpm, hp⟩ := exists_condLawDiscrete_mass_factor (μ := μ) G hG hX
  obtain ⟨q, hqm, hq⟩ := exists_condLawDiscrete_mass_factor (μ := μ) U hU hX
  -- The numerator is conditioned on both observations.
  change ∀ ω a, q (U ω) a = condLawDiscrete μ ((mG.prod mA).comap U) X ω {a} at hq
  rw [hj] at hq
  let r (t : (SG × α) × SA) : ℝ≥0∞ := q (t.1.1, t.2) t.1.2 / p t.1.1 t.1.2
  have hr : Measurable r := by
    have hnum : Measurable fun z : (SG × SA) × α => q z.1 z.2 :=
      measurable_from_prod_countable_left hqm
    have hden : Measurable fun z : SG × α => p z.1 z.2 :=
      measurable_from_prod_countable_left hpm
    have hproj : Measurable (fun t : (SG × α) × SA => ((t.1.1, t.2), t.1.2)) := by
      fun_prop
    exact (hnum.comp hproj).div (hden.comp measurable_fst)
  have hcancel : ∀ᵐ ω ∂μ, ∀ a, p (G ω) a * r ((G ω, a), A ω) = q (U ω) a := by
    obtain ⟨hprob, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX g hG.comap_le
    filter_upwards [hprob, ae_condLawDiscrete_absolutelyContinuous (μ := μ) hX hgj hj']
      with ω hprobω hacω a
    change p (G ω) a * (q (U ω) a / p (G ω) a) = q (U ω) a
    rw [hp, hq]
    exact ENNReal.mul_div_cancel' (fun h => hacω h) (fun h => (measure_ne_top _ _ h).elim)
  have hdensity : P = Q.withDensity r := by
    apply Measure.ext_of_lintegral
    intro f hf
    have htest (a : α) : Measurable[j] (fun ω => f ((G ω, a), A ω)) := by
      have hk : Measurable (fun z : SG × SA => f ((z.1, a), z.2)) := hf.comp (by fun_prop)
      rw [← hj]
      exact hk.comp (comap_measurable _)
    have hact := lintegral_condLawDiscrete_eval (μ := μ) hX hj' htest
    rw [lintegral_withDensity_eq_lintegral_mul Q hr hf]
    change (∫⁻ t, f t ∂μ.map T) = ∫⁻ t, r t * f t ∂Q
    have hrf : Measurable (fun t => r t * f t) := hr.mul hf
    rw [lintegral_map hf hT, lintegral_redraw hX hG hA hind hpm hp hrf]
    change (∫⁻ ω, f ((G ω, X ω), A ω) ∂μ) =
      ∫⁻ ω, ∑' a, (r ((G ω, a), A ω) * f ((G ω, a), A ω)) * p (G ω) a ∂μ
    rw [← hact]
    simp_rw [lintegral_countable', ← hq]
    apply lintegral_congr_ae
    filter_upwards [hcancel] with ω hw
    refine tsum_congr fun a => ?_
    rw [← hw a]
    ac_rfl
  have hac : P ≪ Q := hdensity ▸ withDensity_absolutelyContinuous Q r
  have hRN : P.rnDeriv Q =ᵐ[P] r :=
    hac.ae_le (hdensity ▸ Measure.rnDeriv_withDensity Q hr)
  have hRN' : ∀ᵐ ω ∂μ, P.rnDeriv Q (T ω) = r (T ω) := ae_of_ae_map hT.aemeasurable hRN
  obtain ⟨hPprob, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX j hj'
  obtain ⟨hQprob, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX g hG.comap_le
  have hlog : (fun ω => llr P Q (T ω)) =ᵐ[μ]
      fun ω => logCondMass μ j X ω - logCondMass μ g X ω := by
    filter_upwards [hRN', hPprob, hQprob,
      ae_condLawDiscrete_eval_ne_zero (μ := μ) hX hj',
      ae_condLawDiscrete_eval_ne_zero (μ := μ) hX hG.comap_le] with ω hω hPω hQω hP0 hQ0
    simp only [llr, logCondMass, measureReal_def]
    rw [hω]
    change Real.log ((q (U ω) (X ω) / p (G ω) (X ω)).toReal) = _
    rw [hq, hp, ENNReal.toReal_div, Real.log_div]
    · exact (ENNReal.toReal_pos hP0 (measure_ne_top _ _)).ne'
    · exact (ENNReal.toReal_pos hQ0 (measure_ne_top _ _)).ne'
  let l (ω : Ω) := logCondMass μ j X ω - logCondMass μ g X ω
  have hkl := klDiv_add_lintegral_llr_neg hac
  have hneg : (∫⁻ t, ENNReal.ofReal (-llr P Q t) ∂P) = ∫⁻ ω, ENNReal.ofReal (-l ω) ∂μ := by
    change (∫⁻ t, ENNReal.ofReal (-llr P Q t) ∂μ.map T) = _
    have hm : Measurable (fun t => ENNReal.ofReal (-llr P Q t)) :=
      (measurable_llr P Q).neg.ennreal_ofReal
    rw [lintegral_map hm hT]
    exact lintegral_congr_ae (hlog.fun_comp (fun v => ENNReal.ofReal (-v)))
  have hpos : (∫⁻ t, ENNReal.ofReal (llr P Q t) ∂P) = ∫⁻ ω, ENNReal.ofReal (l ω) ∂μ := by
    change (∫⁻ t, ENNReal.ofReal (llr P Q t) ∂μ.map T) = _
    rw [lintegral_map (measurable_llr P Q).ennreal_ofReal hT]
    exact lintegral_congr_ae (hlog.fun_comp ENNReal.ofReal)
  rw [hneg, hpos] at hkl
  obtain ⟨hfin, hinfo⟩ := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX
    hA.comap_le hG.comap_le
  change condMutualInfo μ X (mA.comap A) g = klDiv P Q
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top hfin)).1
    (hinfo.trans hkl.symm)

end KPZ
