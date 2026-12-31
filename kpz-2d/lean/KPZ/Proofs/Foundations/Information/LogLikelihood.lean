module

public import KPZ.Proofs.Foundations.Information.LawIntegral
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Log-likelihood formula for conditional information

For the information in Section 9.1, integration over a
conditional law can be replaced by evaluation at the observed value. The
positive log-likelihood integral can be infinite. Its negative part has
integral at most one, so that retaining both parts gives an identity in
extended nonnegative reals.
-/

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace KPZ

section Likelihood

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem lintegral_llr_neg_le_one (h : P ≪ Q) :
    (∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P) ≤ 1 := by
  calc
    _ ≤ ∫⁻ x, Q.rnDeriv P x ∂P := by
      apply lintegral_mono_ae
      filter_upwards [exp_neg_llr h, Measure.rnDeriv_lt_top Q P] with x hx hfin
      calc
        ENNReal.ofReal (-llr P Q x) ≤ ENNReal.ofReal (Real.exp (-llr P Q x)) :=
          ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        _ = Q.rnDeriv P x := by rw [hx, ENNReal.ofReal_toReal hfin.ne]
    _ ≤ 1 := (Measure.lintegral_rnDeriv_le (μ := Q) (ν := P)).trans_eq (measure_univ (μ := Q))

public theorem klDiv_add_lintegral_llr_neg (h : P ≪ Q) :
    klDiv P Q + (∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P) =
      ∫⁻ x, ENNReal.ofReal (llr P Q x) ∂P := by
  let p := ∫⁻ x, ENNReal.ofReal (llr P Q x) ∂P
  let n := ∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P
  have hn : n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_llr_neg_le_one h)
  by_cases hi : Integrable (llr P Q) P
  · have hp : p ≠ ⊤ := ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2).ne
    have hk : klDiv P Q ≠ ⊤ := klDiv_ne_top h hi
    have he : (klDiv P Q).toReal = p.toReal - n.toReal := by
      rw [toReal_klDiv_of_measure_eq h (by simp),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    change klDiv P Q + n = p
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hk, hn⟩),
      ENNReal.toReal_add hk hn, he, sub_add_cancel]
    exact hp
  · have hp : p = ⊤ := by
      by_contra hp
      have hm := measurable_llr P Q
      have hmax (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
        exact max_eq_left zero_le
      have hpos : Integrable (fun x => max (llr P Q x) 0) P := by
        apply (lintegral_ofReal_ne_top_iff_integrable ((hm.max measurable_const).aestronglyMeasurable)
          (ae_of_all _ fun _ => le_max_right _ _)).1
        change (∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P) ≠ ⊤
        rwa [lintegral_congr (fun x => hmax (llr P Q x))]
      have hneg : Integrable (fun x => max (-llr P Q x) 0) P := by
        apply (lintegral_ofReal_ne_top_iff_integrable ((hm.neg.max measurable_const).aestronglyMeasurable)
          (ae_of_all _ fun _ => le_max_right _ _)).1
        change (∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P) ≠ ⊤
        rwa [lintegral_congr (fun x => hmax (-llr P Q x))]
      apply hi
      apply (hpos.sub hneg).congr
      exact ae_of_all _ fun x => max_zero_sub_max_neg_zero_eq_self (llr P Q x)
    change klDiv P Q + n = p
    simp only [klDiv_of_not_integrable hi, hp, top_add]

end Likelihood

section Discrete

variable {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

private theorem llr_ae_eq_log_mass_sub {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P ≪ Q) :
    llr P Q =ᵐ[P] fun a => Real.log (P.real {a}) - Real.log (Q.real {a}) := by
  have hP : ∀ᵐ a ∂P, P {a} ≠ 0 := by
    classical
    rw [ae_iff]
    simp only [not_not]
    rw [← Measure.sum_smul_dirac P, Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.2
    intro a
    by_cases ha : P {a} = 0 <;> simp [Measure.dirac_apply, ha]
  filter_upwards [hP] with a ha
  have hb : Q {a} ≠ 0 := fun hzero => ha (h hzero)
  have he := Measure.setLIntegral_rnDeriv' h (measurableSet_singleton a)
  rw [lintegral_singleton' (Measure.measurable_rnDeriv P Q)] at he
  have hr : P.rnDeriv Q a = P {a} / Q {a} := (ENNReal.eq_div_iff hb (measure_ne_top Q _)).2 (by simpa only [mul_comm] using he)
  rw [llr, hr, ENNReal.toReal_div, Real.log_div]
  · rfl
  · exact (ENNReal.toReal_pos ha (measure_ne_top P _)).ne'
  · exact (ENNReal.toReal_pos hb (measure_ne_top Q _)).ne'

variable {Ω : Type} {mΩ m n : MeasurableSpace Ω}
  {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] {X : Ω → α}

/-- Log of the conditional probability of the observed value. -/
@[expose] public noncomputable def logCondMass (μ : @Measure Ω mΩ) (m : MeasurableSpace Ω)
    (X : Ω → α) (ω : Ω) : ℝ :=
  Real.log ((condLawDiscrete μ m X ω).real {X ω})

private theorem log_condLaw_measurable (hX : Measurable[mΩ] X) (hmn : m ≤ n) (hn : n ≤ mΩ)
    (a : α) : Measurable[n] fun ω =>
      Real.log ((condLawDiscrete μ n X ω).real {a}) - Real.log ((condLawDiscrete μ m X ω).real {a}) := by
  obtain ⟨_, hpm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX n hn
  obtain ⟨_, hqm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m (hmn.trans hn)
  exact ((hpm {a}).ennreal_toReal.log).sub (((hqm {a}).mono hmn le_rfl).ennreal_toReal.log)

private theorem measurable_observed {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → α} (hX : Measurable X) {f : Ω → α → ℝ}
    (hf : ∀ a, Measurable (fun ω => f ω a)) : Measurable (fun ω => f ω (X ω)) :=
  (measurable_from_prod_countable_left (f := Function.uncurry f) hf).comp
    (measurable_id.prodMk hX)

public theorem measurable_logCondMass (hX : Measurable[mΩ] X) (hm : m ≤ mΩ) :
    Measurable[mΩ] (logCondMass μ m X) := by
  obtain ⟨_, hpm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  let f (ω : Ω) (a : α) : ℝ := Real.log ((condLawDiscrete μ m X ω).real {a})
  have hf (a : α) : Measurable[mΩ] (fun ω => f ω a) :=
    ((hpm {a}).mono hm le_rfl).ennreal_toReal.log
  exact @measurable_observed α _ _ _ Ω mΩ X hX f hf

private theorem measurable_lintegral_log_condLaw_neg (hX : Measurable[mΩ] X)
    (hmn : m ≤ n) (hn : n ≤ mΩ) :
    Measurable[mΩ] fun ω => ∫⁻ a,
      ENNReal.ofReal (-(Real.log ((condLawDiscrete μ n X ω).real {a}) -
        Real.log ((condLawDiscrete μ m X ω).real {a}))) ∂condLawDiscrete μ n X ω := by
  obtain ⟨_, hpm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX n hn
  let _ : MeasurableSpace Ω := mΩ
  simp_rw [lintegral_countable']
  exact Measurable.tsum fun a =>
    (((log_condLaw_measurable (μ := μ) hX hmn hn a).neg.ennreal_ofReal).mul (hpm {a})).mono hn le_rfl

public theorem condMutualInfo_add_lintegral_logCondMass_neg (hX : Measurable[mΩ] X)
    {𝒜 𝒢 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) (h𝒢 : 𝒢 ≤ mΩ) :
    let l := fun ω => logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω
    (∫⁻ ω, ENNReal.ofReal (-l ω) ∂μ) ≤ 1 ∧
      condMutualInfo μ X 𝒜 𝒢 + (∫⁻ ω, ENNReal.ofReal (-l ω) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (l ω) ∂μ := by
  dsimp only
  let n := 𝒜 ⊔ 𝒢
  have hn : n ≤ mΩ := sup_le h𝒜 h𝒢
  let p := condLawDiscrete μ n X
  let q := condLawDiscrete μ 𝒢 X
  let L (ω : Ω) (a : α) := Real.log ((p ω).real {a}) - Real.log ((q ω).real {a})
  have hL (a : α) : Measurable[n] (fun ω => L ω a) :=
    log_condLaw_measurable (μ := μ) hX le_sup_right hn a
  let neg (ω : Ω) := ∫⁻ a, ENNReal.ofReal (-L ω a) ∂p ω
  let pos (ω : Ω) := ∫⁻ a, ENNReal.ofReal (L ω a) ∂p ω
  have hneg := lintegral_condLawDiscrete_eval (μ := μ) hX hn (fun a => (hL a).neg.ennreal_ofReal)
  have hpos := lintegral_condLawDiscrete_eval (μ := μ) hX hn (fun a => (hL a).ennreal_ofReal)
  change (∫⁻ ω, ENNReal.ofReal (-L ω (X ω)) ∂μ) ≤ 1 ∧
    condMutualInfo μ X 𝒜 𝒢 + (∫⁻ ω, ENNReal.ofReal (-L ω (X ω)) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (L ω (X ω)) ∂μ
  change (∫⁻ ω, neg ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (-L ω (X ω)) ∂μ at hneg
  change (∫⁻ ω, pos ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (L ω (X ω)) ∂μ at hpos
  rw [← hneg, ← hpos]
  obtain ⟨hp, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX n hn
  obtain ⟨hq, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX 𝒢 h𝒢
  have hac := ae_condLawDiscrete_absolutelyContinuous (μ := μ) hX (m := 𝒢) (n := n) le_sup_right hn
  have hk : ∀ᵐ ω ∂μ, neg ω ≤ 1 ∧ klDiv (p ω) (q ω) + neg ω = pos ω := by
    filter_upwards [hp, hq, hac] with ω hpω hqω haω
    have hlog := llr_ae_eq_log_mass_sub haω
    have hpos' : (∫⁻ a, ENNReal.ofReal (llr (p ω) (q ω) a) ∂p ω) = pos ω :=
      lintegral_congr_ae (hlog.fun_comp ENNReal.ofReal)
    have hneg' : (∫⁻ a, ENNReal.ofReal (-llr (p ω) (q ω) a) ∂p ω) = neg ω :=
      lintegral_congr_ae (hlog.fun_comp (fun t => ENNReal.ofReal (-t)))
    exact ⟨hneg' ▸ lintegral_llr_neg_le_one haω,
      hpos' ▸ hneg' ▸ klDiv_add_lintegral_llr_neg haω⟩
  have hmneg : Measurable[mΩ] neg := measurable_lintegral_log_condLaw_neg (μ := μ) hX le_sup_right hn
  change (∫⁻ ω, neg ω ∂μ) ≤ 1 ∧ (∫⁻ ω, klDiv (p ω) (q ω) ∂μ) + (∫⁻ ω, neg ω ∂μ) =
    ∫⁻ ω, pos ω ∂μ
  refine ⟨(lintegral_mono_ae (hk.mono fun _ h => h.1)).trans_eq (by simp), ?_⟩
  rw [← lintegral_add_right _ hmneg]
  exact lintegral_congr_ae (hk.mono fun _ h => h.2)

end Discrete

end KPZ
