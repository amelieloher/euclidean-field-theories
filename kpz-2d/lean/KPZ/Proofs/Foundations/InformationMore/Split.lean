module

public import KPZ.Statements.Foundations.EntropySplit
public import KPZ.Proofs.Foundations.Information.ChainRule
import KPZ.Proofs.Foundations.Information.LogLikelihood
import KPZ.Proofs.Foundations.Information.LawIntegral

/-!
# Conditional information as a difference of entropies

`H(X | 𝒢) = I(X; 𝒜 | 𝒢) + H(X | 𝒜 ∨ 𝒢)` in `[0, ∞]`, used in
Section 9.1 and Step 4 of the proof of Lemma 9.13. The conditional entropy is the integral of the
surprise `-log P[X | m]` of the observed value (`lintegral_condLawDiscrete_eval`), and the chain
rule of `LogLikelihood.lean` for the log likelihood ratio `l` (`I + N(l) = P(l)` with
`N(l) ≤ 1`) is combined with the pointwise balance `a + (-l)⁺ = b + l⁺` for `a = b + l`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω α : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {X : Ω → α}

omit [IsProbabilityMeasure μ] in
/-- The mass of an atom of the conditional law. -/
public theorem condLawDiscrete_apply_singleton (m : MeasurableSpace Ω) (ω : Ω) (a : α) :
    condLawDiscrete μ m X ω {a} =
      ENNReal.ofReal (condExp m μ ((X ⁻¹' {a}).indicator fun _ => (1 : ℝ)) ω) := by
  rw [condLawDiscrete, Measure.sum_apply_of_countable, tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

omit [IsProbabilityMeasure μ] in
/-- The integrand of the conditional entropy is the surprise of the observed value, integrated
against the conditional law. -/
private theorem entropy_integrand (m : MeasurableSpace Ω) (ω : Ω) :
    (∑' a : α, ENNReal.ofReal (Real.negMulLog ((condLawDiscrete μ m X ω).real {a}))) =
      ∫⁻ a, ENNReal.ofReal (-Real.log ((condLawDiscrete μ m X ω).real {a}))
        ∂condLawDiscrete μ m X ω := by
  rw [lintegral_countable']
  refine tsum_congr fun a => ?_
  have hq : (condLawDiscrete μ m X ω).real {a} ≥ 0 := ENNReal.toReal_nonneg
  have hfin : condLawDiscrete μ m X ω {a} ≠ ⊤ := by
    rw [condLawDiscrete_apply_singleton]
    exact ENNReal.ofReal_ne_top
  rw [Real.negMulLog_def, show (fun x => -x * Real.log x) = fun x => x * -Real.log x by
    funext x; ring]
  rw [ENNReal.ofReal_mul hq, measureReal_def, ENNReal.ofReal_toReal hfin, mul_comm]

private theorem measurable_surprise (hX : Measurable[mΩ] X) {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (a : α) :
    Measurable[m] fun ω =>
      ENNReal.ofReal (-Real.log ((condLawDiscrete μ m X ω).real {a})) := by
  obtain ⟨_, hpm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  exact (hpm {a}).ennreal_toReal.log.neg.ennreal_ofReal

/-- The conditional entropy is the integral of the surprise of the observed value. -/
private theorem lintegral_entropy_eq (hX : Measurable[mΩ] X) {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) :
    (∫⁻ ω, ∑' a : α, ENNReal.ofReal
        (Real.negMulLog ((condLawDiscrete μ m X ω).real {a})) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (-logCondMass μ m X ω) ∂μ := by
  simp_rw [entropy_integrand (μ := μ) (X := X) m]
  exact lintegral_condLawDiscrete_eval (μ := μ) (X := X) hX hm
    (f := fun ω a => ENNReal.ofReal (-Real.log ((condLawDiscrete μ m X ω).real {a})))
    (measurable_surprise hX hm)

private theorem ae_logCondMass_nonpos (hX : Measurable[mΩ] X) {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) : ∀ᵐ ω ∂μ, logCondMass μ m X ω ≤ 0 := by
  obtain ⟨hP, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  filter_upwards [hP] with ω hp
  have hmass : (condLawDiscrete μ m X ω).real {X ω} ≤ 1 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
      ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := condLawDiscrete μ m X ω)))
  exact Real.log_nonpos ENNReal.toReal_nonneg hmass

private theorem ofReal_balance' {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = b + l) :
    ENNReal.ofReal a + ENNReal.ofReal (-l) = ENNReal.ofReal b + ENNReal.ofReal l := by
  rcases le_total 0 l with hl | hl
  · rw [h, ENNReal.ofReal_add hb hl, ENNReal.ofReal_of_nonpos (by linarith : -l ≤ 0), add_zero]
  · rw [ENNReal.ofReal_of_nonpos hl, add_zero, ← ENNReal.ofReal_add ha (by linarith)]
    congr 1
    linarith

private theorem lintegral_entropy_bot (hX : Measurable[mΩ] X) :
    (∫⁻ ω, ∑' a : α, ENNReal.ofReal
        (Real.negMulLog ((condLawDiscrete μ ⊥ X ω).real {a})) ∂μ) = discreteEntropy μ X := by
  obtain ⟨_, hm, hi⟩ := condLawDiscreteCharacterization Ω μ α X hX ⊥ bot_le
  have hmass : ∀ᵐ ω ∂μ, ∀ a : α, condLawDiscrete μ ⊥ X ω {a} = μ (X ⁻¹' {a}) := by
    refine ae_all_iff.2 fun a => ?_
    refine ae_of_ae_trim bot_le (μ := μ) (P := fun ω => condLawDiscrete μ ⊥ X ω {a} =
      μ (X ⁻¹' {a})) ?_
    have hconst : Measurable[⊥] (fun _ : Ω => μ (X ⁻¹' {a})) := measurable_const
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hm {a}) hconst fun B hB _ => ?_
    rw [setLIntegral_trim bot_le (hm {a}) hB, setLIntegral_trim bot_le hconst hB, hi {a} B hB]
    rcases MeasurableSpace.measurableSet_bot_iff.1 hB with rfl | rfl <;> simp
  have hc : (fun ω => ∑' a : α, ENNReal.ofReal
        (Real.negMulLog ((condLawDiscrete μ ⊥ X ω).real {a}))) =ᵐ[μ]
      fun _ => discreteEntropy μ X := by
    filter_upwards [hmass] with ω hω
    refine tsum_congr fun a => ?_
    rw [measureReal_def, hω a, measureReal_def]
  rw [lintegral_congr_ae hc, lintegral_const, measure_univ, mul_one]

public theorem condMutualInfoEntropySplit : CondMutualInfoEntropySplit.Stmt := by
  intro Ω mΩ μ hμ α mα cα sα X hX
  dsimp only
  refine ⟨lintegral_entropy_bot hX, ?_⟩
  intro 𝒜 𝒢 h𝒜 h𝒢
  have hn : 𝒜 ⊔ 𝒢 ≤ mΩ := sup_le h𝒜 h𝒢
  rw [lintegral_entropy_eq hX h𝒢, lintegral_entropy_eq hX hn]
  obtain ⟨hN, hI⟩ := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX h𝒜 h𝒢
  dsimp only at hN hI
  have hg : Measurable[mΩ] (logCondMass μ 𝒢 X) := measurable_logCondMass (μ := μ) hX h𝒢
  have hh : Measurable[mΩ] (logCondMass μ (𝒜 ⊔ 𝒢) X) := measurable_logCondMass (μ := μ) hX hn
  have hl : Measurable[mΩ] fun ω => logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω :=
    hh.sub hg
  have hNfin : (∫⁻ ω, ENNReal.ofReal (-(logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω)) ∂μ)
      ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hN
  have hbal : (∫⁻ ω, ENNReal.ofReal (-logCondMass μ 𝒢 X ω) ∂μ) +
      (∫⁻ ω, ENNReal.ofReal (-(logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (-logCondMass μ (𝒜 ⊔ 𝒢) X ω) ∂μ) +
      ∫⁻ ω, ENNReal.ofReal (logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω) ∂μ := by
    have h1 : Measurable[mΩ] fun ω => ENNReal.ofReal
        (-(logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω)) := hl.neg.ennreal_ofReal
    have h2 : Measurable[mΩ] fun ω => ENNReal.ofReal
        (logCondMass μ (𝒜 ⊔ 𝒢) X ω - logCondMass μ 𝒢 X ω) := hl.ennreal_ofReal
    rw [← lintegral_add_right _ h1, ← lintegral_add_right _ h2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_logCondMass_nonpos hX h𝒢, ae_logCondMass_nonpos hX hn] with ω h1 h2
    exact ofReal_balance' (by linarith) (by linarith) (by ring)
  apply (ENNReal.add_left_inj hNfin).1
  rw [hbal, ← hI]
  ring

end KPZ
