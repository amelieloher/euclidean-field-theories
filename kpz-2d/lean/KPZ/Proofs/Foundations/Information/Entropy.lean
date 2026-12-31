module

public import KPZ.Proofs.Foundations.Information.SigmaChain

/-!
# Entropy bound for conditional information

With trivial conditioning, the positive part of the log likelihood is at most
the surprise of the observed value. The sigma-field chain rule then gives
the bound with arbitrary conditioning, as used in
the proof of Lemma 9.5 and Step 6 of the proof of Lemma 9.13.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω α : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {X : Ω → α}

private theorem ae_condLawDiscrete_bot_mass (hX : Measurable X) :
    ∀ᵐ ω ∂μ, ∀ a : α, condLawDiscrete μ ⊥ X ω {a} = μ (X ⁻¹' {a}) := by
  obtain ⟨_, hm, hi⟩ := condLawDiscreteCharacterization Ω μ α X hX ⊥ bot_le
  refine ae_all_iff.2 fun a => ?_
  refine ae_of_ae_trim bot_le (μ := μ) (P := fun ω => condLawDiscrete μ ⊥ X ω {a} =
    μ (X ⁻¹' {a})) ?_
  have hconst : Measurable[⊥] (fun _ : Ω => μ (X ⁻¹' {a})) := measurable_const
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hm {a}) hconst fun B hB _ => ?_
  rw [setLIntegral_trim bot_le (hm {a}) hB, setLIntegral_trim bot_le hconst hB, hi {a} B hB]
  rcases MeasurableSpace.measurableSet_bot_iff.1 hB with rfl | rfl <;> simp

private theorem lintegral_surprise_eq_entropy (hX : Measurable X) :
    (∫⁻ ω, ENNReal.ofReal (-Real.log (μ.real (X ⁻¹' {X ω}))) ∂μ) = discreteEntropy μ X := by
  let f (a : α) := ENNReal.ofReal (-Real.log (μ.real (X ⁻¹' {a})))
  change (∫⁻ ω, f (X ω) ∂μ) = discreteEntropy μ X
  rw [← lintegral_map (measurable_of_countable f) hX, lintegral_countable', discreteEntropy]
  refine tsum_congr fun a => ?_
  rw [Measure.map_apply hX (measurableSet_singleton a)]
  have hf : μ.real (X ⁻¹' {a}) ≥ 0 := ENNReal.toReal_nonneg
  rw [Real.negMulLog_def]
  change f a * μ (X ⁻¹' {a}) =
    ENNReal.ofReal (-μ.real (X ⁻¹' {a}) * Real.log (μ.real (X ⁻¹' {a})))
  rw [neg_mul, ← mul_neg, ENNReal.ofReal_mul hf, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  rfl

private theorem condMutualInfo_bot_le_entropy (hX : Measurable X) {𝒜 : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) :
    condMutualInfo μ X 𝒜 ⊥ ≤ discreteEntropy μ X := by
  have hI := (condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX h𝒜 bot_le).2
  rw [sup_bot_eq] at hI
  obtain ⟨hP, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX 𝒜 h𝒜
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (logCondMass μ 𝒜 X ω - logCondMass μ ⊥ X ω) ∂μ := by
      rw [← hI]
      exact le_self_add
    _ ≤ ∫⁻ ω, ENNReal.ofReal (-Real.log (μ.real (X ⁻¹' {X ω}))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hP, ae_condLawDiscrete_bot_mass (μ := μ) hX] with ω hp hq
      have hmass : (condLawDiscrete μ 𝒜 X ω).real {X ω} ≤ 1 :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
          (measure_mono (subset_univ _) |>.trans_eq (measure_univ (μ := condLawDiscrete μ 𝒜 X ω)))
      apply ENNReal.ofReal_le_ofReal
      unfold logCondMass
      have hq' : (condLawDiscrete μ ⊥ X ω).real {X ω} = μ.real (X ⁻¹' {X ω}) :=
        congrArg ENNReal.toReal (hq (X ω))
      rw [hq']
      simpa only [zero_sub, measureReal_def] using
        (sub_le_sub_right (Real.log_nonpos ENNReal.toReal_nonneg hmass)
          (Real.log (μ.real (X ⁻¹' {X ω}))))
    _ = _ := lintegral_surprise_eq_entropy hX

public theorem condMutualInfoLeEntropy : CondMutualInfoLeEntropy.Stmt := by
  intro Ω mΩ μ hμ α mα cα sα X hX 𝒜 𝒢 h𝒜 h𝒢
  have hc := condMutualInfo_sup_eq_add (μ := μ) hX h𝒢 h𝒜 bot_le
  rw [sup_bot_eq] at hc
  calc
    condMutualInfo μ X 𝒜 𝒢 ≤ condMutualInfo μ X (𝒢 ⊔ 𝒜) ⊥ := by
      rw [hc]
      exact le_add_self
    _ ≤ discreteEntropy μ X := condMutualInfo_bot_le_entropy (mΩ := mΩ) hX (sup_le h𝒢 h𝒜)

end KPZ
