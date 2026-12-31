module

public import KPZ.Proofs.Foundations.Information.SigmaChain
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Chain rule for conditional mutual information

On the observed fiber of the first variable, the joint conditional mass
is the product of the mass of that fiber and the second conditional mass
after revealing the first variable. Taking logs gives the variable chain
rule, cited in Section 9.1 and Step 6 of the proof of Lemma 9.13.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω α β : Type} {mΩ m : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β}

private theorem ae_condLawDiscrete_pair_mass (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hm : m ≤ mΩ) :
    ∀ᵐ ω ∂μ, ∀ b : β, condLawDiscrete μ m (fun u => (X u, Y u)) ω {(X ω, b)} =
      condLawDiscrete μ m X ω {X ω} *
        condLawDiscrete μ (m ⊔ MeasurableSpace.comap X inferInstance) Y ω {b} := by
  let n := m ⊔ MeasurableSpace.comap X inferInstance
  have hn : n ≤ mΩ := sup_le hm hX.comap_le
  let J : Ω → α × β := fun ω => (X ω, Y ω)
  let p := condLawDiscrete μ m X
  let j := condLawDiscrete μ m J
  let q := condLawDiscrete μ n Y
  obtain ⟨_, hpm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  obtain ⟨_, hjm, hji⟩ :=
    condLawDiscreteCharacterization Ω (mΩ := mΩ) μ (α × β) J (hX.prodMk hY) m hm
  obtain ⟨_, hqm, hqi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ β Y hY n hn
  let K : Ω → Ω × α := fun ω => (ω, X ω)
  have hk : (m.prod inferInstance).comap K = n := by
    change (m.prod inferInstance).comap (fun ω => (id ω, X ω)) = n
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id]
  have hfixed (b : β) : ∀ᵐ ω ∂μ, j ω {(X ω, b)} = p ω {X ω} * q ω {b} := by
    have hmeas : Measurable[(m.prod inferInstance).comap K] (fun ω => q ω {b}) := by
      rw [hk]
      exact hqm {b}
    obtain ⟨F, hF, hfac⟩ :=
      @Measurable.exists_eq_measurable_comp Ω (Ω × α) ℝ≥0∞ (m.prod inferInstance)
        K (fun ω => q ω {b}) _ _ _ hmeas
    have hslice (a : α) : Measurable[m] (fun ω => F (ω, a)) :=
      hF.comp measurable_prodMk_right
    have hs (a : α) :
        (fun ω => j ω {(a, b)}) =ᵐ[μ] fun ω => p ω {a} * F (ω, a) := by
      refine ae_of_ae_trim hm (μ := μ) (P := fun ω => j ω {(a, b)} = p ω {a} * F (ω, a)) ?_
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hjm {(a, b)})
        ((hpm {a}).mul (hslice a)) fun B hB _ => ?_
      have hB' : MeasurableSet[mΩ] B := hm B hB
      have hE : MeasurableSet[n] (X ⁻¹' {a}) :=
        (show MeasurableSpace.comap X inferInstance ≤ n from le_sup_right) _
          ⟨{a}, measurableSet_singleton a, rfl⟩
      have hweight : Measurable[m] (B.indicator (fun ω => F (ω, a))) := (hslice a).indicator hB
      have hprod :
          (fun ω => p ω {a} * B.indicator (fun u => F (u, a)) ω) =
            B.indicator (fun ω => p ω {a} * F (ω, a)) := by
        funext ω
        by_cases h : ω ∈ B <;> simp [h]
      have hmf : Measurable[m] (fun ω => p ω {a} * F (ω, a)) := (hpm {a}).mul (hslice a)
      rw [setLIntegral_trim hm (hjm {(a, b)}) hB, setLIntegral_trim hm hmf hB, hji {(a, b)} B hB]
      have hFq :
          (∫⁻ ω in B ∩ X ⁻¹' {a}, F (ω, a) ∂μ) =
            ∫⁻ ω in B ∩ X ⁻¹' {a}, q ω {b} ∂μ := by
        apply lintegral_congr_ae
        exact (ae_restrict_iff' (hB'.inter (hX (measurableSet_singleton a)))).2
          (ae_of_all _ fun ω hω => by
            have ha : X ω = a := hω.2
            have he := congrFun hfac ω
            exact ((congrArg (fun x => F (ω, x)) ha).symm).trans
              (show q ω {b} = F (ω, X ω) from he).symm)
      symm
      calc
        (∫⁻ ω in B, p ω {a} * F (ω, a) ∂μ) =
            ∫⁻ ω, p ω {a} * B.indicator (fun u => F (u, a)) ω ∂μ := by
          rw [hprod, lintegral_indicator hB']
        _ = ∫⁻ ω in X ⁻¹' {a}, B.indicator (fun u => F (u, a)) ω ∂μ :=
          lintegral_condLawDiscrete_singleton_mul hX hm a hweight
        _ = ∫⁻ ω in B ∩ X ⁻¹' {a}, F (ω, a) ∂μ := by
          rw [lintegral_indicator hB', Measure.restrict_restrict hB']
        _ = ∫⁻ ω in B ∩ X ⁻¹' {a}, q ω {b} ∂μ := hFq
        _ = μ ((B ∩ X ⁻¹' {a}) ∩ Y ⁻¹' {b}) :=
          hqi {b} _ (((show m ≤ n from le_sup_left) B hB).inter hE)
        _ = μ (B ∩ J ⁻¹' {(a, b)}) := by
          congr 1
          ext ω
          simp [J, and_assoc]
    filter_upwards [ae_all_iff.2 hs] with ω hω
    have he : q ω {b} = F (ω, X ω) := congrFun hfac ω
    rw [he]
    exact hω (X ω)
  exact ae_all_iff.2 hfixed

private theorem ae_logCondMass_pair (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hm : m ≤ mΩ) :
    ∀ᵐ ω ∂μ, logCondMass μ m (fun u => (X u, Y u)) ω =
      logCondMass μ m X ω + logCondMass μ (m ⊔ MeasurableSpace.comap X inferInstance) Y ω := by
  let n := m ⊔ MeasurableSpace.comap X inferInstance
  have hn : n ≤ mΩ := sup_le hm hX.comap_le
  obtain ⟨hp, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  obtain ⟨hq, _, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ β Y hY n hn
  filter_upwards [ae_condLawDiscrete_pair_mass (μ := μ) hX hY hm, hp, hq,
    ae_condLawDiscrete_eval_ne_zero (μ := μ) hX hm,
    ae_condLawDiscrete_eval_ne_zero (μ := μ) hY hn] with ω hw hpω hqω hp0 hq0
  unfold logCondMass
  simp only [measureReal_def]
  rw [hw (Y ω), ENNReal.toReal_mul, Real.log_mul]
  · exact (ENNReal.toReal_pos hp0 (measure_ne_top _ _)).ne'
  · exact (ENNReal.toReal_pos hq0 (measure_ne_top _ _)).ne'

public theorem condMutualInfoChainRule : CondMutualInfoChainRule.Stmt := by
  intro Ω mΩ μ hμ α β mα cα sα mβ cβ sβ X Y hX hY 𝒜 𝒜' 𝒢 h𝒜 h𝒜' h𝒢
  refine ⟨condMutualInfo_sup_eq_add hX h𝒜 h𝒜' h𝒢, ?_⟩
  let n := 𝒜 ⊔ 𝒢
  let s := mα.comap X
  have hn : n ≤ mΩ := sup_le h𝒜 h𝒢
  have hs : s ≤ mΩ := hX.comap_le
  have hJ := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) (hX.prodMk hY) h𝒜 h𝒢
  have hX' := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX h𝒜 h𝒢
  have hY' := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hY h𝒜 (sup_le h𝒢 hs)
  have hjoin : 𝒜 ⊔ (𝒢 ⊔ s) = n ⊔ s := (sup_assoc _ _ _).symm
  rw [hjoin] at hY'
  have hg := (measurable_logCondMass (μ := μ) hX hn).sub
    (measurable_logCondMass (μ := μ) hX h𝒢)
  have hh := (measurable_logCondMass (μ := μ) hY (sup_le hn hs)).sub
    (measurable_logCondMass (μ := μ) hY (sup_le h𝒢 hs))
  refine @condMutualInfo_eq_add_of_logCondMass Ω mΩ μ
    (logCondMass μ n (fun ω => (X ω, Y ω)) - logCondMass μ 𝒢 (fun ω => (X ω, Y ω)))
    _ _ hg hh ?_ _ _ _ hJ hX' hY'
  filter_upwards [ae_logCondMass_pair (μ := μ) hX hY hn,
    ae_logCondMass_pair (μ := μ) hX hY h𝒢] with ω htop hbase
  simp only [Pi.sub_apply]
  rw [htop, hbase]
  ring

end KPZ
