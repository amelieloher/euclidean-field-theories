module

public import KPZ.Proofs.SHF.Modulus.Kernel
public import KPZ.Statements.Window
import KPZ.Proofs.SHF.JunctionStarts
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Additivity.Weight

/-!
# A short removal changes a tested kernel little, in probability

For a test `G ≥ 0` and a path on `[S, T]`, `∫∫ G K^I_{S,T} = β · e^{G^I_{S,T}[ω_G]}` with the
deterministic law of ends `ω_G = β⁻¹ G(x,y) p_{T-S}(y-x) dx dy`, `β = ∫∫ G p_{T-S}`
(`mass_endLaw`). The removal of `J₀ = [r, r + ς]` multiplies the mass by the ratio `Ξ`, and
Corollary 3.3(i) of the SHF paper (`KPZ.SHF.junction_starts_partDeterministic`, Theorem 3.1 with
a deterministic law of ends) gives `E(Ξ - 1)² ≤ C/(1 + log(2/ς))`, uniformly in the window. With
`E e^{G^{I∖J₀}} = 1` and Markov's inequality, the difference of the two tested kernels is small
in probability (`removal_prob`).

Also: removing a null set of times from the active set does not change a kernel
(`transitionKernel_congr`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.ModulusProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]

/-- The density `G(x,y) p_{T'}(y-x)` of the law of ends, before normalisation. -/
@[expose] public noncomputable def endDensity (G : Plane × Plane → ℝ≥0∞) (T' : ℝ)
    (z : Plane × Plane) : ℝ≥0∞ :=
  G z * ENNReal.ofReal (heatKernel T' (z.2 - z.1))

/-- The deterministic law of ends `ω_G = β⁻¹ G(x,y) p_{T'}(y-x) dx dy`. -/
@[expose] public noncomputable def endLaw (G : Plane × Plane → ℝ≥0∞) (T' : ℝ) :
    Measure (Plane × Plane) :=
  (∫⁻ z, endDensity G T' z)⁻¹ • volume.withDensity (endDensity G T')

public theorem measurable_endDensity {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) (T' : ℝ) :
    Measurable (endDensity G T') :=
  hG.mul (measurable_heat _ measurable_snd measurable_fst)

public theorem isProbabilityMeasure_endLaw {G : Plane × Plane → ℝ≥0∞} {T' : ℝ}
    (h0 : ∫⁻ z, endDensity G T' z ≠ 0) (htop : ∫⁻ z, endDensity G T' z ≠ ⊤) :
    IsProbabilityMeasure (endLaw G T') := by
  constructor
  rw [endLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]

/-- `e^{G^I_{S,T}[ω_G]} = β⁻¹ ∫∫ G K^I_{S,T}`. -/
public theorem mass_endLaw {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) (hGt : ∀ z, G z ≠ ⊤)
    (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (S T : ℝ) (ω : Ω) :
    mass η d v ξ I S T (Kernel.const Ω (endLaw G (T - S))) ω =
      (∫⁻ z, endDensity G (T - S) z)⁻¹ * testedKernel η d v ξ I S T G ω := by
  rw [mass, Kernel.const_apply, endLaw, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_endDensity hG _)
      (ae_of_all _ fun z => ENNReal.mul_lt_top (hGt z).lt_top ENNReal.ofReal_lt_top),
    smul_eq_mul, testedKernel]
  congr 1
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, endDensity, transitionKernel]
  ring

omit [MeasurableSpace Ω] in
/-- Removing a null set of times from the active set does not change the kernel. -/
public theorem transitionKernel_congr (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {ξ : NoiseSpace l → Ω → ℝ} {I I' : Set ℝ} (hI : MeasurableSet I) (hI' : MeasurableSet I')
    {S T : ℝ} (h : I ∩ Icc S T =ᵐ[volume] I' ∩ Icc S T) (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I S T x y ω = transitionKernel η d v ξ I' S T x y ω := by
  have hw : ∀ X, weight η d v ξ (I ∩ Icc S T) X ω = weight η d v ξ (I' ∩ Icc S T) X ω :=
    fun X => Foundations.Additivity.weight_eq_of_ae η hd hv hl (hI.inter measurableSet_Icc)
      (hI'.inter measurableSet_Icc)
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top) h X ω
  simp only [transitionKernel, hw]

omit [MeasurableSpace Ω] in
/-- Removing a null set of times from the active set does not change a tested kernel. -/
public theorem testedKernel_congr (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {ξ : NoiseSpace l → Ω → ℝ} {I I' : Set ℝ} (hI : MeasurableSet I) (hI' : MeasurableSet I')
    {S T : ℝ} (h : I ∩ Icc S T =ᵐ[volume] I' ∩ Icc S T) (G : Plane × Plane → ℝ≥0∞) (ω : Ω) :
    testedKernel η d v ξ I S T G ω = testedKernel η d v ξ I' S T G ω := by
  unfold testedKernel
  simp only [transitionKernel_congr (η := η) hd hv hl hI hI' h]

/-- The elementary inequality behind `removal_prob`: if `|β m₁ - β m₂| > λ ≥ 0` with `m₂ > 0`,
then either `β m₂ > M` or `|m₁/m₂ - 1| > λ/M`. -/
theorem removal_cases {β m₁ m₂ lam M : ℝ} (hβ : 0 ≤ β) (hm₂ : 0 < m₂) (hM : 0 < M)
    (hlam : 0 ≤ lam) (h : lam < |β * m₁ - β * m₂|) :
    M < β * m₂ ∨ (lam / M) ^ 2 < (m₁ / m₂ - 1) ^ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hlM : 0 ≤ lam / M := div_nonneg hlam hM.le
  have h3 : |m₁ / m₂ - 1| ≤ lam / M := by
    rw [← abs_of_nonneg hlM]
    exact sq_le_sq.1 h2
  have h4 : β * m₁ - β * m₂ = β * m₂ * (m₁ / m₂ - 1) := by
    field_simp
  have h5 : |β * m₁ - β * m₂| ≤ M * (lam / M) := by
    rw [h4, abs_mul, abs_of_nonneg (mul_nonneg hβ hm₂.le)]
    exact mul_le_mul h1 h3 (abs_nonneg _) hM.le
  rw [mul_div_cancel₀ _ hM.ne'] at h5
  linarith

/-- Markov's inequality for the mass after the removal: `P(β e^{G'} ≥ M) ≤ β/M`. -/
theorem markov_mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : Ω → ℝ≥0∞}
    (hm : Measurable m) (h1 : ∫⁻ ω, m ω ∂P = 1) {β : ℝ≥0∞} (hβ : β ≠ ⊤) {M : ℝ}
    (hM : 0 < M) :
    P {ω | ENNReal.ofReal M ≤ β * m ω} ≤ β / ENNReal.ofReal M := by
  refine (meas_ge_le_lintegral_div (hm.const_mul β).aemeasurable
    (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top).trans_eq ?_
  rw [lintegral_const_mul' _ _ hβ, h1, mul_one]

/-- **A short removal, in probability**. For a test `G ≥ 0` and a path on `[S, T]`,
removing `J₀ = [r, r + ς]` (with `[r - ς/2, r + 3ς/2] ⊆ [S, T]`) changes `∫∫ G K^I_{S,T}` by more
than `λ` with probability at most `β/M + C M²/(λ² (1 + log(2/ς)))`, `β = ∫∫ G p_{T-S}`, for
every `M > 0`, uniformly in the window `𝔉(1)`. -/
public theorem removal_prob (η : Mollifier) : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (ς r S T : ℝ), 0 < ς → ς ≤ 2 → S + ς / 2 ≤ r → r + 3 * ς / 2 ≤ T →
    ∀ (I : Set ℝ), MeasurableSet I → Bornology.IsBounded I →
    ∀ (G : Plane × Plane → ℝ≥0∞), Measurable G → (∀ z, G z ≠ ⊤) →
    ∫⁻ z, endDensity G (T - S) z ≠ ⊤ →
    ∀ (lam M : ℝ), 0 < lam → 0 < M →
      P {ω | lam < |(testedKernel η d v ξ I S T G ω).toReal -
          (testedKernel η d v ξ (I \ Icc r (r + ς)) S T G ω).toReal|} ≤
        (∫⁻ z, endDensity G (T - S) z) / ENNReal.ofReal M +
          ENNReal.ofReal (C * M ^ 2 / (lam ^ 2 * (1 + Real.log (2 / ς)))) := by
  obtain ⟨C, hC, hj⟩ := junction_starts_partDeterministic η 1 le_rfl 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro d v hw Ω _ P _ ξ hξ ς r S T hς hς2 hSr hrT I hI hIb G hG hGt hβt lam M hlam hM
  set β := ∫⁻ z, endDensity G (T - S) z with hβdef
  have hST : S < T := by linarith
  have hdl : ENNReal.ofReal d ≤ (⊤ : ℝ≥0∞) := le_top
  have hwn := hξ.toIsWhiteNoise
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hI' : MeasurableSet (I \ Icc r (r + ς)) := hI.diff measurableSet_Icc
  have hmean (J : Set ℝ) (hJ : MeasurableSet J) :
      ∫⁻ ω, testedKernel η d v ξ J S T G ω ∂P = β :=
    lintegral_testedKernel hd hv hdl hwn hJ hST hG
  by_cases hβ0 : β = 0
  · have hz (J : Set ℝ) (hJ : MeasurableSet J) :
        ∀ᵐ ω ∂P, testedKernel η d v ξ J S T G ω = 0 :=
      (lintegral_eq_zero_iff (measurable_testedKernel hd hv hdl hwn hJ hST hG)).1
        ((hmean J hJ).trans hβ0)
    have hnull : P {ω | lam < |(testedKernel η d v ξ I S T G ω).toReal -
        (testedKernel η d v ξ (I \ Icc r (r + ς)) S T G ω).toReal|} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hz I hI, hz _ hI'] with ω h1 h2
      simp only [h1, h2, ENNReal.toReal_zero, sub_zero, abs_zero, not_lt]
      exact hlam.le
    rw [hnull]
    exact zero_le
  have hprob := isProbabilityMeasure_endLaw hβ0 hβt
  set ν₀ := endLaw G (T - S)
  set m₁ := mass η d v ξ I S T (Kernel.const Ω ν₀)
  set m₂ := mass η d v ξ (I \ Icc r (r + ς)) S T (Kernel.const Ω ν₀)
  have hQ (J : Set ℝ) (ω : Ω) : testedKernel η d v ξ J S T G ω =
      β * mass η d v ξ J S T (Kernel.const Ω ν₀) ω := by
    rw [mass_endLaw hG hGt, ← mul_assoc, ENNReal.mul_inv_cancel hβ0 hβt, one_mul]
  have hmeas (J : Set ℝ) (hJ : MeasurableSet J) :
      Measurable (mass η d v ξ J S T (Kernel.const Ω ν₀)) :=
    (((Foundations.measurability η d v ⊤ hd hv hdl Ω P ξ hwn S T hST).2 J hJ).2.2
      ν₀ hprob).1
  have hpos := (Foundations.massMeanOne η d v ⊤ hd hv hdl Ω P ξ hwn _ hI' S T hST ν₀ hprob)
  have hfin₁ := junction_mass_const_ne_top hwn η hd hv hdl hI S T ν₀
  have hfin₂ := junction_mass_const_ne_top hwn η hd hv hdl hI' S T ν₀
  have hJ := (hj d v hw ⊤ le_top le_top Ω P ξ hξ ς S r T hς hς2 hSr hrT I hI hIb ν₀ hprob
    univ MeasurableSet.univ).1
  simp only [Measure.restrict_univ, measure_univ, mul_one] at hJ
  -- the two events
  set A := {ω | ENNReal.ofReal M ≤ β * m₂ ω}
  set B := {ω | ENNReal.ofReal ((lam / M) ^ 2) ≤
    ENNReal.ofReal (((m₁ ω / m₂ ω).toReal - 1) ^ 2)}
  have hsub : {ω | lam < |(testedKernel η d v ξ I S T G ω).toReal -
        (testedKernel η d v ξ (I \ Icc r (r + ς)) S T G ω).toReal|} ⊆
      {ω | ¬ (m₁ ω ≠ ⊤ ∧ m₂ ω ≠ ⊤)} ∪ (A ∪ B) := by
    intro ω hω
    by_cases hg : m₁ ω ≠ ⊤ ∧ m₂ ω ≠ ⊤
    · right
      obtain ⟨h1, h2⟩ := hg
      have hm₂ : 0 < (m₂ ω).toReal := ENNReal.toReal_pos (hpos.1 ω).ne' h2
      simp only [mem_ofPred_eq, hQ, ENNReal.toReal_mul] at hω
      rcases removal_cases ENNReal.toReal_nonneg hm₂ hM hlam.le hω with hc | hc
      · left
        change ENNReal.ofReal M ≤ β * m₂ ω
        rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hβt h2), ENNReal.toReal_mul]
        exact ENNReal.ofReal_le_ofReal hc.le
      · right
        change ENNReal.ofReal ((lam / M) ^ 2) ≤ ENNReal.ofReal (((m₁ ω / m₂ ω).toReal - 1) ^ 2)
        rw [ENNReal.toReal_div]
        exact ENNReal.ofReal_le_ofReal hc.le
    · left
      exact hg
  have hN : P {ω | ¬ (m₁ ω ≠ ⊤ ∧ m₂ ω ≠ ⊤)} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hfin₁, hfin₂] with ω h1 h2
    simp only [not_not]
    exact ⟨h1, h2⟩
  have hA : P A ≤ β / ENNReal.ofReal M := markov_mass (hmeas _ hI') hpos.2 hβt hM
  have hB : P B ≤ ENNReal.ofReal (C * M ^ 2 / (lam ^ 2 * (1 + Real.log (2 / ς)))) := by
    have hlM : 0 < (lam / M) ^ 2 := by positivity
    have hmB : Measurable fun ω => ENNReal.ofReal (((m₁ ω / m₂ ω).toReal - 1) ^ 2) := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact ((((hmeas I hI).div (hmeas _ hI')).ennreal_toReal).sub_const 1).pow_const 2
    refine (meas_ge_le_lintegral_div hmB.aemeasurable (ENNReal.ofReal_pos.2 hlM).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hJ _).trans_eq ?_
    have hL : 0 < 1 + Real.log (2 / ς) := by
      have : 0 ≤ Real.log (2 / ς) := Real.log_nonneg ((one_le_div hς).2 hς2)
      linarith
    rw [← ENNReal.ofReal_div_of_pos hlM]
    congr 1
    field_simp
  calc P {ω | lam < |(testedKernel η d v ξ I S T G ω).toReal -
        (testedKernel η d v ξ (I \ Icc r (r + ς)) S T G ω).toReal|}
      ≤ P ({ω | ¬ (m₁ ω ≠ ⊤ ∧ m₂ ω ≠ ⊤)} ∪ (A ∪ B)) := measure_mono hsub
    _ ≤ P {ω | ¬ (m₁ ω ≠ ⊤ ∧ m₂ ω ≠ ⊤)} + (P A + P B) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ 0 + (β / ENNReal.ofReal M +
          ENNReal.ofReal (C * M ^ 2 / (lam ^ 2 * (1 + Real.log (2 / ς))))) := by
        rw [hN]
        exact add_le_add le_rfl (add_le_add hA hB)
    _ = _ := zero_add _

end KPZ.SHF.ModulusProof
