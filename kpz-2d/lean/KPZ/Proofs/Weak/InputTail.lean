module

public import KPZ.Statements.Weak.InputTail
import KPZ.Proofs.Weak.SmallTorus.SmoothedHeightGrowth
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.FeynmanKac.Shift

/-!
# Paper 1, Lemma A.7, second bound: the tail of `m_s`

Lemma A.7 (`l.input`, `paper-weak/sections/08-decay.tex:361-366`), second bound
(`KPZ.Weak.InputTail.Stmt`), on every torus of side `L ≥ 1`. It follows from the path-tail clause of
`KPZ.Weak.smoothedHeightGrowth` (Lemma 8.11 of the original paper for `1 ≤ l < ∞`) at `t = 0`, `b = s`,
`y = 0`, `T₁ = 2`: the active set `[0,0] ∩ [0,s]` is a null set of times, so the weight of a path
does not depend on the path, the sampled law is the law of the bridges mixed over
`m_s ⊗ δ_0`, and its time-`0` marginal is `E[m_s]`, since a bridge starts at its first end point.
For `D ≥ 2` the event `|a| ≥ D` is in the event `sup_r |Y_r| > D/2`; for `1 ≤ D < 2` the total mass
`1` suffices. Since the bound depends only on the law `μ` of `H₀`, the noise and the independent
`H₀` are built on a product space.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak.InputTailProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}

/-- The profile of a path over a null set of times is `0`. -/
theorem pathProfile_of_null {I : Set ℝ} (hI : volume I = 0) (X : Path) :
    pathProfile η d v l I X = 0 := by
  have hae : pathProfileFun η d v l I X =ᵐ[spaceTimeMeasure l] 0 := by
    have h0 : (volume : Measure (ℝ × Plane)) (I ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hI, zero_mul]
    have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × Plane)), p.1 ∉ I := by
      rw [ae_iff]
      exact measure_mono_null (fun p (hp : ¬¬p.1 ∈ I) => (⟨not_not.1 hp, trivial⟩ : p ∈ I ×ˢ Set.univ)) h0
    filter_upwards [ae_restrict_of_ae h1] with p hp
    simp [pathProfileFun, hp]
  unfold pathProfile
  split_ifs with h
  · rw [← MemLp.toLp_zero (p := 2) (μ := spaceTimeMeasure l)]
    exact (MemLp.toLp_eq_toLp_iff h MemLp.zero).2 hae
  · rfl

variable {Ω : Type*}

/-- The weight of a path over a null set of times does not depend on the path. -/
theorem weight_of_null (ξ : NoiseSpace l → Ω → ℝ) {I : Set ℝ} (hI : volume I = 0) (X : Path)
    (ω : Ω) : weight η d v ξ I X ω = Real.exp (ξ 0 ω) := by
  simp [weight, pathProfile_of_null hI, hI]

/-- Over a null active set the sampled law is the law of the bridges mixed over the end points. -/
theorem sampledLaw_of_null [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) {I : Set ℝ} {s t : ℝ}
    (hI : volume (I ∩ Set.Icc s t) = 0) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    sampledLaw η d v P ξ I s t ν = P ⊗ₘ (bridgeKernel s t ∘ₖ ν) := by
  have hm (ω : Ω) : mass η d v ξ I s t ν ω = ENNReal.ofReal (Real.exp (ξ 0 ω)) := by
    simp only [mass, weight_of_null ξ hI, lintegral_const, measure_univ, mul_one]
  have h1 : (fun p : Ω × Path => (mass η d v ξ I s t ν p.1)⁻¹ *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.2 p.1)) = 1 := by
    funext p
    rw [hm, weight_of_null ξ hI]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  rw [sampledLaw, h1, withDensity_one]

/-- A bridge from `x` is at `x` at its initial time. -/
theorem bridge_start (s t : ℝ) (x y : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    bridge s t x y {X | X s ∈ A} = A.indicator 1 x := by
  have hT : MeasurableSet {X : Path | X s ∈ A} := (ContinuousMap.measurable_eval s) hA
  have hb : Measurable (bridgePath s t x y) :=
    show Measurable ((fun p : (Plane × Plane) × C(unitInterval, Plane) =>
      bridgePath s t p.1.1 p.1.2 p.2) ∘ Prod.mk (x, y)) from
    (Foundations.Measurability.measurable_bridgePath s t).comp measurable_prodMk_left
  rw [bridge, Measure.map_apply hb hT]
  have he : (bridgePath s t x y ⁻¹' {X | X s ∈ A} : Set _) =ᵐ[stdBridge] {_b | x ∈ A} := by
    filter_upwards [Foundations.split_bridge_endpoints] with b hb
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      Foundations.FeynmanKac.bridgePath_start s t x y b hb.1]
  rw [measure_congr he]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The time-`s` marginal of the bridges mixed over `m_ω ⊗ δ_y` is the mean of `m_ω`. -/
theorem compProd_start [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (ν : Kernel Ω (Plane × Plane))
    [IsMarkovKernel ν] {m : Ω → Measure Plane} {y : Plane}
    (hν : ∀ᵐ ω ∂P, ν ω = (m ω).prod (Measure.dirac y)) (s t : ℝ) {A : Set Plane}
    (hA : MeasurableSet A) :
    (P ⊗ₘ (bridgeKernel s t ∘ₖ ν)) {q | q.2 s ∈ A} = ∫⁻ ω, m ω A ∂P := by
  have hT : MeasurableSet {X : Path | X s ∈ A} := (ContinuousMap.measurable_eval s) hA
  rw [show {q : Ω × Path | q.2 s ∈ A} = Prod.snd ⁻¹' {X | X s ∈ A} from rfl,
    Measure.compProd_apply (measurable_snd hT)]
  refine lintegral_congr_ae ?_
  filter_upwards [hν] with ω hω
  change (bridgeKernel s t ∘ₖ ν) ω {X | X s ∈ A} = _
  rw [Kernel.comp_apply' _ _ _ hT]
  simp_rw [Foundations.Measurability.bridgeKernel_apply, bridge_start s t _ _ hA]
  rw [hω]
  have hfst : (fun z : Plane × Plane => A.indicator (1 : Plane → ℝ≥0∞) z.1) =
      (A ×ˢ (Set.univ : Set Plane)).indicator 1 := by
    funext z
    by_cases hz : z.1 ∈ A <;> simp [hz, Set.indicator]
  rw [hfst, lintegral_indicator_one (hA.prod MeasurableSet.univ), Measure.prod_prod,
    measure_univ, mul_one]

/-- A probability space with a regular white noise and an independent initial height of law `μ`. -/
theorem exists_noise_and_start (l : ℝ≥0∞) (hl : 0 < l) (μ : Measure Height) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : NoiseSpace l → Ω → ℝ) (H₀ : Ω → Height), IsRegularWhiteNoise l ξ P ∧ Measurable H₀ ∧
      P.map H₀ = μ ∧
      Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P := by
  obtain ⟨Ω₁, m₁, P₁, ξ₀, hP₁, hξ₀⟩ := Foundations.whiteNoiseExists l hl
  obtain ⟨ξ₁, hξ₁, -⟩ := Foundations.regularVersion l Ω₁ P₁ ξ₀ hξ₀
  refine ⟨Ω₁ × Height, inferInstance, P₁.prod μ, inferInstance, fun h q => ξ₁ h q.1, Prod.snd,
    hξ₁.comp_measurePreserving measurePreserving_fst, measurable_snd, by simp, ?_⟩
  have h₀ : Indep (MeasurableSpace.comap Prod.fst inferInstance)
      (MeasurableSpace.comap Prod.snd inferInstance) (P₁.prod μ) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (μ := P₁) (ν := μ) measurable_id measurable_id)
  refine indep_of_indep_of_le_right h₀.symm (iSup₂_le fun f _ => ?_)
  exact ((hξ₁.measurable_uncurry.of_uncurry_left (x := f)).comp
    (comap_measurable Prod.fst)).comap_le

end KPZ.Weak.InputTailProof

namespace KPZ.Weak

open InputTailProof

/-- **Lemma A.7 of paper 1, second bound** (`l.input`): `E[∫_{|a|≥D} m_s] ≤ C D^{-p}` for
`1 ≤ s ≤ 2`, `D ≥ 1`, on every torus of side `1 ≤ l < ∞`. -/
public theorem inputTail : InputTail.Stmt := by
  intro η C₀ p hC₀ hp
  obtain ⟨C, -, hT⟩ := smoothedHeightGrowth η C₀ p hC₀ (by linarith)
  obtain ⟨D₁, hD₁, hall⟩ := hT 2 (by norm_num)
  refine ⟨2 ^ p * (D₁ + 1), by positivity, ?_⟩
  intro l hl hlt d v hw hdl μ hμ s hs1 hs2 D hD
  have := hμ.1
  obtain ⟨Ω, _, P, _, ξ, H₀, hξ, hH₀, hmap, hind⟩ :=
    exists_noise_and_start l (zero_lt_one.trans_le hl) μ
  obtain ⟨-, htail⟩ := hall l hl hlt Ω P ξ hξ d v hw hdl μ hμ H₀ hH₀ hmap hind
  obtain ⟨-, -, ν, hνM, hν, hPstar⟩ := htail 0 s ⟨le_rfl, by norm_num⟩ ⟨hs1, by linarith⟩ 0
  simp only [zero_add] at hν hPstar
  obtain ⟨hprob, hbound⟩ := hPstar
  have hnull : volume (Set.Icc (0 : ℝ) 0 ∩ Set.Icc 0 s) = 0 :=
    measure_mono_null Set.inter_subset_left (by simp)
  rw [sampledLaw_of_null P ξ hnull ν] at hprob hbound
  set Pstar := P ⊗ₘ (bridgeKernel 0 s ∘ₖ ν)
  have hA : MeasurableSet {a : Plane | D ≤ ‖a‖} := measurableSet_le measurable_const measurable_norm
  have hstart := compProd_start P ν hν 0 s hA
  have h1 : ∫⁻ h, maximiser s h 0 {a | D ≤ ‖a‖} ∂μ ≤ Pstar {q | q.2 0 ∈ {a : Plane | D ≤ ‖a‖}} := by
    rw [hstart, ← hmap]
    exact lintegral_map_le _ hH₀.aemeasurable
  refine h1.trans ?_
  have hDp : 0 < D ^ (-p) := Real.rpow_pos_of_pos (by linarith) _
  rcases lt_or_ge D 2 with hD2 | hD2
  · refine (prob_le_one).trans ?_
    rw [ENNReal.one_le_ofReal]
    have h2 : 1 ≤ 2 ^ p * D ^ (-p) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by linarith) hD2.le (by linarith)
    nlinarith
  · have hsub : {q : Ω × Path | q.2 0 ∈ {a : Plane | D ≤ ‖a‖}} ⊆
        {q | ∃ r ∈ Set.Icc 0 s, D / 2 < ‖q.2 r - 0‖} := fun q hq =>
      ⟨0, ⟨le_rfl, by linarith⟩, by
        simp only [Set.mem_ofPred_eq, sub_zero] at hq ⊢
        linarith⟩
    refine (measure_mono hsub).trans ((hbound (D / 2) (by linarith)).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (D / 2) ^ (-p) = 2 ^ p * D ^ (-p) := by
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    rw [h2]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) p]

end KPZ.Weak
