module

public import SigmaModel.Proofs.Cal.ReverseMGF.Variation
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# General comparison lemmas for `CalPosteriorStep` (P2:L4672–4700)

Lemmas on probability measures, without the hypotheses of `CalPosteriorStep`.
`abs_integral_sub_le_of_fibres` compares the means of two bounded functions under two laws when the
functions are close on the pairs of points with the same image under `π`, and the laws of `π` are
close in total variation. It replaces a coupling of the two laws. The other two lemmas treat the
covariance: its stability under a uniform change of both functions, and its bound from a
disintegration in which one function is measurable.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPosteriorStep

/-- A function bounded by one is integrable for a finite measure. -/
theorem integrable_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (h1 : ∀ ω, |f ω| ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h1 ω)

/-- A product of two numbers bounded by one is bounded by one. -/
theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The mean of a function bounded by one is bounded by one. -/
theorem abs_integral_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (h1 : ∀ ω, |f ω| ≤ 1) : |∫ ω, f ω ∂μ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h1 ω)
  simpa using h

/-- Means of two functions under two laws, when the functions are close wherever both densities
with respect to the sum of the laws are positive. -/
theorem abs_integral_sub_le_overlap {U : Type*} [MeasurableSpace U] (μ ν : Measure U)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G : U → ℝ) (hF : Measurable F)
    (hG : Measurable G) (hF1 : ∀ u, |F u| ≤ 1) (hG1 : ∀ u, |G u| ≤ 1) {P Q : U → Prop}
    (hP : ∀ᵐ u ∂μ, P u) (hQ : ∀ᵐ u ∂ν, Q u) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u, P u → Q u → |F u - G u| ≤ ε) :
    |(∫ u, F u ∂μ) - ∫ u, G u ∂ν| ≤ ε + 2 * (Bg.tv μ ν).toReal := by
  set ρ := μ + ν with hρ
  have hμ : μ ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set f : U → ℝ := fun u => (μ.rnDeriv ρ u).toReal with hf
  set g : U → ℝ := fun u => (ν.rnDeriv ρ u).toReal with hg
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hgm : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfi : Integrable f ρ := Measure.integrable_toReal_rnDeriv
  have hgi : Integrable g ρ := Measure.integrable_toReal_rnDeriv
  set m : U → ℝ := fun u => min (f u) (g u) with hm
  have hmm : Measurable m := hfm.min hgm
  have hm0 : ∀ u, 0 ≤ m u := fun u => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hmi : Integrable m ρ := hfi.inf hgi
  have hmul : ∀ (w H : U → ℝ), Integrable w ρ → Measurable H → (∀ u, |H u| ≤ 1) →
      Integrable (fun u => w u * H u) ρ := fun w H hw hH hH1 =>
    hw.mul_bdd (c := 1) hH.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hH1 u)
  -- the two densities exceed their minimum only on a mass at most the total variation
  have hexc : ∀ (a b : Measure U) [IsProbabilityMeasure a] [IsProbabilityMeasure b],
      a ≪ ρ → b ≪ ρ → ∫ u, ((a.rnDeriv ρ u).toReal -
        min (a.rnDeriv ρ u).toReal (b.rnDeriv ρ u).toReal) ∂ρ ≤ (Bg.tv a b).toReal := by
    intro a b _ _ ha hb
    set x : U → ℝ := fun u => (a.rnDeriv ρ u).toReal
    set y : U → ℝ := fun u => (b.rnDeriv ρ u).toReal
    have hx : Measurable x := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hy : Measurable y := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hxi : Integrable x ρ := Measure.integrable_toReal_rnDeriv
    have hyi : Integrable y ρ := Measure.integrable_toReal_rnDeriv
    set S := {u | y u < x u}
    have hS : MeasurableSet S := measurableSet_lt hy hx
    have heq : ∀ u, x u - min (x u) (y u) = S.indicator (fun u => x u - y u) u := by
      intro u
      by_cases hu : y u < x u
      · rw [Set.indicator_of_mem (show u ∈ S from hu), min_eq_right hu.le]
      · rw [Set.indicator_of_notMem (show u ∉ S from hu), min_eq_left (not_lt.mp hu), sub_self]
    change ∫ u, (x u - min (x u) (y u)) ∂ρ ≤ (Bg.tv a b).toReal
    rw [integral_congr_ae (ae_of_all _ heq), integral_indicator hS,
      integral_sub hxi.integrableOn hyi.integrableOn, Measure.setIntegral_toReal_rnDeriv ha,
      Measure.setIntegral_toReal_rnDeriv hb]
    exact (le_abs_self _).trans (CalReverseMGF.abs_real_sub_le_tv a b hS)
  have htv : Bg.tv ν μ = Bg.tv μ ν := by
    unfold Bg.tv
    exact iSup_congr fun A => iSup_congr fun _ => add_comm _ _
  have h1 : ∫ u, (f u - m u) ∂ρ ≤ (Bg.tv μ ν).toReal := hexc μ ν hμ hν
  have h2 : ∫ u, (g u - m u) ∂ρ ≤ (Bg.tv μ ν).toReal := by
    have h := hexc ν μ hν hμ
    rw [htv] at h
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun u => ?_)) h
    simp only [hm, hf, hg, min_comm]
  have hPae : ∀ᵐ u ∂ρ, μ.rnDeriv ρ u ≠ 0 → P u := by
    rw [← Measure.withDensity_rnDeriv_eq μ ρ hμ] at hP
    exact (ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).mp hP
  have hQae : ∀ᵐ u ∂ρ, ν.rnDeriv ρ u ≠ 0 → Q u := by
    rw [← Measure.withDensity_rnDeriv_eq ν ρ hν] at hQ
    exact (ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).mp hQ
  have hmid : ∀ᵐ u ∂ρ, ‖m u * (F u - G u)‖ ≤ ε * f u := by
    filter_upwards [hPae, hQae] with u hPu hQu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm0 u), mul_comm ε]
    rcases (hm0 u).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg hε
    · have hfu : 0 < f u := h0.trans_le (min_le_left _ _)
      have hgu : 0 < g u := h0.trans_le (min_le_right _ _)
      refine mul_le_mul (min_le_left _ _) (h u (hPu fun h => ?_) (hQu fun h => ?_))
        (abs_nonneg _) ENNReal.toReal_nonneg
      · simp [hf, h] at hfu
      · simp [hg, h] at hgu
  have h3 : |∫ u, m u * (F u - G u) ∂ρ| ≤ ε := by
    have h := norm_integral_le_of_norm_le (hfi.const_mul ε) hmid
    rw [Real.norm_eq_abs, integral_const_mul, Measure.integral_toReal_rnDeriv hμ,
      probReal_univ, mul_one] at h
    exact h
  have hrest : ∀ (w H : U → ℝ), Integrable w ρ → (∀ u, m u ≤ w u) → Measurable H →
      (∀ u, |H u| ≤ 1) → |∫ u, (w u - m u) * H u ∂ρ| ≤ ∫ u, (w u - m u) ∂ρ := by
    intro w H hw hle hH hH1
    have hd : Integrable (fun u => w u - m u) ρ := hw.sub hmi
    have hb : ∀ᵐ u ∂ρ, ‖(w u - m u) * H u‖ ≤ w u - m u := ae_of_all _ fun u => by
      have h0 : 0 ≤ w u - m u := sub_nonneg.mpr (hle u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (hH1 u)
    exact norm_integral_le_of_norm_le hd hb
  have hFμ : ∫ u, F u ∂μ = ∫ u, f u * F u ∂ρ := by
    simpa only [hf, smul_eq_mul] using (integral_rnDeriv_smul hμ (f := F)).symm
  have hGν : ∫ u, G u ∂ν = ∫ u, g u * G u ∂ρ := by
    simpa only [hg, smul_eq_mul] using (integral_rnDeriv_smul hν (f := G)).symm
  have hdec : (∫ u, F u ∂μ) - ∫ u, G u ∂ν =
      (∫ u, m u * (F u - G u) ∂ρ) + (∫ u, (f u - m u) * F u ∂ρ) -
        ∫ u, (g u - m u) * G u ∂ρ := by
    have a1 : Integrable (fun u => m u * (F u - G u)) ρ := by
      simp only [mul_sub]
      exact (hmul m F hmi hF hF1).sub (hmul m G hmi hG hG1)
    have a2 : Integrable (fun u => (f u - m u) * F u) ρ := hmul _ F (hfi.sub hmi) hF hF1
    have a3 : Integrable (fun u => (g u - m u) * G u) ρ := hmul _ G (hgi.sub hmi) hG hG1
    rw [hFμ, hGν, ← integral_add a1 a2, ← integral_sub (by exact a1.add a2) a3,
      ← integral_sub (hmul f F hfi hF hF1) (hmul g G hgi hG hG1)]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have h4 := (hrest f F hfi (fun u => min_le_left _ _) hF hF1).trans h1
  have h5 := (hrest g G hgi (fun u => min_le_right _ _) hG hG1).trans h2
  rw [hdec, abs_le]
  have e3 := abs_le.mp h3
  have e4 := abs_le.mp h4
  have e5 := abs_le.mp h5
  constructor
  · linarith [e3.1, e4.1, e5.2]
  · linarith [e3.2, e4.2, e5.1]

/-- Means of `F` under `μ` and of `G` under `ν`, when `F` and `G` are close on the pairs of points
with the same image under `π`, and the two laws of `π` are close. -/
theorem abs_integral_sub_le_of_fibres {Q U : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    [Nonempty Q] [MeasurableSpace U] [MeasurableEq U] (μ ν : Measure Q) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : Q → U) (hπ : Measurable π) (F G : Q → ℝ) (hF : Measurable F)
    (hG : Measurable G) (hF1 : ∀ q, |F q| ≤ 1) (hG1 : ∀ q, |G q| ≤ 1) {S T : Set Q}
    (hSm : MeasurableSet S) (hTm : MeasurableSet T) (hS : ∀ᵐ q ∂μ, q ∈ S) (hT : ∀ᵐ q ∂ν, q ∈ T)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ q ∈ S, ∀ q' ∈ T, π q = π q' → |F q - G q'| ≤ ε) :
    |(∫ q, F q ∂μ) - ∫ q, G q ∂ν| ≤ ε + 2 * (Bg.tv (μ.map π) (ν.map π)).toReal := by
  -- disintegration of a law along `π`
  have dis : ∀ (ρ : Measure Q) [IsProbabilityMeasure ρ] (H : Q → ℝ), Measurable H →
      (∀ q, |H q| ≤ 1) → ∀ R : Set Q, MeasurableSet R → (∀ᵐ q ∂ρ, q ∈ R) →
      ∃ (κ : Kernel U Q) (_ : IsMarkovKernel κ),
        (∫ u, ∫ q, H q ∂κ u ∂ρ.map π) = (∫ q, H q ∂ρ) ∧
        ∀ᵐ u ∂ρ.map π, ∀ᵐ q ∂κ u, π q = u ∧ q ∈ R := by
    intro ρ _ H hH hH1 R hRm hR
    have hpair : Measurable fun q => (π q, q) := hπ.prodMk measurable_id
    set J := ρ.map (fun q => (π q, q)) with hJ
    have : IsProbabilityMeasure J :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
    have hfst : J.fst = ρ.map π := Measure.fst_map_prodMk hπ measurable_id
    have hdis : (ρ.map π) ⊗ₘ J.condKernel = J := by
      rw [← hfst]
      exact J.disintegrate J.condKernel
    refine ⟨J.condKernel, inferInstance, ?_, ?_⟩
    · have : IsProbabilityMeasure (ρ.map π) :=
        (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
      have hHi : Integrable (fun p : U × Q => H p.2) ((ρ.map π) ⊗ₘ J.condKernel) :=
        integrable_of_abs_le_one (hH.comp measurable_snd) fun p => hH1 _
      rw [← Measure.integral_compProd hHi, hdis, hJ]
      exact integral_map hpair.aemeasurable (hH.comp measurable_snd).aestronglyMeasurable
    · have hm : MeasurableSet {p : U × Q | π p.2 = p.1 ∧ p.2 ∈ R} :=
        (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).inter
          (measurable_snd hRm)
      have hae : ∀ᵐ p ∂J, π p.2 = p.1 ∧ p.2 ∈ R := by
        rw [hJ, ae_map_iff hpair.aemeasurable hm]
        exact hR.mono fun q hq => ⟨rfl, hq⟩
      rw [← hdis] at hae
      exact Measure.ae_ae_of_ae_compProd hae
  obtain ⟨κ, _, hκi, hκa⟩ := dis μ F hF hF1 S hSm hS
  obtain ⟨η, _, hηi, hηa⟩ := dis ν G hG hG1 T hTm hT
  have : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  rw [← hκi, ← hηi]
  refine abs_integral_sub_le_overlap (μ.map π) (ν.map π) (fun u => ∫ q, F q ∂κ u)
    (fun u => ∫ q, G q ∂η u) ?_ ?_ (fun u => abs_integral_le_one hF1)
    (fun u => abs_integral_le_one hG1) hκa hηa hε fun u hu hu' => ?_
  · exact (hF.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  · exact (hG.stronglyMeasurable.integral_kernel (κ := η)).measurable
  have hFi : Integrable F (κ u) := integrable_of_abs_le_one hF hF1
  have hGi : Integrable G (η u) := integrable_of_abs_le_one hG hG1
  have hfix : ∀ q' ∈ T, π q' = u → |(∫ q, F q ∂κ u) - G q'| ≤ ε := by
    intro q' hq' he
    have h1 : (∫ q, F q ∂κ u) - G q' = ∫ q, (F q - G q') ∂κ u := by
      rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h1, ← Real.norm_eq_abs]
    have h2 := norm_integral_le_of_norm_le_const (μ := κ u) (f := fun q => F q - G q') (C := ε)
      (hu.mono fun q hq => by
        rw [Real.norm_eq_abs]; exact h q hq.2 q' hq' (hq.1.trans he.symm))
    simpa using h2
  have h1 : (∫ q, F q ∂κ u) - ∫ q, G q ∂η u = ∫ q', ((∫ q, F q ∂κ u) - G q') ∂η u := by
    rw [integral_sub (integrable_const _) hGi, integral_const, probReal_univ, one_smul]
  rw [h1, ← Real.norm_eq_abs]
  have h2 := norm_integral_le_of_norm_le_const (μ := η u)
    (f := fun q' => (∫ q, F q ∂κ u) - G q') (C := ε)
    (hu'.mono fun q hq => by rw [Real.norm_eq_abs]; exact hfix q hq.2 hq.1)
  simpa using h2

/-- The covariance changes by at most twice the sum of the uniform changes of two functions
bounded by one. -/
theorem abs_cov_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G F' G' : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) (hF' : Measurable F')
    (hG' : Measurable G') (hF1 : ∀ ω, |F ω| ≤ 1) (hG1 : ∀ ω, |G ω| ≤ 1) (hF'1 : ∀ ω, |F' ω| ≤ 1)
    (hG'1 : ∀ ω, |G' ω| ≤ 1) {a b : ℝ} (ha : ∀ᵐ ω ∂μ, |F ω - F' ω| ≤ a)
    (hb : ∀ᵐ ω ∂μ, |G ω - G' ω| ≤ b) :
    |((∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * ∫ ω, G ω ∂μ) -
      ((∫ ω, F' ω * G' ω ∂μ) - (∫ ω, F' ω ∂μ) * ∫ ω, G' ω ∂μ)| ≤ 2*a + 2*b := by
  have hprod : ∀ x y x' y' : ℝ, |x| ≤ 1 → |y'| ≤ 1 → |x*y - x'*y'| ≤ |y - y'| + |x - x'| := by
    intro x y x' y' hx hy'
    have h : x*y - x'*y' = x*(y - y') + (x - x')*y' := by ring
    rw [h]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy'
  have hint : ∀ H : Ω → ℝ, Measurable H → (∀ ω, |H ω| ≤ 1) → Integrable H μ :=
    fun H hH h1 => integrable_of_abs_le_one hH h1
  have hmean : ∀ (H H' : Ω → ℝ) (c : ℝ), Measurable H → Measurable H' → (∀ ω, |H ω| ≤ 1) →
      (∀ ω, |H' ω| ≤ 1) → (∀ᵐ ω ∂μ, |H ω - H' ω| ≤ c) →
      |(∫ ω, H ω ∂μ) - ∫ ω, H' ω ∂μ| ≤ c := by
    intro H H' c hH hH' h1 h1' hc
    rw [← integral_sub (hint H hH h1) (hint H' hH' h1'), ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => H ω - H' ω) (C := c)
      (hc.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω)
    simpa using h
  have h1 : |(∫ ω, F ω * G ω ∂μ) - ∫ ω, F' ω * G' ω ∂μ| ≤ a + b := by
    refine hmean (fun ω => F ω * G ω) (fun ω => F' ω * G' ω) (a+b) (hF.mul hG) (hF'.mul hG')
      (fun ω => abs_mul_le_one (hF1 ω) (hG1 ω)) (fun ω => abs_mul_le_one (hF'1 ω) (hG'1 ω)) ?_
    filter_upwards [ha, hb] with ω h1 h2
    exact (hprod _ _ _ _ (hF1 ω) (hG'1 ω)).trans (by linarith)
  have h2 := hmean F F' a hF hF' hF1 hF'1 ha
  have h3 := hmean G G' b hG hG' hG1 hG'1 hb
  have h4 : |(∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ) - (∫ ω, F' ω ∂μ) * ∫ ω, G' ω ∂μ| ≤ b + a :=
    (hprod _ _ _ _ (abs_integral_le_one hF1) (abs_integral_le_one hG'1)).trans
      (add_le_add h3 h2)
  have e1 := abs_le.mp h1
  have e4 := abs_le.mp h4
  rw [abs_le]
  constructor
  · linarith [e1.1, e4.2]
  · linarith [e1.2, e4.1]

/-- A disintegration along `r`: if `G` is a function of `r` and the conditional means of `F` vary
by at most `η`, then the covariance of `F` and `G` is at most `η`. -/
theorem abs_cov_le_of_disintegration {Q A : Type*} [MeasurableSpace Q] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableEq A] (ν : Measure Q) [IsProbabilityMeasure ν]
    (r : Q → A) (hr : Measurable r) (K : Kernel A Q) [IsMarkovKernel K]
    (hdis : ν.map (fun q => (r q, q)) = (ν.map r) ⊗ₘ K) (F : Q → ℝ) (hF : Measurable F)
    (hF1 : ∀ q, |F q| ≤ 1) (G : A → ℝ) (hG : Measurable G) (hG1 : ∀ a, |G a| ≤ 1) {P : A → Prop}
    (hP : ∀ᵐ a ∂ν.map r, P a) (hfix : ∀ a, P a → ∀ᵐ q ∂K a, r q = a) {η : ℝ}
    (hvar : ∀ a a', P a → P a' → |(∫ q, F q ∂K a) - ∫ q, F q ∂K a'| ≤ η) :
    |(∫ q, F q * G (r q) ∂ν) - (∫ q, F q ∂ν) * ∫ q, G (r q) ∂ν| ≤ η := by
  set ρ := ν.map r with hρ
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hpair : Measurable fun q => (r q, q) := hr.prodMk measurable_id
  set φ : A → ℝ := fun a => ∫ q, F q ∂K a with hφ
  have hφm : Measurable φ := (hF.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hφ1 : ∀ a, |φ a| ≤ 1 := fun a => abs_integral_le_one hF1
  have split : ∀ H : A × Q → ℝ, Measurable H → (∀ p, |H p| ≤ 1) →
      ∫ q, H (r q, q) ∂ν = ∫ a, ∫ q, H (a, q) ∂K a ∂ρ := by
    intro H hH hH1
    rw [← Measure.integral_compProd (integrable_of_abs_le_one hH hH1), ← hdis]
    exact (integral_map hpair.aemeasurable hH.aestronglyMeasurable).symm
  have hFG : ∫ q, F q * G (r q) ∂ν = ∫ a, φ a * G a ∂ρ := by
    rw [split (fun p => F p.2 * G p.1) ((hF.comp measurable_snd).mul (hG.comp measurable_fst))
      (fun p => abs_mul_le_one (hF1 _) (hG1 _))]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change ∫ q, F q * G a ∂K a = φ a * G a
    exact integral_mul_const _ _
  have hFm : ∫ q, F q ∂ν = ∫ a, φ a ∂ρ :=
    split (fun p => F p.2) (hF.comp measurable_snd) fun p => hF1 _
  have hGm : ∫ q, G (r q) ∂ν = ∫ a, G a ∂ρ :=
    (integral_map hr.aemeasurable hG.aestronglyMeasurable).symm
  have _ := hfix
  have hdev : ∀ᵐ a ∂ρ, |φ a - ∫ a', φ a' ∂ρ| ≤ η := by
    filter_upwards [hP] with a ha
    have h1 : φ a - ∫ a', φ a' ∂ρ = ∫ a', (φ a - φ a') ∂ρ := by
      rw [integral_sub (integrable_const _) (integrable_of_abs_le_one hφm hφ1), integral_const,
        probReal_univ, one_smul]
    rw [h1, ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun a' => φ a - φ a') (C := η)
      (hP.mono fun a' ha' => by rw [Real.norm_eq_abs]; exact hvar a a' ha ha')
    simpa using h
  have hGi : Integrable G ρ := integrable_of_abs_le_one hG hG1
  have hφG : Integrable (fun a => φ a * G a) ρ :=
    integrable_of_abs_le_one (hφm.mul hG) fun a => abs_mul_le_one (hφ1 _) (hG1 _)
  have hcov : (∫ a, φ a * G a ∂ρ) - (∫ a, φ a ∂ρ) * ∫ a, G a ∂ρ =
      ∫ a, (φ a - ∫ a', φ a' ∂ρ) * G a ∂ρ := by
    rw [← integral_const_mul, ← integral_sub hφG (hGi.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  rw [hFG, hFm, hGm, hcov, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := ρ)
    (f := fun a => (φ a - ∫ a', φ a' ∂ρ) * G a) (C := η) (hdev.mono fun a ha => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hG1 a)).trans ha)
  simpa using h

end SigmaModel.CalPosteriorStep
