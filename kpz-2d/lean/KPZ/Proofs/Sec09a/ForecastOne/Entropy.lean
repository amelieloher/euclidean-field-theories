module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Entropy.Variational
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Entropy relative to the annealed weight

The reference law in Step 1 of the proof of Lemma 9.11 has the free bridge as
its path marginal. The sampled law has likelihood ratio `exp(-𝔉_N)` against
this reference. Both facts hold for the same deterministic endpoint law.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ.ForecastOne

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v N : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

public theorem height_mass_eq_exp (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    (hN : 2 ≤ N) :
    ∀ᵐ ω ∂P, twoEndedMass η d v ξ 0 N 0 0 ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 N 0 0 ω)) := by
  have hc := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 N
    (by simpa only [zero_add] using hN)).1
  exact hc.mono fun _ h => h _ _

public theorem heightSampled_fst (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    (hN : 2 ≤ N) : MeasurePreserving Prod.fst (heightSampledLaw η d v P ξ N) P := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hmass : ∀ᵐ ω ∂P, pathMass η d v ξ (Set.Icc 1 (N - 1)) 0 N ν 1 ω ≠ 0 ∧
      pathMass η d v ξ (Set.Icc 1 (N - 1)) 0 N ν 1 ω ≠ ⊤ := by
    rw [← mass_eq_pathMass]
    filter_upwards [height_mass_eq_exp (η := η) hd hv hξ hN] with ω hω
    rw [show mass η d v ξ (Set.Icc 1 (N - 1)) 0 N ν ω = twoEndedMass η d v ξ 0 N 0 0 ω
      by simp only [twoEndedMass, zero_add, ν], hω]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  obtain ⟨κ, hκ, _, hlaw⟩ := Foundations.Measurability.exists_fiberKernel η hd hv
    (by simp : (0 : ℝ≥0∞) < ⊤) hξ.measurable_uncurry measurableSet_Icc 0 N P ν
      (G := 1) measurable_const hmass
  refine ⟨measurable_fst, ?_⟩
  unfold heightSampledLaw
  rw [sampledLaw_eq_pathSampledLaw]
  change Measure.fst (pathSampledLaw η d v P ξ _ 0 N ν 1) = P
  rw [hlaw, Measure.fst_compProd]

public theorem heightSampled_entropy (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    (hN : 2 ≤ N) {g : Path → ℝ} (hgm : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {A : ℝ} (hA : 0 < A)
    (hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂bridge 0 N 0 0) ≤ ENNReal.ofReal A) :
    Integrable (fun p : Ω × Path => g p.2) (heightSampledLaw η d v P ξ N) ∧
    (∫ p : Ω × Path, g p.2 ∂heightSampledLaw η d v P ξ N) ≤
      -(∫ ω, twoEndedHeight η d v ξ 0 N 0 0 ω ∂P) + Real.log A := by
  let I := Set.Icc (1 : ℝ) (N - 1)
  let J := I ∩ Set.Icc 0 N
  let F := twoEndedHeight η d v ξ 0 N 0 0
  let M := twoEndedMass η d v ξ 0 N 0 0
  let B := bridge 0 N 0 0
  have hB : IsProbabilityMeasure B := by dsimp only [B]; infer_instance
  let S := heightSampledLaw η d v P ξ N
  let W : Ω × Path → ℝ≥0∞ := fun p => ENNReal.ofReal (weight η d v ξ J p.2 p.1)
  let R := (P.prod B).withDensity W
  let ρ : Ω × Path → ℝ≥0∞ := fun p => (M p.1)⁻¹
  have h0N : 0 < N := by linarith
  have hmeas := Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ 0 N h0N
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have hJb : Bornology.IsBounded J := (Metric.isBounded_Icc 0 N).subset Set.inter_subset_right
  have hweight : Measurable (fun p : Path × Ω => weight η d v ξ J p.1 p.2) :=
    (hmeas.2 J hJ).1 hJb
  have hW : Measurable W := by
    change Measurable (ENNReal.ofReal ∘ ((fun p : Path × Ω => weight η d v ξ J p.1 p.2) ∘ Prod.swap))
    exact ENNReal.measurable_ofReal.comp (hweight.comp measurable_swap)
  have hc := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 N
    (by simpa only [zero_add] using hN)
  have hM : Measurable M := by
    unfold M
    have hm : twoEndedMass η d v ξ 0 N 0 0 =
        mass η d v ξ I 0 N (Kernel.const Ω (Measure.dirac (0, 0))) := by
      funext ω
      rw [twoEndedMass, zero_add]
    rw [hm]
    exact ((hmeas.2 I measurableSet_Icc).2.2 (Measure.dirac (0, 0)) inferInstance).1
  have hMi : Measurable (fun ω => (M ω)⁻¹) := hM.inv
  have hρ : Measurable ρ := hMi.comp measurable_fst
  have hsnd (u : Path → ℝ≥0∞) (hu : Measurable u) :
      (∫⁻ p, u p.2 ∂R) = ∫⁻ x, u x ∂B := by
    change (∫⁻ p, (u ∘ Prod.snd) p ∂(P.prod B).withDensity W) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hW (hu.comp measurable_snd),
      lintegral_prod_symm' _ (hW.mul (hu.comp measurable_snd))]
    refine lintegral_congr fun x => ?_
    have hW' : Measurable fun ω => W (ω, x) := hW.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ ω, W (ω, x) * u x ∂P) = u x
    rw [lintegral_mul_const _ hW']
    have hvJ : volume J < ⊤ := (measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top
    rw [Foundations.Measurability.lintegral_weight η hd hv le_top hξ
      (measurableSet_Icc.inter measurableSet_Icc) hvJ x, one_mul]
  have hR : IsProbabilityMeasure R := ⟨by
    calc
      R Set.univ = ∫⁻ p, (fun _ : Path => 1) p.2 ∂R := by simp
      _ = ∫⁻ x, 1 ∂B := hsnd (fun _ => 1) measurable_const
      _ = 1 := by simp⟩
  have hfst : MeasurePreserving Prod.fst S P := heightSampled_fst hd hv hξ hN
  have hS : IsProbabilityMeasure S := ⟨by
    calc
      S Set.univ = (S.map Prod.fst) Set.univ := by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
      _ = 1 := by rw [hfst.map_eq, measure_univ]⟩
  have hSR : S = R.withDensity ρ := by
    have hK : bridgeKernel 0 N ∘ₖ (Kernel.const Ω (Measure.dirac ((0, 0) : Plane × Plane))) =
        Kernel.const Ω B := by
      rw [Kernel.comp_const, Measure.dirac_bind (bridgeKernel 0 N).measurable, hmeas.1 0 0]
    unfold S heightSampledLaw sampledLaw
    dsimp only [R]
    rw [hK, Measure.compProd_const, ← withDensity_mul _ hW hρ]
    congr 1
    funext p
    have hm : mass η d v ξ (Set.Icc 1 (N - 1)) 0 N
        (Kernel.const Ω (Measure.dirac (0, 0))) p.1 = M p.1 := by
      unfold M
      rw [twoEndedMass, zero_add]
    rw [hm]
    exact mul_comm (ρ p) (W p)
  have hac : S ≪ R := by rw [hSR]; exact withDensity_absolutelyContinuous R ρ
  have hRN : S.rnDeriv R =ᵐ[R] ρ := by rw [hSR]; exact Measure.rnDeriv_withDensity R hρ
  have hMassS : ∀ᵐ p ∂S, M p.1 = ENNReal.ofReal (Real.exp (F p.1)) := by
    have h : ∀ᵐ ω ∂S.map Prod.fst, M ω = ENNReal.ofReal (Real.exp (F ω)) := by
      rw [hfst.map_eq]
      exact hc.1.mono fun ω hω => hω 0 0
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hllr : llr S R =ᵐ[S] (fun p => -F p.1) := by
    filter_upwards [hac.ae_le hRN, hMassS] with p hp hm
    rw [llr, hp]
    change Real.log ((M p.1)⁻¹).toReal = _
    rw [hm, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_inv, Real.log_exp]
  have hF : Integrable F P :=
    (Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ 0 N
      (by simpa only [zero_add] using hN) 0 0 1 (by simp)).integrable le_rfl
  have hFn : Integrable (fun ω => -F ω) (S.map Prod.fst) := by
    rw [hfst.map_eq]
    exact hF.neg
  have hFS : Integrable (fun p => -F p.1) S := hFn.comp_aemeasurable hfst.aemeasurable
  have hllri := hFS.congr hllr.symm
  have hkl := klDiv_ne_top hac hllri
  have hkl' : (klDiv S R).toReal = -(∫ ω, F ω ∂P) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr]
    have he := integral_map hfst.aemeasurable hFn.aestronglyMeasurable
    rw [hfst.map_eq, integral_neg] at he
    exact he.symm
  have hG : Measurable (fun p : Ω × Path => g p.2) := hgm.comp measurable_snd
  have hEm := Real.measurable_exp.comp hG
  have hEE := hsnd (fun x => ENNReal.ofReal (Real.exp (g x)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hgm))
  have hEi : Integrable (fun p => Real.exp (g p.2)) R := ⟨hEm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
      ((hEE.trans_le hbound).trans_lt ENNReal.ofReal_lt_top)⟩
  obtain ⟨hmax, _, hDV⟩ := (entropyInequality (Ω × Path) R S hkl).1 _ hG hEi
  have hgi : Integrable (fun p => g p.2) S := by
    simpa only [max_eq_left (hg₀ _)] using hmax
  have hE_le : (∫ p, Real.exp (g p.2) ∂R) ≤ A := by
    apply (ENNReal.ofReal_le_ofReal_iff hA.le).1
    rw [ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ fun _ => (Real.exp_pos _).le), hEE]
    exact hbound
  have hlog := Real.log_le_log (integral_exp_pos hEi) hE_le
  exact ⟨hgi, (hDV hgi).trans (by rw [hkl']; exact add_le_add_right hlog _)⟩

end KPZ.ForecastOne
