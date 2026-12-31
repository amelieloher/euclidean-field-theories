module

public import KPZ.Proofs.Sec09a.LocalTest.TubeGeometry
public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Locality.Bridge
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Sec09a.LocalTest.MixedMoments

/-!
# Noise locality and the mean of a confined path mass

Step 4 of the proof of Lemma 9.10: restricting paths to a tube before truncation
uses only the noise in its enlarged region. The mean of the discarded mass is the free
measure of the paths that leave the tube.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

open Foundations.Measurability Foundations.Regional

private theorem indicator_prod_univ_apply {Ω E : Type*} (T : Set E) (W : E × Ω → ℝ≥0∞)
    (X : E) (ω : Ω) :
    (T ×ˢ (univ : Set Ω)).indicator W (X, ω) = T.indicator (fun Y => W (Y, ω)) X := by
  by_cases h : X ∈ T
  · rw [indicator_of_mem (show (X, ω) ∈ T ×ˢ univ from ⟨h, mem_univ _⟩),
      indicator_of_mem h]
  · rw [indicator_of_notMem (show (X, ω) ∉ T ×ˢ univ from fun hp => h hp.1),
      indicator_of_notMem h]

/-- A deterministic finite law on paths has mean mass equal to its free mass. -/
public theorem lintegral_lawMass_finite {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I)
    (a b : ℝ) (μ : Measure Path) [IsFiniteMeasure μ] :
    (∫⁻ ω, lawMass η d v ξ I a b μ ω ∂P) = μ univ := by
  let J := I ∩ Icc a b
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hb : Bornology.IsBounded J := (Metric.isBounded_Icc a b).subset inter_subset_right
  have h := mixed_mass_lintegral hξ η hd hv hdl (n := 1) (fun _ => J) (fun _ => hJ)
    (fun _ => hb) (fun _ => μ)
  have he : Finset.Ioi (0 : Fin 1) = ∅ := by decide
  simpa only [Fin.prod_univ_one, Fin.sum_univ_one, he, Finset.sum_empty, Real.exp_zero,
    ENNReal.ofReal_one, lintegral_one, Measure.pi_univ, lawMass, J] using h

/-- Confined masses integrated against a deterministic finite law have a version measurable
in any noise region containing the supports of the profiles used by the confinement. -/
public theorem confinedLawMass_version {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {a b : ℝ} (hab : a < b)
    (B : ℝ → Set Plane) (hB : ∀ q, IsClosed (B q))
    (μ : Measure Path) [IsFiniteMeasure μ] {S : Set (ℝ × Plane)}
    (hS : {p : ℝ × Plane | p.1 ∈ Icc a b ∧
        ∃ z ∈ B p.1, torusNorm l (p.2 - z) ≤ d / 8} ⊆ S) :
    let T := {X : Path | ∀ q ∈ Icc a b, X q ∈ B q}
    ∃ M : Ω → ℝ≥0∞, Measurable[noiseSigma ξ S] M ∧
      M =ᵐ[P] lawMass η d v ξ (Icc a b) a b (μ.restrict T) := by
  let T := {X : Path | ∀ q ∈ Icc a b, X q ∈ B q}
  let R := {p : ℝ × Plane | p.1 ∈ Icc a b ∧ ∃ z ∈ B p.1, torusNorm l (p.2 - z) ≤ d / 8}
  let W := fun (q : Path × Ω) => ENNReal.ofReal (weight η d v ξ (Icc a b) q.1 q.2)
  obtain ⟨G, hG, hGae, -⟩ :=
    Foundations.bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ (Icc a b) measurableSet_Icc
      a b hab B hB
  simp only [inter_self] at hGae
  have hS' : {p : ℝ × Plane | p.1 ∈ Icc a b ∩ Icc a b ∧
      ∃ z ∈ B p.1, torusNorm l (p.2 - z) ≤ d / 8} ⊆ S :=
    fun p hp => hS ⟨hp.1.1, hp.2⟩
  have hG₀ : Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ S)] G :=
    hG.comp (measurable_fst.prodMk (measurable_snd.mono le_rfl (noiseSigma_mono hS')))
  have hGa : Measurable G :=
    hG₀.comp (measurable_fst.prodMk (measurable_snd.mono le_rfl (noiseSigma_le hξ.toIsWhiteNoise)))
  have hT : MeasurableSet T := by
    have he : T = ⋂ q ∈ Icc a b, (fun X : Path => X q) ⁻¹' B q := by
      ext X
      simp only [T, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [he]
    exact (isClosed_iInter fun q => isClosed_iInter fun _ =>
      (hB q).preimage (continuous_eval.comp (continuous_id.prodMk continuous_const))).measurableSet
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (measurable_weight η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hξ.measurable_uncurry
      measurableSet_Icc (Metric.isBounded_Icc a b))
  have hI : Measurable ((T ×ˢ (univ : Set Ω)).indicator W) :=
    hW.indicator (hT.prod MeasurableSet.univ)
  have hWae : ∀ᵐ p ∂μ.prod P, G p = (T ×ˢ (univ : Set Ω)).indicator W p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hGa hI)).2
    exact Eventually.of_forall fun X => (hGae X).mono fun ω h => by
      rw [indicator_prod_univ_apply]
      exact h
  have hswap : ∀ᵐ p ∂P.prod μ, G p.swap = (T ×ˢ (univ : Set Ω)).indicator W p.swap := by
    have hp : MeasurableSet {p : Path × Ω | G p = (T ×ˢ (univ : Set Ω)).indicator W p} :=
      measurableSet_eq_fun hGa hI
    rw [← Measure.prod_swap] at hWae
    exact (ae_map_iff measurable_swap.aemeasurable hp).1 hWae
  have hM : Measurable[noiseSigma ξ S] (fun ω => ∫⁻ X, G (X, ω) ∂μ) :=
    @Measurable.lintegral_prod_left' Path Ω _ (noiseSigma ξ S) μ _ G hG₀
  refine ⟨fun ω => ∫⁻ X, G (X, ω) ∂μ, hM, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
  exact (lintegral_congr_ae hω).trans (by
    simp only [Prod.swap_prod_mk]
    rw [show (fun X => (T ×ˢ (univ : Set Ω)).indicator W (X, ω)) =
        T.indicator (fun X => W (X, ω)) by
      exact funext fun X => indicator_prod_univ_apply T W X ω, lintegral_indicator hT]
    simp only [lawMass, inter_self, W, T])

end KPZ.LocalTest
