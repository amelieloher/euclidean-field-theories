module

public import KPZ.Proofs.Sec09b.Local.Regions
public import KPZ.Proofs.Sec09b.Local.Cells
import KPZ.Proofs.Sec09b.Local.PriorTrials
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sanity
import KPZ.Proofs.Common.Independence

/-! The grid trials with an independent exterior, Steps 1 and 2 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v a b : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
public theorem offSlab_le (hξ : IsWhiteNoise ⊤ ξ P) :
    offSlabSigma ξ a b ≤ mΩ := Foundations.Regional.noiseSigma_le hξ

omit mΩ in
/-- Integrating one confined cell mass uses only that disk and the exterior. -/
public theorem measurable_cell_mass (ν : Kernel[offSlabSigma ξ a b] Ω (Plane × Plane))
    [IsMarkovKernel ν] {D : (Plane × Plane) × Ω → ℝ≥0∞}
    {U : Set (ℝ × Plane)} (hD : Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
      (noiseSigma ξ U)] D) {B : Set (Plane × Plane)} (hB : MeasurableSet B) :
    Measurable[offSlabSigma ξ a b ⊔ noiseSigma ξ U] (fun ω => ∫⁻ z in B, D (z, ω) ∂ν ω) := by
  let f (p : Ω × (Plane × Plane)) := B.indicator (fun _ => (1 : ℝ≥0∞)) p.2
  have hf : Measurable[(offSlabSigma ξ a b).prod inferInstance] f :=
    (measurable_const.indicator hB).comp measurable_snd
  have hm := Removal.measurable_split_integral ν hf hD
  have he := hm.comp ((measurable_id'' le_sup_left).prodMk (measurable_id'' le_sup_right))
  convert he using 1
  funext ω
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ B <;> simp [f, hz]

/-- Comparison of the sum of successful prior masses with the unconfined
total, followed by the frozen Chebyshev bound. -/
public theorem high_tilt_of_overload (hξ : IsWhiteNoise ⊤ ξ P)
    {r L R : ℝ} {B : ℤ} (hr : 0 < r) (hsep : 2 * (R + d / 8) ≤ r * (B : ℝ))
    (ν : Kernel[offSlabSigma ξ a b] Ω (Plane × Plane)) [IsMarkovKernel ν]
    (D : CellIndex → (Plane × Plane) × Ω → ℝ≥0∞)
    (hD : ∀ i, Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
      (noiseSigma ξ (diskRegion a b d R (squareCentre r i)))] (D i))
    (hDom : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ z ∂ν ω,
      D i (z, ω) ≤ twoEndedMass η d v ξ a b z.1 z.2 ω)
    {cap τ κ H V₀ γ : ℝ} (hcap : 0 ≤ cap) (hτ : 0 < τ) (hκ : 0 < κ)
    (hsmall : (((Finset.Icc (-B) B).card ^ 2 : ℕ) : ℝ) * cap ≤ κ ^ 2 * τ / 8)
    (hprob : ∀ i, ∀ z ∈ cell r L i, κ ≤ P.real {ω | ENNReal.ofReal (Real.exp H) < D i (z, ω)})
    (hV₀ : Real.exp (γ + V₀) ≤ Real.exp H * (κ * τ / 2))
    (hTf : ∀ᵐ ω ∂P, (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂ν ω) ≠ ⊤) :
    P.real {ω | ENNReal.ofReal τ < ∑' i, min (ν ω (cell r L i)) (ENNReal.ofReal cap)} ≤
      2 * P.real {ω | V₀ < Real.log (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂ν ω).toReal - γ} := by
  let _ : MeasurableSpace Ω := mΩ
  let U i := diskRegion a b d R (squareCentre r i)
  let G (i : CellIndex) := {q : (Plane × Plane) × Ω |
    q.1 ∈ cell r L i ∧ ENNReal.ofReal (Real.exp H) < D i q}
  have hsubset (i : CellIndex) : U i ⊆ timeSlab a b := fun _ h => ⟨h.1.2, mem_univ _⟩
  have hG (i : CellIndex) : MeasurableSet[(inferInstance : MeasurableSpace (Plane × Plane)).prod
      (noiseSigma ξ (U i))] (G i) :=
    (measurable_fst (measurableSet_cell _ _ _)).inter (measurableSet_lt measurable_const (hD i))
  have hprob' (i : CellIndex) (z : Plane × Plane) (hz : z ∈ cell r L i) :
      κ ≤ P.real {ω | (z, ω) ∈ G i} := by
    simpa only [G, mem_ofPred_eq, hz, true_and] using hprob i z hz
  have htrial := prior_trials (offSlab_le hξ)
    (Foundations.Regional.noiseSigma_le hξ (R := timeSlab a b))
    (KPZ.indep_noiseSigma_of_disjoint hξ disjoint_compl_left)
    ν (cell r L) (measurableSet_cell r L)
    (fun i => noiseSigma ξ (U i)) (fun i => Foundations.Regional.noiseSigma_mono (hsubset i))
    G hG (fun i _ h => ⟨h.1, mem_univ _⟩) (neighbours B) _ (card_neighbours B)
    (fun i j hij => KPZ.indep_noiseSigma_of_disjoint hξ (disjoint_regions hr hsep hij))
    hcap hτ hκ hsmall hprob'
  refine htrial.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [hDom, hTf] with ω hdom ht hw
  let Gi (i : CellIndex) := {z | (z, ω) ∈ G i}
  let T := ∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂ν ω
  let U₀ (z : Plane × Plane) := twoEndedMass η d v ξ a b z.1 z.2 ω
  have hGi i : MeasurableSet (Gi i) :=
    (measurable_id.prodMk measurable_const) (hG i)
  have hdis : Pairwise (fun i j => Disjoint (Gi i) (Gi j)) :=
    fun i j hij => (disjoint_cells r L hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have hpart : ENNReal.ofReal (Real.exp H) * (∑' i, ν ω (Gi i)) ≤ T := by
    rw [← measure_iUnion hdis hGi]
    have hgood : ∀ᵐ z ∂ν ω, z ∈ ⋃ i, Gi i → ENNReal.ofReal (Real.exp H) ≤ U₀ z := by
      filter_upwards [ae_all_iff.2 hdom] with z hz hmem
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact hi.2.le.trans (hz i)
    rw [← Measure.restrict_apply_univ, ← lintegral_const, ← lintegral_indicator (MeasurableSet.iUnion hGi)]
    exact lintegral_mono_ae (hgood.mono fun z hz => by
      by_cases hm : z ∈ ⋃ i, Gi i
      · simpa only [indicator_of_mem hm] using hz hm
      · rw [indicator_of_notMem hm]
        exact zero_le)
  have hT : ENNReal.ofReal (Real.exp (γ + V₀)) < T := by
    refine ((ENNReal.ofReal_le_ofReal hV₀).trans_lt ?_).trans_le hpart
    rw [ENNReal.ofReal_mul (Real.exp_pos H).le]
    exact ENNReal.mul_lt_mul_right (by simp [Real.exp_pos]) (by simp) hw
  have ht' := ENNReal.toReal_strict_mono ht hT
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht'
  have hh := Real.log_lt_log (Real.exp_pos _) ht'
  rw [Real.log_exp] at hh
  change γ + V₀ < Real.log T.toReal at hh
  change V₀ < Real.log T.toReal - γ
  linarith only [hh]

end KPZ.IntervalLocal
