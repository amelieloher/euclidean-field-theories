module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Independence.Isometry
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Profile.PathProfile
import Mathlib.Probability.Independence.Integration

/-!
# Averaging over the removed noise

For a fixed path the weight of the removed times is independent of the retained noise
and has mean one, as in the proof of Lemma 8.7.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CutsProof

open Foundations.Additivity Foundations.Measurability Foundations.Regional

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
  (η : Mollifier) {d v : ℝ}

private theorem profile_supported (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : Set ℝ} (hJ : MeasurableSet J) (hfJ : volume J < ⊤) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ J ×ˢ (univ : Set Plane) → pathProfile η d v l J X p = 0 := by
  have hp := (Foundations.pathProfile η d v l hd hv hl J hJ hfJ).1 X
  have he := hp.coeFn_toLp
  filter_upwards [he] with p hp' hnot
  have hn : p.1 ∉ J := fun h => hnot ⟨h, mem_univ _⟩
  have heq : pathProfile η d v l J X p = pathProfileFun η d v l J X p := by
    simpa only [pathProfile, dite_eq_left hp] using hp'
  rw [heq]
  simp [pathProfileFun, hn]

/-- Jointly measurable version of the path weight over the sigma-algebra of its active times. -/
public theorem regional_weight (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {J : Set ℝ} (hJ : MeasurableSet J) (hfJ : volume J < ⊤) :
    ∃ G : Path × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ (J ×ˢ univ))] G ∧
      ∀ X, (fun ω => G (X, ω)) =ᵐ[P] fun ω => ENNReal.ofReal (weight η d v ξ J X ω) := by
  obtain ⟨E⟩ := basis_nonempty (l := l) (J ×ˢ (univ : Set Plane))
  let G (p : Path × Ω) := ENNReal.ofReal (Real.exp
    (E.series ξ (pathProfile η d v l J p.1) p.2 - pairPotential η d v 0 * (volume J).toReal / 2))
  refine ⟨G, ?_, fun X => ?_⟩
  · have hc := (Foundations.pathProfile η d v l hd hv hl J hJ hfJ).2.1
    let : MeasurableSpace Ω := noiseSigma ξ (J ×ˢ univ)
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((E.measurable_series.comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)).sub_const _))
  · filter_upwards [E.series_ae_eq hξ (profile_supported η hd hv hl hJ hfJ X)] with ω hω
    simp only [G, weight, hω]

omit mΩ in
private theorem measurable_weight_regional_section (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : Set ℝ} (hJ : MeasurableSet J) (hfJ : volume J < ⊤) (X : Path) :
    Measurable[noiseSigma ξ (J ×ˢ univ)] fun ω => ENNReal.ofReal (weight η d v ξ J X ω) := by
  have hm : Measurable[noiseSigma ξ (J ×ˢ univ)] (ξ (pathProfile η d v l J X)) :=
    measurable_iff_comap_le.2 (le_iSup₂_of_le _ (profile_supported η hd hv hl hJ hfJ X) le_rfl)
  let : MeasurableSpace Ω := noiseSigma ξ (J ×ˢ univ)
  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hm.sub_const _))

private theorem indep_noise_times (hξ : IsWhiteNoise l ξ P) {J K : Set ℝ} (hJK : Disjoint J K) :
    Indep (noiseSigma ξ (J ×ˢ univ)) (noiseSigma ξ (K ×ˢ univ)) P := by
  let S : Bool → Set (ℝ × Plane) := fun b => cond b (J ×ˢ univ) (K ×ˢ univ)
  have hdis : Pairwise fun i j => spaceTimeMeasure l (S i ∩ S j) = 0 := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · have h : S false ∩ S true = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro p hp
        exact Set.disjoint_left.mp hJK hp.2.1 hp.1.1
      rw [h, measure_empty]
    · have h : S true ∩ S false = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro p hp
        exact Set.disjoint_left.mp hJK hp.1.1 hp.2.1
      rw [h, measure_empty]
    · exact (hij rfl).elim
  have hi : iIndep (fun i => noiseSigma ξ (S i)) P :=
    Foundations.noiseIndependence l Ω P ξ hξ S hdis
  have he : Indep (noiseSigma ξ (S true)) (noiseSigma ξ (S false)) P :=
    hi.indep (by decide : true ≠ false)
  exact he

/-- Integrating a test of the retained noise against the full weight removes the other times. -/
public theorem lintegral_weight_remove (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {J K : Set ℝ}
    (hJ : MeasurableSet J) (hK : MeasurableSet K) (hfJ : volume J < ⊤) (hfK : volume K < ⊤)
    (hJK : Disjoint J K) (X : Path) {T : Ω → ℝ≥0∞}
    (hT : Measurable[noiseSigma ξ (J ×ˢ univ)] T) :
    (∫⁻ ω, ENNReal.ofReal (weight η d v ξ (J ∪ K) X ω) * T ω ∂P) =
      ∫⁻ ω, ENNReal.ofReal (weight η d v ξ J X ω) * T ω ∂P := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hprod := weight_union_ae η hξ hd hv hl hJ hK hfJ hfK hJK X
  have hmJ := measurable_weight_regional_section (ξ := ξ) η hd hv hl hJ hfJ X
  have hmK := measurable_weight_regional_section (ξ := ξ) η hd hv hl hK hfK X
  have hmJT : Measurable[noiseSigma ξ (J ×ˢ univ)] fun ω =>
      ENNReal.ofReal (weight η d v ξ J X ω) * T ω := hmJ.mul hT
  calc
    _ = ∫⁻ ω, (ENNReal.ofReal (weight η d v ξ J X ω) * T ω) *
        ENNReal.ofReal (weight η d v ξ K X ω) ∂P := by
      refine lintegral_congr_ae (hprod.mono fun ω hω => ?_)
      dsimp only
      have hn : 0 ≤ weight η d v ξ J X ω := (Real.exp_pos _).le
      rw [hω, ENNReal.ofReal_mul hn]
      ac_rfl
    _ = _ := by
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          (noiseSigma_le hξ) (noiseSigma_le hξ) (indep_noise_times hξ hJK) hmJT hmK,
        lintegral_weight η hd hv hdl hξ hK hfK X, mul_one]

omit [IsProbabilityMeasure P] in
/-- The weight of a finite union of disjoint time sets factors along each fixed path. -/
public theorem weight_iUnion_ae {ι : Type} [Fintype ι] (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (J : ι → Set ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) (hfJ : ∀ i, volume (J i) < ⊤)
    (hdis : Pairwise (fun i j => Disjoint (J i) (J j))) (X : Path) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (weight η d v ξ (⋃ i, J i) X ω) =
      ∏ i, ENNReal.ofReal (weight η d v ξ (J i) X ω) := by
  classical
  have haux (F : Finset ι) : ∀ᵐ ω ∂P,
      ENNReal.ofReal (weight η d v ξ (⋃ i ∈ F, J i) X ω) =
        ∏ i ∈ F, ENNReal.ofReal (weight η d v ξ (J i) X ω) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, Finset.prod_empty]
      have hξ0 : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
        filter_upwards [Foundations.NoiseGen.noise_add_ae hξ 0 0] with ω hω
        rw [add_zero] at hω
        linarith
      filter_upwards [hξ0] with ω hω
      have hp : pathProfile η d v l ∅ X = 0 := by
        unfold pathProfile
        split
        · apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp ‹_›, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)] with p hp hz
          simp only [hp, hz, pathProfileFun, indicator_empty, Pi.zero_apply, mul_zero, zero_mul]
        · rfl
      simp only [weight, hp, hω, measure_empty, ENNReal.toReal_zero, mul_zero,
        zero_div, sub_zero, Real.exp_zero, ENNReal.ofReal_one]
    | insert i F hi ih =>
      rw [Finset.set_biUnion_insert]
      have hdis' : Disjoint (J i) (⋃ j ∈ F, J j) :=
        Set.disjoint_iUnion_right.2 fun j => Set.disjoint_iUnion_right.2 fun hj =>
          hdis (fun h => hi (h ▸ hj))
      have hm : MeasurableSet (⋃ j ∈ F, J j) := F.measurableSet_biUnion fun j _ => hJ j
      have hf : volume (⋃ j ∈ F, J j) < ⊤ :=
        (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => hfJ j)
      filter_upwards [ih, weight_union_ae η hξ hd hv hl (hJ i) hm (hfJ i) hf hdis' X] with ω ha hb
      have hn : 0 ≤ weight η d v ξ (J i) X ω := (Real.exp_pos _).le
      rw [hb, ENNReal.ofReal_mul hn, ha, Finset.prod_insert hi]
  simpa only [Finset.mem_univ, iUnion_true] using haux Finset.univ

end KPZ.CutsProof
