module

public import KPZ.Proofs.Sec09b.Tilt.Removal
public import KPZ.Proofs.Sec09b.Tilt.Locality
import KPZ.Proofs.Sec09b.OneInterval.Weights
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Transferring partition events through the removals

The two events in the proof of Lemma 9.20 are measurable for the path and the
retained noise, up to a null set of the reference bridge law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {C₀ d v t : ℝ}

public theorem fixed_sampled_prob (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 0 < t) {I : Set ℝ} (hI : MeasurableSet I) :
    IsProbabilityMeasure (sampledLaw η d v P ξ I 0 t fixedEnds) := by
  obtain ⟨_, hp, hf, _⟩ := Rough.det_mass_facts (η := η) hd hv le_top
    hξ.toIsWhiteNoise hI ht (0, 0)
  rw [sampledLaw_eq_pathSampledLaw]
  refine ((pathMassMeasurability η d v ⊤ hd hv le_top Ω P ξ hξ 0 t ht I hI
    fixedEnds inferInstance 1 measurable_one).2 ?_).1
  filter_upwards [hf] with ω hω
  rw [← mass_eq_pathMass]
  exact ⟨(hp ω).ne', hω⟩

private theorem height_event_version (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b k : ℝ} (hab : a + 2 ≤ b) {R : Set ℝ}
    (hR : Ioo (a + 1) (b - 1) ⊆ R) :
    ∃ B : Set (Ω × Path),
      MeasurableSet[(noiseSigma ξ (R ×ˢ univ)).prod inferInstance] B ∧
      {q : Ω × Path | k < twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1}
        =ᵐ[P ⊗ₘ (bridgeKernel 0 t ∘ₖ fixedEnds)] B := by
  obtain ⟨G, hG, heq⟩ := regional_intervalHeight (η := η) hd hv hξ hab
  let e (X : Path) := (X a, X b)
  have he : Measurable e :=
    (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)
  have hH : noiseSigma ξ (R ×ˢ univ) ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  let B : Set (Ω × Path) := {q | k < G (e q.2, q.1)}
  have hm : Measurable[(noiseSigma ξ (R ×ˢ univ)).prod inferInstance] (fun q : Ω × Path => G (e q.2, q.1)) :=
    hG.comp ((he.comp measurable_snd).prodMk
      (measurable_fst.mono le_rfl (Foundations.Regional.noiseSigma_mono (prod_mono hR le_rfl))))
  refine ⟨B, measurableSet_lt measurable_const hm, ?_⟩
  let κ := bridgeKernel 0 t ∘ₖ (fixedEnds : Kernel Ω (Plane × Plane))
  have hg (ω : Ω) : Measurable fun z => G (z, ω) := by
    let : MeasurableSpace Ω := noiseSigma ξ (Ioo (a + 1) (b - 1) ×ˢ univ)
    exact hG.comp measurable_prodMk_right
  have hh := measurable_intervalHeight (η := η) hd hv hξ.toIsWhiteNoise hab
  have hE : MeasurableSet {q : Ω × Path |
      G (e q.2, q.1) = twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1} :=
    measurableSet_eq_fun
      (hm.mono (sup_le_sup (MeasurableSpace.comap_mono hH) le_rfl) le_rfl)
      (hh.comp ((he.comp measurable_snd).prodMk measurable_fst))
  have hea : ∀ᵐ q ∂(P ⊗ₘ κ),
      G (e q.2, q.1) = twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1 := by
    apply Measure.ae_compProd_of_ae_ae hE
    let ν := κ.map e
    filter_upwards [heq ν (Kernel.IsMarkovKernel.map κ he)] with ω hω
    rw [show ν ω = (κ ω).map e from Kernel.map_apply _ he _] at hω
    exact (ae_map_iff he.aemeasurable (measurableSet_eq_fun (hg ω)
      (hh.comp measurable_prodMk_right))).mp hω
  filter_upwards [hea] with q hq
  exact propext (by change _ ↔ k < G (e q.2, q.1); rw [hq])

public theorem transfer_partition_events (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, Window C₀ d v →
    ∀ s : ℝ, 4 ≤ s → ∀ n j : ℕ, j < n →
    ∀ k L : ℝ,
      let t : ℝ := n * s
      let a : ℝ := j * s
      let b : ℝ := (j + 1) * s
      let μ := heightSampledLaw η d v P ξ t
      let μ' := sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t fixedEnds
      let E := {q : Ω × Path | k < twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1}
      let D := {q : Ω × Path | ∃ u ∈ Icc a b, L < ‖q.2 u - q.2 a‖}
      μ' E ≤ ENNReal.ofReal C * μ E ^ (1 / 4 : ℝ) ∧
      μ' D ≤ ENNReal.ofReal C * μ D ^ (1 / 4 : ℝ) := by
  obtain ⟨C, _, hC⟩ := removal_event_comparison η C₀ hC₀
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw s hs n j hj k L t a b μ μ' E D
  have hs₀ : 0 < s := by linarith
  have ht : 0 < t := mul_pos (Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)) hs₀
  by_cases hn : 2 ≤ n
  · obtain ⟨r, hr, hrs, hrr⟩ := partition_removal_windows hs hj hn
    let R := (⋃ i, middleHalf (r i - 2) (r i + 2))ᶜ
    have hab : a + 2 ≤ b := by dsimp [a, b]; linarith
    have hR : Ioo (a + 1) (b - 1) ⊆ R := by
      intro u hu
      simp only [R, mem_compl_iff, mem_iUnion]
      rintro ⟨i, hi⟩
      rw [middleHalf_center] at hi
      rcases hrs i with h | h <;> rw [h] at hi
      · exact hu.1.not_ge hi.2
      · exact hu.2.not_ge hi.1
    obtain ⟨E', hm, hae⟩ := height_event_version (η := η) (t := t) hξ hw.d_pos hw.v_pos.le
      (k := k) hab hR
    have he := endsRemoved_eq_windows r hrr
    have cmp {A A' : Set (Ω × Path)}
        (hm : MeasurableSet[(noiseSigma ξ (R ×ˢ univ)).prod inferInstance] A')
        (hae : A =ᵐ[P ⊗ₘ (bridgeKernel 0 t ∘ₖ fixedEnds)] A') :
        μ' A ≤ ENNReal.ofReal (max 1 C) * μ A ^ (1 / 4 : ℝ) := by
      unfold μ'
      rw [he]
      exact (hC Ω P ξ hξ d v hw t ht r hr A A' hm hae).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    exact ⟨cmp hm hae, cmp (measurableSet_displacement a b L) EventuallyEq.rfl⟩
  · have hn' : n = 1 := by omega
    have hj' : j = 0 := by omega
    have ha : a = 0 := by simp [a, hj']
    have hb : b = t := by simp [b, t, hn', hj']
    have hμ : μ' = μ := by
      unfold μ' μ heightSampledLaw
      rw [ha, hb, endsRemoved_boundary]
    have : IsProbabilityMeasure μ :=
      fixed_sampled_prob hξ hw.d_pos hw.v_pos.le ht measurableSet_Icc
    have cmp (S : Set (Ω × Path)) : μ' S ≤ ENNReal.ofReal (max 1 C) * μ S ^ (1 / 4 : ℝ) := by
      rw [hμ]
      have hx := ENNReal.rpow_le_rpow_of_exponent_ge (prob_le_one : μ S ≤ 1)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rw [ENNReal.rpow_one] at hx
      exact hx.trans
        (le_mul_of_one_le_left' (by simp))
    exact ⟨cmp E, cmp D⟩

end KPZ.TiltProof
