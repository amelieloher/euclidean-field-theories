module

public import KPZ.Proofs.Sec09b.Tilt.Geometry
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Closed.RemovalPartEvents
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import KPZ.Proofs.Common.Independence

/-!
# Log ratios and event probabilities at the two ends

Application of the removal lemma in the proof of Lemma 9.20.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {C₀ d v t : ℝ}

public abbrev fixedEnds : Kernel Ω (Plane × Plane) :=
  Kernel.const Ω (Measure.dirac (0, 0))

public abbrev logMass (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (t : ℝ) (I : Set ℝ) : Ω → ℝ :=
  fun ω => Real.log (mass η d v ξ I 0 t fixedEnds ω).toReal

include P in
private theorem removal_indep (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) :
    Indep (MeasurableSpace.comap (fun ω : Ω => fixedEnds ω) inferInstance ⊔
      noiseSigma ξ ((Icc a b)ᶜ ×ˢ univ)) (noiseSigma ξ (Icc a b ×ˢ univ)) P := by
  have hc : MeasurableSpace.comap (fun ω : Ω => fixedEnds ω) inferInstance = ⊥ :=
    MeasurableSpace.comap_const _
  rw [hc, bot_sup_eq]
  apply KPZ.indep_noiseSigma hξ
  rw [← Set.inter_prod, compl_inter_self, empty_prod, measure_empty]

public theorem log_ratio_bound (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, Window C₀ d v →
    ∀ t : ℝ, 0 < t → ∀ I : Set ℝ, MeasurableSet I → Bornology.IsBounded I →
    ∀ r : ℝ, 2 ≤ r → r ≤ t - 2 → ∀ p : ℝ, 1 ≤ p →
      let X := logMass η d v ξ t I - logMass η d v ξ t (I \ middleHalf (r - 2) (r + 2))
      MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (p * B ^ (1 / p)) := by
  obtain ⟨C, hC, hratio⟩ := removal_partRatio η C₀ hC₀ 1 one_pos
  refine ⟨1 + C, by linarith, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw t ht I hI hIb r hr hrt p hp X
  let a := r - 2
  let b := r + 2
  let J := I \ middleHalf a b
  let M := mass η d v ξ I 0 t (fixedEnds : Kernel Ω (Plane × Plane))
  let N := mass η d v ξ J 0 t (fixedEnds : Kernel Ω (Plane × Plane))
  let U := fun ω => M ω / N ω
  let H : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨noiseSigma ξ ((Icc a b)ᶜ ×ˢ univ), Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise⟩
  have hJ : MeasurableSet J := hI.diff measurableSet_Icc
  obtain ⟨hM, hMpos, hMfin, _⟩ := Rough.det_mass_facts (η := η)
    hw.d_pos hw.v_pos.le (le_top (a := ENNReal.ofReal d)) hξ.toIsWhiteNoise hI ht (0, 0)
  obtain ⟨hN, hNpos, hNfin, _⟩ := Rough.det_mass_facts (η := η)
    hw.d_pos hw.v_pos.le (le_top (a := ENNReal.ofReal d)) hξ.toIsWhiteNoise hJ ht (0, 0)
  have hξind : Indep H.1 (noiseSigma ξ (Icc a b ×ˢ univ)) P := by
    apply KPZ.indep_noiseSigma hξ.toIsWhiteNoise
    rw [← Set.inter_prod, compl_inter_self, empty_prod, measure_empty]
  have key := hratio d v hw ⊤ (by simp) le_top Ω P ξ hξ I 0 t ht hI hIb fixedEnds
    inferInstance a b (by dsimp [a]; linarith) (by dsimp [a, b]; linarith)
    (by dsimp [b]; linarith) (by dsimp [a, b]; linarith) H measurable_const le_rfl hξind
    1 (Or.inl rfl)
    (by
      filter_upwards [hMfin] with ω hf
      rw [← mass_eq_pathMass]
      exact ⟨(hMpos ω).ne', hf⟩)
    (by
      filter_upwards [hNfin] with ω hf
      rw [← mass_eq_pathMass]
      exact ⟨(hNpos ω).ne', hf⟩) univ MeasurableSet.univ
  simp only [← mass_eq_pathMass, Measure.restrict_univ, measure_univ, mul_one] at key
  have hexp : (∫⁻ ω, ENNReal.ofReal (Real.exp (1 * |X ω| / 1)) ∂P) ≤
      ENNReal.ofReal (1 + C) := by
    calc
      _ ≤ ∫⁻ ω, 1 + (U ω ^ (2 : ℝ) + U ω ^ (-(1 : ℝ))) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hMfin, hNfin] with ω hMf hNf
        have hmp : 0 < (M ω).toReal := ENNReal.toReal_pos (hMpos ω).ne' hMf
        have hnp : 0 < (N ω).toReal := ENNReal.toReal_pos (hNpos ω).ne' hNf
        let u := (M ω).toReal / (N ω).toReal
        have hu : 0 < u := div_pos hmp hnp
        have hU : U ω = ENNReal.ofReal u := by
          unfold U u
          rw [ENNReal.ofReal_div_of_pos hnp, ENNReal.ofReal_toReal hMf,
            ENNReal.ofReal_toReal hNf]
        have hX : X ω = Real.log u := (Real.log_div hmp.ne' hnp.ne').symm
        rw [hX, hU, one_mul, div_one, ENNReal.ofReal_rpow_of_pos hu,
          ENNReal.ofReal_rpow_of_pos hu, Real.rpow_neg_one, Real.rpow_two,
          ← ENNReal.ofReal_add (sq_nonneg u) (inv_nonneg.2 hu.le), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total 0 (Real.log u) with hlog | hlog
        · rw [abs_of_nonneg hlog, Real.exp_log hu]
          have := inv_nonneg.2 hu.le
          nlinarith [sq_nonneg (u - 1)]
        · rw [abs_of_nonpos hlog, Real.exp_neg, Real.exp_log hu]
          linarith [sq_nonneg u]
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add zero_le_one hC.le, ENNReal.ofReal_one]
        exact add_le_add_right key _
  have hx : Measurable X := (ENNReal.measurable_toReal.comp hM).log.sub (ENNReal.measurable_toReal.comp hN).log
  have bound := Rough.eLpNorm_le_of_exp_moment hx one_pos one_pos
    (show 0 < 1 + C by linarith) hexp hp
  rw [one_mul, div_one] at bound
  exact ⟨bound.trans_lt ENNReal.ofReal_lt_top, bound⟩

public theorem removal_event_comparison (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, Window C₀ d v →
    ∀ t : ℝ, 0 < t → ∀ r : Fin 2 → ℝ, (∀ i, 2 ≤ r i ∧ r i ≤ t - 2) →
    ∀ A A' : Set (Ω × Path),
      MeasurableSet[(noiseSigma ξ ((⋃ i, middleHalf (r i - 2) (r i + 2))ᶜ ×ˢ univ)).prod
        inferInstance] A' →
      A =ᵐ[P ⊗ₘ (bridgeKernel 0 t ∘ₖ fixedEnds)] A' →
      sampledLaw η d v P ξ (Icc 1 (t - 1) \ ⋃ i, middleHalf (r i - 2) (r i + 2)) 0 t
        fixedEnds A ≤ ENNReal.ofReal C * heightSampledLaw η d v P ξ t A ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hevents⟩ := removal_partEvents η C₀ hC₀ 2
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw t ht r hr A A' hm hae
  let a := fun i : Fin 2 => r i - 2
  let b := fun i : Fin 2 => r i + 2
  have h₁ (i : Fin 2) : 0 ≤ a i ∧ a i < b i ∧ b i ≤ t ∧ b i - a i ≤ 4 := by
    obtain ⟨hl, hu⟩ := hr i
    dsimp [a, b]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have h₂ (m : ℕ) :
      ∀ᵐ ω ∂P, mass η d v ξ (Icc 1 (t - 1) \ ⋃ i : Fin 2, ⋃ _ : i.val < m,
        middleHalf (a i) (b i)) 0 t fixedEnds ω ≠ 0 ∧
        mass η d v ξ (Icc 1 (t - 1) \ ⋃ i : Fin 2, ⋃ _ : i.val < m,
        middleHalf (a i) (b i)) 0 t fixedEnds ω ≠ ⊤ := by
    have hI : MeasurableSet (Icc 1 (t - 1) \ ⋃ i : Fin 2, ⋃ _ : i.val < m,
        middleHalf (a i) (b i)) := measurableSet_Icc.diff <|
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc
    obtain ⟨_, hpos, hfin, _⟩ := Rough.det_mass_facts (η := η)
      hw.d_pos hw.v_pos.le (le_top (a := ENNReal.ofReal d)) hξ.toIsWhiteNoise hI ht (0, 0)
    filter_upwards [hfin] with ω hω
    exact ⟨(hpos ω).ne', hω⟩
  have hc : MeasurableSpace.comap (fun ω : Ω => fixedEnds ω) inferInstance = ⊥ :=
    MeasurableSpace.comap_const _
  have h₃ : MeasurableSet[(MeasurableSpace.comap (fun ω : Ω => fixedEnds ω) inferInstance ⊔
      noiseSigma ξ ((⋃ i, middleHalf (a i) (b i))ᶜ ×ˢ univ)).prod inferInstance] A' := by
    rw [hc, bot_sup_eq]
    exact hm
  have key := (hevents d v hw ⊤ (by simp) le_top Ω P ξ hξ (Icc 1 (t - 1)) 0 t ht
    measurableSet_Icc (Metric.isBounded_Icc _ _) fixedEnds inferInstance a b h₁
    (fun i => removal_indep hξ.toIsWhiteNoise (a i) (b i)) (fun m _ => h₂ m) A A' h₃ hae).1
  norm_num at key
  exact key

end

end KPZ.TiltProof
