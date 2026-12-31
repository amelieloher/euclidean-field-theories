module

public import KPZ.Statements.Sec10.Shared
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.KernelBound.Regional
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Future-measurable versions for the events in the proof of Lemma 10.6. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.FuturesProof

open Foundations

public theorem point_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ}
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (ht : 2 ≤ t) :
    ∃ Z : Ω → ℝ, Measurable[noiseSigma ξ (Ici 0 ×ˢ univ)] Z ∧
      twoEndedHeight η d v ξ 1 (t + 1) 0 0 =ᵐ[P] Z := by
  let I := Icc (1 + 1 : ℝ) (t + 1 - 1)
  let m := noiseSigma ξ (Ici 0 ×ˢ univ)
  let _ : MeasurableSpace Ω := mΩ
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hI : I ⊆ Ici 0 := fun _ h => le_trans (by norm_num) h.1
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) (Ici 0 ×ˢ (univ : Set Plane))
  let μ := bridge 1 (t + 1) (0 : Plane) 0
  let : IsProbabilityMeasure μ := Measurability.isProbabilityMeasure_bridge ..
  let W (ζ : NoiseSpace l → Ω → ℝ) (q : Path × Ω) :=
    ENNReal.ofReal (weight η d v ζ I q.1 q.2)
  have hW : Measurable[(inferInstance : MeasurableSpace Path).prod mΩ] (W ξ) :=
    ENNReal.measurable_ofReal.comp
      (Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry measurableSet_Icc
        (Metric.isBounded_Icc _ _))
  have hm : Measurable[(inferInstance : MeasurableSpace Path).prod m] (W (E.series ξ)) := by
    exact ENNReal.measurable_ofReal.comp
      (@Measurability.measurable_weight η d v l Ω m (E.series ξ) hd hv hl
        E.measurable_series I measurableSet_Icc
        (Metric.isBounded_Icc _ _))
  let Z (ω : Ω) : ℝ := Real.log (∫⁻ X, W (E.series ξ) (X, ω) ∂μ).toReal
  have hZ : Measurable[m] Z := by
    let _ : MeasurableSpace Ω := m
    exact (Measurable.lintegral_prod_left' (μ := μ) hm).ennreal_toReal.log
  have hle : m ≤ mΩ := Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hm' : Measurable[(inferInstance : MeasurableSpace Path).prod mΩ] (W (E.series ξ)) :=
    hm.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hle)) le_rfl
  have he (X : Path) : ∀ᵐ ω ∂P, W ξ (X, ω) = W (E.series ξ) (X, ω) := by
    have hs := KernelProof.profile_support (η := η) hd hv hl (1 + 1) (t + 1 - 1) X
    have he := E.series_ae_eq hξ.toIsWhiteNoise (hs.mono fun p hp hn =>
      hp fun hi => hn ⟨hI hi.1, hi.2⟩)
    filter_upwards [he] with ω hω
    change E.series ξ (pathProfile η d v l I X) ω = ξ (pathProfile η d v l I X) ω at hω
    simp only [W, weight, hω]
  have hae : ∀ᵐ ω ∂P, ∀ᵐ X ∂μ, W ξ (X, ω) = W (E.series ξ) (X, ω) :=
    (Measure.ae_ae_comm (μ := μ) (ν := P) (p := fun X ω => W ξ (X, ω) = W (E.series ξ) (X, ω))
      (measurableSet_eq_fun hW hm')).1 (Eventually.of_forall he)
  have hconv := twoEndedConvex η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise 1 (t + 1)
    (by linarith)
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hconv.1, hae] with ω hω hw
  have hmass := hω 0 0
  rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac] at hmass
  have hi : I ∩ Icc 1 (t + 1) = I := inter_eq_left.mpr
    (Icc_subset_Icc (by norm_num) (by linarith))
  change (∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc 1 (t + 1)) X ω) ∂μ) = _ at hmass
  rw [hi] at hmass
  have hh : (∫⁻ X, W ξ (X, ω) ∂μ) = _ := hmass
  rw [lintegral_congr_ae hw] at hh
  dsimp only [Z]
  rw [hh, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

public theorem increment_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {d v t b γ : ℝ}
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (ht : 0 ≤ t)
    (H : Ω → Height) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) :
    ∃ V : Ω → ℝ, Measurable[MeasurableSpace.comap H inferInstance ⊔
      noiseSigma ξ (Ici 0 ×ˢ univ)] V ∧
      (fun ω => smoothedHeight b (flow η d v ξ 0 t (H ω) ω) 0 -
        smoothedHeight 1 (H ω) 0 - γ) =ᵐ[P] V := by
  obtain ⟨Ψ, hΨ, hΨeq⟩ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.1
  let m := MeasurableSpace.comap H inferInstance ⊔ noiseSigma ξ (Ici 0 ×ˢ univ)
  have hle : noiseSigma ξ (Icc 0 t ×ˢ univ) ≤ m :=
    (Regional.noiseSigma_mono (prod_mono Icc_subset_Ici_self (Subset.rfl : (univ : Set Plane) ⊆ univ))).trans
      le_sup_right
  have hH : Measurable[m] H := measurable_iff_comap_le.2 le_sup_left
  have hs (s : ℝ) : Measurable fun h : Height => smoothedHeight s h 0 :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  let V (ω : Ω) := smoothedHeight b (Ψ ((t, H ω), ω)) 0 - smoothedHeight 1 (H ω) 0 - γ
  have hV : Measurable[m] V :=
    (((hs b).comp (hΨ.comp ((measurable_const.prodMk hH).prodMk
      (measurable_id'' hle)))).sub ((hs 1).comp hH)).sub_const _
  refine ⟨V, hV, ?_⟩
  filter_upwards [hΨeq t ⟨ht, le_rfl⟩, hper] with ω he hp
  dsimp only [V]
  rw [he _ hp]

public theorem upper_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → ℝ} (hm : AEMeasurable V P) {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hn : eLpNorm V 1 P ≤ ENNReal.ofReal (C * A)) :
    P {ω | 2 * C * A < V ω} ≤ ENNReal.ofReal (1 / 2) := by
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable] at hn
  have he : ENNReal.ofReal (2 * C * A) * P {ω | 2 * C * A < V ω} ≤
      ENNReal.ofReal (C * A) := by
    refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le) (le_trans
      (mul_meas_ge_le_lintegral₀ hm.enorm _) hn)
    exact fun ω h => (ENNReal.ofReal_le_ofReal (h.le.trans (le_abs_self (V ω)))).trans_eq
      (by rw [Real.enorm_eq_ofReal_abs])
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (2 * C * A) ≠ 0)
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity), show (2 * C * A) * (1 / 2) = C * A by ring]
  exact he

public theorem removal_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → ℝ} (hm : AEMeasurable R P) {C A : ℝ}
    (hn : (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * R ω) + Real.exp (-1 * R ω)) ∂P) ≤
      ENNReal.ofReal C) :
    P {ω | R ω < -A / 2} ≤ ENNReal.ofReal (C * Real.exp (-A / 2)) := by
  have he : ENNReal.ofReal (Real.exp (A / 2)) * P {ω | R ω < -A / 2} ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (A / 2)) *
          P {ω | ENNReal.ofReal (Real.exp (A / 2)) ≤ ENNReal.ofReal (Real.exp (-R ω))} := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply measure_mono
        exact fun ω h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          change R ω < -A / 2 at h
          linarith))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-R ω)) ∂P :=
        mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp_aemeasurable hm.neg.exp) _
      _ ≤ _ := (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by
        rw [neg_mul, one_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le)).trans hn
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (Real.exp (A / 2)) ≠ 0)
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, show
    Real.exp (A / 2) * (C * Real.exp (-A / 2)) = C by
      rw [mul_left_comm, ← Real.exp_add, show A / 2 + -A / 2 = 0 by ring, Real.exp_zero, mul_one]]
  exact he

end KPZ.FuturesProof
