module

public import KPZ.Proofs.Foundations.LinearField.HeightSeries
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Uniform spatial moments from the summable Fourier coefficient moments. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Foundations.LinearField

private theorem enorm_tsum_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (U : (Fin 2 → ℤ) → Ω → ℝ)
    (hU : ∀ m, MemLp (U m) q P) (hfin : (∑' m, eLpNorm (U m) q P) ≠ ⊤) :
    ∃ G : Lp ℝ q P, ‖G‖ₑ ≤ ∑' m, eLpNorm (U m) q P ∧
      ∀ᵐ ω ∂P, G ω = ∑' m, U m ω := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  let V (m : Fin 2 → ℤ) := (hU m).toLp (U m)
  have he (m : Fin 2 → ℤ) : ‖V m‖ₑ = eLpNorm (U m) q P := Lp.enorm_toLp _
  have hv : (∑' m, ‖V m‖ₑ) ≠ ⊤ := by simpa only [he] using hfin
  refine ⟨∑' m, V m, ?_, ?_⟩
  · simpa only [he] using (enorm_tsum_le_tsum_enorm (f := V))
  · filter_upwards [Lp.hasSum_coeFn_tsum hv, ae_all_iff.2 (fun m => (hU m).coeFn_toLp)]
      with ω hω hcoe
    exact (hω.congr_fun (fun m => (hcoe m).symm)).tsum_eq.symm

private theorem spatialCnNorm_le_weighted_sum {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (Z : (Fin 2 → ℤ) → ℂ) (hZ : ∀ j : ℕ, Summable (fun m =>
      (1 + ‖angularFrequency l m‖) ^ j * ‖Z m‖)) (j : ℕ)
    {f : Plane → ℝ} (hf : ∀ x, f x = ∑' m, (Z m * character (angularFrequency l m) x).re) :
    spatialCnNorm j f ≤ ENNReal.ofReal (∑' m, (1 + ‖angularFrequency l m‖) ^ j * ‖Z m‖) := by
  unfold spatialCnNorm
  rw [funext hf]
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine ((real_series_smooth hl hlt Z hZ).2.2 i x).trans ?_
  apply (hZ i).tsum_le_tsum _ (hZ j)
  intro m
  have ha : 1 ≤ 1 + ‖angularFrequency l m‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)

private theorem height_ae_bound {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hN : 0 < N) (j : ℕ) {q : ℝ≥0∞} (t : ℝ)
    (G : Lp ℝ q P) (hGa : ∀ᵐ ω ∂P, G ω = ∑' m,
      (1 + ‖angularFrequency l m‖) ^ j *
        ‖modeNoise η d (lt_of_lt_of_le zero_lt_one hl) hlt hN ξ m t ω‖) :
    ∀ᵐ ω ∂P, spatialCnNorm j (stationaryHeatHeight η d N ξ t ω) ≤ ‖G ω‖ₑ := by
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  filter_upwards [height_series_ae hξ η hd hd₁ hl hlt hN t,
    ae_weighted_modeNoise_summable hξ η hd hl₀ hlt hN t, hGa] with ω hω hW hg
  rw [hg, Real.enorm_eq_ofReal (tsum_nonneg (fun m => mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)))]
  exact spatialCnNorm_le_weighted_sum hl₀ hlt (fun m => modeNoise η d hl₀ hlt hN ξ m t ω) hW j hω

private theorem eLpNorm_le_enorm_of_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ≥0∞} {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P)
    (G : Lp ℝ q P) (hG : ∀ᵐ ω ∂P, F ω ≤ ‖G ω‖ₑ) :
    eLpNorm F q P ≤ ‖G‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_mono_enorm_ae (g := ⇑G) hF.aestronglyMeasurable
  simpa only [enorm_eq_self] using hG

private theorem height_Lp_of_ae_series {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hN : 0 < N) (j : ℕ) {q : ℝ≥0∞} (t : ℝ)
    (G : Lp ℝ q P) (hGa : ∀ᵐ ω ∂P, G ω = ∑' m,
      (1 + ‖angularFrequency l m‖) ^ j *
        ‖modeNoise η d (lt_of_lt_of_le zero_lt_one hl) hlt hN ξ m t ω‖) :
    eLpNorm (fun ω => spatialCnNorm j (stationaryHeatHeight η d N ξ t ω)) q P ≤ ‖G‖ₑ := by
  let L : Ω → Height := stationaryHeatHeight η d N ξ t
  change eLpNorm (fun ω => spatialCnNorm j (L ω)) q P ≤ ‖G‖ₑ
  have hm : Measurable (Function.uncurry (stationaryHeatHeight η d N ξ)) :=
    measurable_stationaryHeatHeight hξ η hd hd₁ hl hlt hN
  have hL : Measurable L := by
    change Measurable (Function.uncurry (stationaryHeatHeight η d N ξ) ∘ fun ω => (t, ω))
    exact hm.comp (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ ω ∂P, IsPeriodic l (L ω) ∧ cellMean l (L ω) = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) (L ω : Plane → ℝ) :=
    height_regular_ae hξ η hd hd₁ hl hlt hN t
  have hsm : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (L ω : Plane → ℝ) :=
    he.mono (fun _ h => h.2.2)
  have hn : AEMeasurable (fun ω => spatialCnNorm j (L ω)) P :=
    aemeasurable_spatialCnNorm hL hsm j
  have hb : ∀ᵐ ω ∂P, spatialCnNorm j (L ω) ≤ ‖G ω‖ₑ :=
    height_ae_bound hξ η hd hd₁ hl hlt hN j t G hGa
  exact eLpNorm_le_enorm_of_ae (F := fun ω => spatialCnNorm j (L ω)) hn G hb

private theorem height_Lp_le_weighted {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hN : 0 < N) (j : ℕ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hq' : q ≠ ⊤) (t : ℝ) :
    eLpNorm (fun ω => spatialCnNorm j (stationaryHeatHeight η d N ξ t ω)) q P ≤
      ∑' m, ENNReal.ofReal ((1 + ‖angularFrequency l m‖) ^ j) *
        eLpNorm (modeNoise η d (lt_of_lt_of_le zero_lt_one hl) hlt hN ξ m t) q P := by
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let Z (m : Fin 2 → ℤ) := modeNoise η d hl₀ hlt hN ξ m t
  let w (m : Fin 2 → ℤ) := (1 + ‖angularFrequency l m‖) ^ j
  have hw (m : Fin 2 → ℤ) : 0 ≤ w m := by dsimp only [w]; positivity
  let U (m : Fin 2 → ℤ) (ω : Ω) := w m * ‖Z m ω‖
  have hU (m : Fin 2 → ℤ) : MemLp (U m) q P :=
    (memLp_modeNoise hξ η d hl₀ hlt hN hq hq' m t).norm.const_mul _
  have hnorm (m : Fin 2 → ℤ) : eLpNorm (U m) q P = ENNReal.ofReal (w m) * eLpNorm (Z m) q P := by
    change eLpNorm (w m • (fun ω => ‖Z m ω‖)) q P = _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hw m)]
    congr 1
    have hm := (measurable_modeNoise hξ η d hl₀ hlt hN m t)
    exact eLpNorm_congr_norm_ae hm.norm.aestronglyMeasurable hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => Real.norm_of_nonneg (norm_nonneg _))
  have hfin : (∑' m, eLpNorm (U m) q P) ≠ ⊤ := by
    simp only [hnorm]
    exact (weighted_modeNoise_norm hξ η hd hl₀ hlt hN hq hq' j t).2.ne
  obtain ⟨G, hG, hGa⟩ := enorm_tsum_version hq U hU hfin
  have hqnorm := height_Lp_of_ae_series hξ η hd hd₁ hl hlt hN j t G hGa
  exact hqnorm.trans (by simpa only [hnorm] using hG)

public theorem height_moments (η : Mollifier) {d N : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hN : 0 < N) (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P → ∀ t,
      eLpNorm (fun ω => spatialCnNorm j (stationaryHeatHeight η d N ξ t ω))
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal C := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  let J := eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1)
  have hJ : J < ⊤ := (memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top).eLpNorm_lt_top
  let K := ENNReal.ofReal (2 * gain l N * ∑' m, (1 + ‖angularFrequency l m‖) ^ j *
    |cutoffCoefficient η d l m|) * J
  have hK : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ
  refine ⟨K.toReal + 1, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ t
  have hm := height_Lp_le_weighted hξ η hd hd₁ hl hlt hN j hq ENNReal.ofReal_ne_top t
  have hw := (weighted_modeNoise_norm hξ η hd (lt_of_lt_of_le zero_lt_one hl) hlt hN
    hq ENNReal.ofReal_ne_top j t).1
  refine hm.trans (hw.trans ?_)
  change K ≤ ENNReal.ofReal (K.toReal + 1)
  calc
    K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end KPZ.Foundations.LinearField
