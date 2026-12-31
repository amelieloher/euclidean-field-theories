module

public import KPZ.Defs.Observations
import KPZ.Proofs.Sec06.Analysis.HeatRatio
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.RemovalRatio.Periodized
import KPZ.Proofs.Sec05.Gauss.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sanity

/-! The narrow heat ratios of Steps 1 and 4 of the proof of Lemma 6.10. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

open Foundations

/-- Ratio of the readout kernel with variance (s) at (z) to the unit kernel
at the common centre. The plane corresponds to period infinity. -/
@[expose] public noncomputable def heatTest (l : ℝ≥0∞) (s : ℝ) (z x : Plane) : ℝ :=
  periodize l (heatKernel s) (x - z) / periodize l (heatKernel 1) x

public theorem heatTest_measurable (l : ℝ≥0∞) :
    Measurable (fun p : ℝ × Plane × Plane => heatTest l p.1 p.2.1 p.2.2) := by
  exact ((Killing.measurable_periodized_heat l).comp
    (measurable_fst.prodMk (measurable_snd.snd.sub measurable_snd.fst))).div
    ((Killing.measurable_periodized_heat l).comp (measurable_const.prodMk measurable_snd.snd))

public theorem heatTest_periodic (l : ℝ≥0∞) (s : ℝ) (z : Plane) :
    IsPeriodic l (heatTest l s z) := by
  intro b hb x
  unfold heatTest
  rw [add_sub_right_comm, WeightAux.periodize_add_lattice l _ _ hb,
    WeightAux.periodize_add_lattice l _ _ hb]

public theorem heatTest_nonneg (l : ℝ≥0∞) {s : ℝ} (hs : 0 < s) (z x : Plane) :
    0 ≤ heatTest l s z x :=
  div_nonneg (tsum_nonneg fun _ => (HeightHeat.kernel_pos hs _).le)
    (tsum_nonneg fun _ => (HeightHeat.kernel_pos one_pos _).le)

public theorem plane_heatTest_le {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    {z : Plane} (hz : ‖z‖ ≤ 1) (x : Plane) :
    heatTest ⊤ s z x ≤ Real.exp 1 / s := by
  have ht := norm_add_le (x - z) z
  rw [sub_add_cancel] at ht
  have hn := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hd : ‖x‖ ^ 2 / 2 ≤ ‖x - z‖ ^ 2 + ‖z‖ ^ 2 := by
    nlinarith only [hn, sq_nonneg (‖x - z‖ - ‖z‖)]
  have he : ‖x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 / (2 * s) :=
    (le_div_iff₀ (by positivity)).mpr (by
      nlinarith only [mul_nonneg (sq_nonneg ‖x - z‖) (show 0 ≤ 1 - 2 * s by linarith)])
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have harg : -‖x - z‖ ^ 2 / (2 * s) - -‖x‖ ^ 2 / (2 * 1) ≤ 1 := by
    rw [neg_div, neg_div, mul_one]
    norm_num only [one_pow] at hz'
    linarith only [hd, he, hz']
  rw [heatTest, periodize_top, periodize_top, heatKernel, heatKernel, mul_div_mul_comm, ← Real.exp_sub]
  have hc : (2 * Real.pi * s)⁻¹ / (2 * Real.pi * 1)⁻¹ = s⁻¹ := by
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [hc, show Real.exp 1 / s = s⁻¹ * Real.exp 1 by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (inv_nonneg.mpr hs.le)

public theorem heatTest_comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
    ∀ z : Plane, ‖z‖ ≤ 1 →
    (∀ x, heatTest l s z x ≤ Real.exp 1 / s) ∧
    ∀ x, ‖x‖ ≤ l.toReal / 4 →
      |heatTest l s z x - heatTest ⊤ s z x| ≤
        C * (Real.exp 1 / s) * Real.exp (-c * l.toReal ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := periodisedHeatRatio_partComparison
  refine ⟨c, C, hc, hC, ?_⟩
  intro l hl hlt s hs hs' z hz
  let f := heatTest ⊤ s z
  have hm : Measurable f :=
    (heatTest_measurable ⊤).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hb (x : Plane) : |f x| ≤ Real.exp 1 / s := by
    rw [abs_of_nonneg (heatTest_nonneg ⊤ hs z x)]
    exact plane_heatTest_le hs hs' hz x
  have hcancel (x : Plane) : heatKernel 1 x * f x = heatKernel s (x - z) := by
    rw [show f x = heatTest ⊤ s z x from rfl, heatTest, periodize_top, periodize_top,
      mul_div_cancel₀ _ (HeightHeat.kernel_pos one_pos x).ne']
  have he (x : Plane) : periodize l (fun y => heatKernel 1 y * f y) x /
      periodize l (heatKernel 1) x = heatTest l s z x := by
    rw [funext hcancel, heatTest, periodize, periodize]
    congr 1
    exact tsum_congr fun b => by rw [sub_right_comm]
  obtain ⟨hm₀, hm₁⟩ := h l hl hlt 1 ⟨le_rfl, by norm_num⟩ _ (by positivity) f hm hb
  simp only [he] at hm₀ hm₁
  exact ⟨fun x => (le_abs_self _).trans (hm₀ x), hm₁⟩

private theorem lintegral_periodized_heat {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (z : Plane) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) (hper : ∀ b ∈ lattice l, ∀ x, g (x + b) = g x) :
    (∫⁻ x, ENNReal.ofReal (heatKernel s (z - x)) * g x) =
      ∫⁻ x in cell l, ENNReal.ofReal (periodize l (heatKernel s) (x - z)) * g x := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  let f (x : Plane) := ENNReal.ofReal (heatKernel s (x - z))
  have hf : Measurable f := by unfold f heatKernel; fun_prop
  have e := Removal.ratio_lintegral_periodized_mul hl hf hg (fun x b => hper b b.property x)
  have he (x : Plane) :
      ENNReal.ofReal (periodize l (heatKernel s) (x - z)) =
        ∑' b : lattice l, f (x + b) := by
    rw [moments_periodizeENN_ofReal l (fun y => (HeightHeat.kernel_pos hs y).le)
      (freeHeat_summable hL.ne' hs (x - z)), moments_periodizeENN]
    exact tsum_congr fun b => by dsimp only [f]; rw [add_sub_right_comm]
  simp_rw [he, e]
  apply lintegral_congr
  intro x
  congr 1
  unfold f heatKernel
  rw [norm_sub_rev]

private theorem heatTest_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (z : Plane) {g : Plane → ℝ}
    (hg : Measurable g) (hgn : ∀ x, 0 ≤ g x) (hper : IsPeriodic l g)
    (hi : Integrable (fun x => heatKernel s (z - x) * g x)) :
    (∫ x, heatKernel 1 (-x) * (heatTest l s z x * g x)) =
      ∫ x, heatKernel s (z - x) * g x := by
  have hn := ENNReal.toReal_pos hl.ne' hlt.ne
  let F (x : Plane) := heatKernel 1 (-x) * (heatTest l s z x * g x)
  let G (x : Plane) := heatKernel s (z - x) * g x
  have hf : Measurable F := by
    apply Measurable.mul
    · unfold heatKernel
      fun_prop
    · exact ((heatTest_measurable l).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hg
  have hFn (x : Plane) : 0 ≤ F x :=
    mul_nonneg (HeightHeat.kernel_pos one_pos _).le (mul_nonneg (heatTest_nonneg l hs z x) (hgn x))
  have hGn (x : Plane) : 0 ≤ G x := mul_nonneg (HeightHeat.kernel_pos hs _).le (hgn x)
  have hL : ∫⁻ x, ENNReal.ofReal (F x) = ∫⁻ x, ENNReal.ofReal (G x) := calc
    _ = ∫⁻ x in cell l, ENNReal.ofReal (periodize l (heatKernel 1) x) *
        ENNReal.ofReal (heatTest l s z x * g x) := by
      simp only [F, ENNReal.ofReal_mul (HeightHeat.kernel_pos one_pos _).le]
      have h := lintegral_periodized_heat hl hlt one_pos (0 : Plane)
        (g := fun x => ENNReal.ofReal (heatTest l s z x * g x))
        ((((heatTest_measurable l).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hg).ennreal_ofReal)
        (fun b hb x => by rw [heatTest_periodic l s z b hb x, hper b hb x])
      simpa only [zero_sub, sub_zero] using h
    _ = ∫⁻ x in cell l, ENNReal.ofReal (periodize l (heatKernel s) (x - z)) *
          ENNReal.ofReal (g x) := by
      apply lintegral_congr
      intro x
      have h₁ : 0 ≤ periodize l (heatKernel 1) x :=
        tsum_nonneg fun _ => (HeightHeat.kernel_pos one_pos _).le
      have h₂ : 0 ≤ periodize l (heatKernel s) (x - z) :=
        tsum_nonneg fun _ => (HeightHeat.kernel_pos hs _).le
      rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, ← mul_assoc,
        heatTest, mul_div_cancel₀ _ (freeHeat_periodized_pos hn.ne' one_pos x).ne']
    _ = _ := by
      rw [← lintegral_periodized_heat hl hlt hs z hg.ennreal_ofReal
        (fun b hb x => by rw [hper b hb x])]
      simp only [G, ENNReal.ofReal_mul (HeightHeat.kernel_pos hs _).le]
  have hFi : Integrable F := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hFn), hL]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hGn)).mp hi.hasFiniteIntegral
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hFn) (integral_nonneg hGn)).mp
    (by rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hFn),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hGn), hL])

/-- The periodic readout test has mean one under the free future position law. -/
public theorem heatTest_free_mean {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (z : Plane) (T : ℝ) {i : Fin 4} (hi : i ≠ 0) :
    ∫ x, heatTest l s z x ∂observationFreeLaw T i = 1 := by
  have hm : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel 1 x)) := by
    unfold heatKernel
    fun_prop
  rw [observationFreeLaw, ite_eq_right hi,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (x : Plane) : (ENNReal.ofReal (heatKernel 1 x)).toReal • heatTest l s z x =
      heatKernel 1 (-x) * (heatTest l s z x * 1) := by
    rw [ENNReal.toReal_ofReal (HeightHeat.kernel_pos one_pos x).le, smul_eq_mul, mul_one]
    rw [heatKernel, heatKernel, norm_neg]
  simp_rw [he]
  rw [heatTest_integral hl hlt hs z (g := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (fun _ _ _ => rfl) (by simpa only [mul_one] using HeightHeat.kernel_integrable hs z)]
  simp only [mul_one, HeightHeat.kernel_mass hs z]

/-- Test the unit maximiser to recover the two-centre smoothed readout. -/
public theorem smoothedHeight_eq_log_heatTest {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (z : Plane) (h : Height) (hh : IsPeriodic l h) :
    smoothedHeight s h z =
      smoothedHeight 1 h 0 + Real.log (∫ x, heatTest l s z x ∂maximiser 1 h 0) := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hupper (x : Plane) : h x ≤ C := (le_abs_self _).trans (hC x)
  let A := smoothedHeight 1 h 0
  let g (x : Plane) := Real.exp (h x - A)
  have hgm : Measurable g := (h.continuous.measurable.sub_const A).exp
  have hgi := HeightHeat.average_integrable hs (h.continuous.measurable.sub_const A)
    (fun x => sub_le_sub_right (hupper x) A) z
  have hgd : Measurable (fun x => ENNReal.ofReal (heatKernel 1 (0 - x) * g x)) := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ hgm)
    unfold heatKernel
    fun_prop
  have he : (∫ x, heatTest l s z x ∂maximiser 1 h 0) =
      (∫ x, heatKernel s (z - x) * Real.exp (h x)) / Real.exp A := by
    change (∫ x, heatTest l s z x
      ∂volume.withDensity (fun x => ENNReal.ofReal (heatKernel 1 (0 - x) * g x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hgd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hpos (x : Plane) : 0 ≤ heatKernel 1 (0 - x) * g x :=
      mul_nonneg (HeightHeat.kernel_pos one_pos _).le (Real.exp_pos _).le
    simp_rw [ENNReal.toReal_ofReal (hpos _), smul_eq_mul, zero_sub, mul_assoc,
      mul_comm (g _) (heatTest l s z _)]
    rw [heatTest_integral hl hlt hs z hgm (fun _ => (Real.exp_pos _).le)
      (fun b hb x => by dsimp only [g]; rw [hh b hb x]) hgi, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [g]; rw [Real.exp_sub, mul_div_assoc])
  rw [he, Real.log_div (HeightHeat.average_pos hs h.continuous.measurable hupper z).ne'
    (Real.exp_pos A).ne', Real.log_exp]
  change _ = A + (smoothedHeight s h z - A)
  ring

/-- At side lengths below the scaling branch, the unit heat kernel is
uniformly bounded above and away from zero. -/
public theorem heatTest_small_period_bound :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → l.toReal ≤ 2 →
      ∀ z x : Plane, heatTest l 1 z x ≤ U := by
  obtain ⟨M, hM, hupper⟩ := gauss_periodized_heat_bound (s := 4) (by norm_num)
  let m := (2 * Real.pi)⁻¹ * Real.exp (-2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hnon : 0 ≤ 4 * M / m := by positivity
  refine ⟨1 + 4 * M / m, le_add_of_nonneg_right hnon, ?_⟩
  intro l hl hlt hl₂ z x
  have hl₀ := zero_lt_one.trans_le hl
  have hL := ENNReal.toReal_pos hl₀.ne' hlt.ne
  have h₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * l := by
    simpa only [one_mul, ENNReal.ofReal_ofNat, mul_comm l] using
      mul_le_mul_left hl (ENNReal.ofReal 2)
  have hnum (y : Plane) : periodize l (heatKernel 1) y ≤ 4 * M := by
    let e := gaussLatticeDilation l (by norm_num : (0 : ℝ) < 2)
    have hscale (w : Plane) :
        heatKernel 1 w = 4 * heatKernel 4 ((2 : ℝ) • w) := by
      unfold heatKernel
      rw [norm_smul, Real.norm_ofNat, show -((2 : ℝ) * ‖w‖) ^ 2 / (2 * 4) =
        -‖w‖ ^ 2 / (2 * 1) by ring, ← mul_assoc]
      congr 1
      ring
    have he (b : lattice l) :
        heatKernel 1 (y - b) = 4 * heatKernel 4 ((2 : ℝ) • y - (e b : Plane)) := by
      change _ = 4 * heatKernel 4 ((2 : ℝ) • y - (2 : ℝ) • (b : Plane))
      rw [← smul_sub, ← hscale]
    unfold periodize
    simp_rw [he]
    rw [tsum_mul_left, e.tsum_eq (fun b => heatKernel 4 ((2 : ℝ) • y - b))]
    exact mul_le_mul_of_nonneg_left (hupper _ h₂ _).2 (by norm_num)
  have hden : m ≤ periodize l (heatKernel 1) x := by
    rw [← WeightAux.periodize_add_lattice l _ x (WeightAux.torusRep_sub_mem l x),
      add_sub_cancel]
    let b : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
    refine le_trans ?_ ((freeHeat_summable hL.ne' one_pos (torusRep l x)).le_tsum b
      (fun a _ => (HeightHeat.kernel_pos one_pos _).le))
    have hnorm := (Tools.norm_torusRep_le hl₀ hlt x).trans hl₂
    change m ≤ heatKernel 1 (torusRep l x - 0)
    rw [sub_zero, heatKernel, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  have hb : heatTest l 1 z x ≤ 4 * M / m :=
    div_le_div₀ (mul_nonneg (by norm_num) hM) (hnum (x - z)) hm hden
  exact hb.trans (le_add_of_nonneg_left zero_le_one)

end KPZ.CovarianceExpansion
