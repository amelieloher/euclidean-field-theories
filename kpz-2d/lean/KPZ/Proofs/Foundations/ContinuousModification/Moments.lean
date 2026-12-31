module

public import KPZ.Statements.Foundations.LimitExtraction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convergence of the first two moments

Capped power tests transfer the moment bound to the limit. A tail estimate
then gives convergence for the identity and square tests in the proof of Proposition 11.3.
-/

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.Foundations

private noncomputable def boundedTest (f : ℝ → ℝ) (hf : Continuous f) (A : ℝ)
    (hA : ∀ x, |f x| ≤ A) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (A + A) fun x y => by
    change dist (f x) (f y) ≤ A + A
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hA x) (hA y))

private theorem cappedMomentBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {p C : ℝ}
    (hp : 0 ≤ p)
    (h : ∀ n : ℕ, (∫ ω, min (n : ℝ) (|Z ω| ^ p) ∂μ) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ) ≤ ENNReal.ofReal C := by
  let f (n : ℕ) (ω : Ω) := min (n : ℝ) (|Z ω| ^ p)
  have hc : Continuous (fun x : ℝ => |x| ^ p) :=
    (Real.continuous_rpow_const hp).comp continuous_abs
  have hm (n : ℕ) : AEMeasurable (f n) μ :=
    aemeasurable_const.min (hc.measurable.comp_aemeasurable hZ)
  have hnn (n : ℕ) (ω : Ω) : 0 ≤ f n ω :=
    le_min (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hi (n : ℕ) : Integrable (f n) μ :=
    (integrable_const (n : ℝ)).mono' (hm n).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hnn n ω)]
        exact min_le_left _ _)
  have hs (ω : Ω) : ENNReal.ofReal (|Z ω| ^ p) = ⨆ n, ENNReal.ofReal (f n ω) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (|Z ω| ^ p)
    exact le_iSup_of_le n (by rw [show f n ω = |Z ω| ^ p from min_eq_right hn])
  simp_rw [hs]
  rw [lintegral_iSup' (fun n => (hm n).ennreal_ofReal)
    (Eventually.of_forall fun ω n m hnm =>
      ENNReal.ofReal_le_ofReal (min_le_min_right (|Z ω| ^ p) (Nat.cast_le.mpr hnm)))]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hnn n))]
  exact ENNReal.ofReal_le_ofReal (h n)

private theorem powerIntegrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {p C : ℝ} (hp : 0 ≤ p)
    (h : (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable (fun ω => |Z ω| ^ p) μ := by
  have hc : Continuous (fun x : ℝ => |x| ^ p) :=
    (Real.continuous_rpow_const hp).comp continuous_abs
  exact (lintegral_ofReal_ne_top_iff_integrable
    (hc.measurable.comp_aemeasurable hZ).aestronglyMeasurable
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)).1
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne

private theorem squareMemLp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {p : ℝ} (hp : 2 ≤ p)
    (h : Integrable (fun ω => |Z ω| ^ p) μ) : MemLp Z 2 μ := by
  have hi := integrable_norm_rpow_of_le hZ.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith : 0 ≤ p) hp (by simpa only [Real.norm_eq_abs] using h)
  exact (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2
    (by simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hi)

private noncomputable def clip (A x : ℝ) : ℝ := max (-A) (min A x)

private theorem abs_clip_le {A : ℝ} (hA : 0 ≤ A) (x : ℝ) : |clip A x| ≤ A :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq_of_abs_le {A x : ℝ} (h : |x| ≤ A) : clip A x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  simp only [clip, min_eq_right h₂, max_eq_right h₁]

private theorem clip_error_le_abs {A : ℝ} (hA : 0 ≤ A) (x : ℝ) :
    |x - clip A x| ≤ |x| := by
  by_cases hu : A < x
  · have hx : 0 ≤ x := hA.trans hu.le
    rw [clip, min_eq_left hu.le, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.2 hu.le),
      abs_of_nonneg hx]
    exact sub_le_self _ hA
  · by_cases hl : x < -A
    · have hx : x ≤ 0 := by linarith
      rw [clip, min_eq_right (le_of_not_gt hu), max_eq_left hl.le,
        abs_of_nonpos (sub_nonpos.2 hl.le), abs_of_nonpos hx]
      linarith
    · rw [clip_eq_of_abs_le (abs_le.2 ⟨le_of_not_gt hl, le_of_not_gt hu⟩), sub_self, abs_zero]
      exact abs_nonneg _

private theorem clip_error {p R : ℝ} (hp : 2 < p) (hR : 1 ≤ R)
    {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ max 1 (|x| ^ 2)) (x : ℝ) :
    |f x - clip (R ^ 2) (f x)| ≤ R ^ (2 - p) * |x| ^ p := by
  by_cases hx : |x| ≤ R
  · have hb : |f x| ≤ R ^ 2 := (hf x).trans
      (max_le (by nlinarith) (pow_le_pow_left₀ (abs_nonneg _) hx 2))
    rw [clip_eq_of_abs_le hb, sub_self, abs_zero]
    have hR₀ : 0 ≤ R := by linarith
    positivity
  · have hRx : R ≤ |x| := (lt_of_not_ge hx).le
    have hx₀ : 0 < |x| := by linarith
    have hb : 1 ≤ |x| ^ 2 := by nlinarith
    calc
      |f x - clip (R ^ 2) (f x)| ≤ |f x| := clip_error_le_abs (sq_nonneg _) _
      _ ≤ |x| ^ 2 := (hf x).trans_eq (max_eq_right hb)
      _ = |x| ^ (2 - p) * |x| ^ p := by rw [← Real.rpow_add hx₀]; ring_nf; rw [Real.rpow_two]
      _ ≤ R ^ (2 - p) * |x| ^ p :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith) hRx (by linarith))
          (Real.rpow_nonneg hx₀.le _)

private theorem clip_integral_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    {p C R : ℝ} (hp : 2 < p) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (h : (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ) ≤ ENNReal.ofReal C)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ max 1 (|x| ^ 2)) :
    dist (∫ ω, f (Z ω) ∂μ) (∫ ω, clip (R ^ 2) (f (Z ω)) ∂μ) ≤ R ^ (2 - p) * C := by
  have hpi := powerIntegrable hZ (by linarith) h
  have hsi := ((squareMemLp hZ hp.le hpi).integrable_sq)
  have hfi : Integrable (fun ω => f (Z ω)) μ :=
    ((integrable_const (1 : ℝ)).add hsi).mono'
      (hf.measurable.comp_aemeasurable hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        refine (hb (Z ω)).trans (max_le ?_ ?_)
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [sq_abs]
          exact le_add_of_nonneg_left zero_le_one)
  have hclip : Continuous (fun x => clip (R ^ 2) (f x)) :=
    continuous_const.max (continuous_const.min hf)
  have hci : Integrable (fun ω => clip (R ^ 2) (f (Z ω))) μ :=
    (integrable_const (R ^ 2)).mono' (hclip.measurable.comp_aemeasurable hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω => abs_clip_le (sq_nonneg _) (f (Z ω)))
  have hpC : (∫ ω, |Z ω| ^ p ∂μ) ≤ C := by
    rwa [← ofReal_integral_eq_lintegral_ofReal hpi
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_le_ofReal_iff hC] at h
  rw [Real.dist_eq, ← integral_sub hfi hci, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, f (Z ω) - clip (R ^ 2) (f (Z ω)) ∂μ‖
      ≤ ∫ ω, ‖f (Z ω) - clip (R ^ 2) (f (Z ω))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, R ^ (2 - p) * |Z ω| ^ p ∂μ :=
      integral_mono (hfi.sub hci).norm (hpi.const_mul _)
        (fun ω => clip_error hp hR hb (Z ω))
    _ ≤ R ^ (2 - p) * C := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hpC (Real.rpow_nonneg (by linarith) _)

/-- Convergence in law with a higher moment bound yields convergence of both moments. -/
public theorem firstTwoMomentsConverge : FirstTwoMomentsConverge.Stmt := by
  intro p C hp hC Ω _ P _ Ω' _ Q _ X Y hdist hbound
  have hp₀ : 0 ≤ p := by linarith
  have htests := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hdist.forall_aemeasurable hdist.aemeasurable_limit).1 hdist
  have hlim : (∫⁻ ω, ENNReal.ofReal (|Y ω| ^ p) ∂Q) ≤ ENNReal.ofReal C := by
    apply cappedMomentBound Q hdist.aemeasurable_limit hp₀
    intro m
    let f (x : ℝ) := min (m : ℝ) (|x| ^ p)
    have hnn (x : ℝ) : 0 ≤ f x := le_min (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hf : Continuous f :=
      continuous_const.min ((Real.continuous_rpow_const hp₀).comp continuous_abs)
    let g := boundedTest f hf (m : ℝ) fun x => (abs_of_nonneg (hnn x)).trans_le (min_le_left _ _)
    have ht : Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ ω, f (Y ω) ∂Q)) := htests g
    apply le_of_tendsto ht
    filter_upwards [hbound] with n hn
    have hi : Integrable (fun ω => f (X n ω)) (P n) :=
      (integrable_const (m : ℝ)).mono'
        (hf.measurable.comp_aemeasurable (hdist.forall_aemeasurable n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => (Real.norm_of_nonneg (hnn _)).trans_le (min_le_left _ _))
    apply (ENNReal.ofReal_le_ofReal_iff hC).1
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => hnn (X n ω))]
    exact (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_right (m : ℝ) (|X n ω| ^ p))).trans hn
  have hconv {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ max 1 (|x| ^ 2)) :
      Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hrate : Tendsto (fun R : ℝ => R ^ (2 - p) * C) atTop (𝓝 0) := by
      simpa only [neg_sub, zero_mul] using
        (tendsto_rpow_neg_atTop (sub_pos.2 hp)).mul_const C
    obtain ⟨R, hR, herror⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (hrate.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
    let g := boundedTest (fun x => clip (R ^ 2) (f x))
      (continuous_const.max (continuous_const.min hf)) (R ^ 2) fun x => abs_clip_le (sq_nonneg _) (f x)
    have ht : ∀ᶠ n in atTop,
        dist (∫ ω, clip (R ^ 2) (f (X n ω)) ∂P n) (∫ ω, clip (R ^ 2) (f (Y ω)) ∂Q) < ε / 3 :=
      Metric.tendsto_nhds.1 (htests g) (ε / 3) (by positivity)
    have hY := clip_integral_error hdist.aemeasurable_limit hp hC hR hlim hf hb
    filter_upwards [hbound, ht] with n hn hnt
    have hX := clip_integral_error (hdist.forall_aemeasurable n) hp hC hR hn hf hb
    have htri := dist_triangle4 (∫ ω, f (X n ω) ∂P n) (∫ ω, clip (R ^ 2) (f (X n ω)) ∂P n)
      (∫ ω, clip (R ^ 2) (f (Y ω)) ∂Q) (∫ ω, f (Y ω) ∂Q)
    rw [dist_comm (∫ ω, clip (R ^ 2) (f (Y ω)) ∂Q) _] at htri
    change R ^ (2 - p) * C < ε / 3 at herror
    linarith only [htri, hX, hY, hnt, herror]
  refine ⟨squareMemLp hdist.aemeasurable_limit hp.le (powerIntegrable hdist.aemeasurable_limit hp₀ hlim),
    ?_, hconv continuous_id ?_, hconv (f := fun x : ℝ => x ^ 2) (continuous_id.pow 2) ?_⟩
  · filter_upwards [hbound] with n hn
    exact squareMemLp (hdist.forall_aemeasurable n) hp.le
      (powerIntegrable (hdist.forall_aemeasurable n) hp₀ hn)
  · intro x
    by_cases hx : |x| ≤ 1
    · exact hx.trans (le_max_left _ _)
    · exact (show |x| ≤ |x| ^ 2 by nlinarith).trans (le_max_right _ _)
  · intro x
    simpa only [abs_pow] using (le_max_right (1 : ℝ) (|x| ^ 2))

end KPZ.Foundations
