module

public import SigmaModel.Proofs.Prob.BallPoincare.ChartMeasure
public import SigmaModel.Proofs.Prob.BallPoincare.Derivative
public import SigmaModel.Proofs.Prob.BallPoincare.Variance

/-! The product-ball Poincaré estimate of P2:L3933–3937. -/

public section

open MeasureTheory ProbabilityTheory Set Metric SigmaModel.Bg
open scoped ENNReal

namespace SigmaModel
namespace BallPoincare

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def rotationEnergy (f : (I → Amb 3) → ℝ) (x : I → Amb 3) : ℝ :=
  ∑ i, ∑ p : RotPlane 3, |rotDeriv i (planeGenerator p) f x| ^ 2

private theorem rotationEnergy_nonneg (f : (I → Amb 3) → ℝ) (x : I → Amb 3) :
    0 ≤ rotationEnergy f x := by unfold rotationEnergy; positivity

private theorem rotationEnergy_continuousOn (f : (I → Amb 3) → ℝ)
    {K : Set (I → Amb 3)} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ContinuousOn (rotationEnergy f) K := by
  intro x hx
  have hd := (hf x hx).continuousAt_fderiv one_ne_zero
  have he (i : I) (p : RotPlane 3) :
      ContinuousAt (fun y => |rotDeriv i (planeGenerator p) f y| ^ 2) x := by
    unfold rotDeriv
    exact (hd.clm_apply (siteGenerator i (planeGenerator p)).continuous.continuousAt).abs.pow 2
  unfold rotationEnergy
  apply ContinuousAt.continuousWithinAt
  fun_prop

omit [Fintype I] [DecidableEq I] in
private theorem continuous_ambient : Continuous (ambientConfig (ι := I) (n := 3)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

omit [DecidableEq I] in
private theorem cap_ae (q : Config I 3) (r : ℝ) :
    ∀ᵐ v ∂probProductBall q r, ∀ i, dist (v i) (q i) < r := by
  have hs : MeasurableSet {v : Config I 3 | ∀ i, dist (v i) (q i) < r} := by
    rw [show {v : Config I 3 | ∀ i, dist (v i) (q i) < r} =
      ⋂ i, {v : Config I 3 | dist (v i) (q i) < r} by ext v; simp]
    exact MeasurableSet.iInter fun i => measurableSet_lt
      (show Measurable (fun v : Config I 3 => dist (v i) (q i)) by fun_prop)
      measurable_const
  exact (ae_restrict_mem hs).filter_mono (Measure.ae_smul_measure_le _)

omit [DecidableEq I] in
private theorem graph_in_compact (q : Config I 3) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1 / 10) (z : ∀ i, SpinTangent (q i))
    (hz : z ∈ ball 0 r) :
    graph q z ∈ ambientConfig '' {v : Config I 3 | ∀ i, dist (v i) (q i) ≤ 3 * r} := by
  have hz' : ∀ i, ‖z i‖ < r := by
    rw [ball_pi _ hr, mem_univ_pi] at hz
    exact fun i => mem_ball_zero_iff.mp (hz i)
  let s := graphSpin q z fun i => (hz' i).le.trans (by linarith)
  refine ⟨s, ?_, ambient_graphSpin q z _⟩
  intro i
  have h := (graph_chord_bounds (q i) (z i) ((hz' i).le.trans (by linarith))).2
  change ‖graph q z i - (q i : Amb 3)‖ ≤ 3 * r
  exact h.trans (by linarith [hz' i])

private theorem bounded_indicator {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) :
    Measurable (K.indicator f) ∧ ∃ M : ℝ, ∀ x, ‖K.indicator f x‖ ≤ M := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← Set.piecewise_eq_indicator]
    exact hf.measurable_piecewise continuousOn_const hK.isClosed.measurableSet
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
    refine ⟨max M 0, fun x => ?_⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
    · simp [indicator_of_notMem hx]

private theorem chart_pair_bound (q : Config I 3) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1 / 10) (f F H : (I → Amb 3) → ℝ)
    (hF : Measurable F) (hH : Measurable H)
    (hf : ∀ z ∈ ball (0 : ∀ i, SpinTangent (q i)) r, ContDiffAt ℝ 1 f (graph q z))
    (hFeq : ∀ z ∈ ball (0 : ∀ i, SpinTangent (q i)) r, F (graph q z) = f (graph q z))
    (hHeq : ∀ z ∈ ball (0 : ∀ i, SpinTangent (q i)) r,
      H (graph q z) = rotationEnergy f (graph q z)) :
    let ν := normalize ((volume : Measure (∀ i, SpinTangent (q i))).restrict (ball 0 r))
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂ν.map (graph q) ∂ν.map (graph q)) ≤
      ENNReal.ofReal (4 * r ^ 2) * 2 ^ (2 * Fintype.card I) *
        ENNReal.ofReal (4 * Fintype.card I) *
        ∫⁻ x, ENNReal.ofReal (H x) ∂ν.map (graph q) := by
  dsimp only
  let D := ball (0 : ∀ i, SpinTangent (q i)) r
  let ν := normalize ((volume : Measure (∀ i, SpinTangent (q i))).restrict D)
  have hpos : volume D ≠ 0 := (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).ne'
  have hfin : volume D ≠ ∞ := measure_ball_lt_top.ne
  have := isProbabilityMeasure_normalize (ν := (volume : Measure
    (∀ i, SpinTangent (q i))).restrict D) (by simpa using hpos) (by simpa using hfin)
  have hz (z : ∀ i, SpinTangent (q i)) (h : z ∈ D) : ∀ i, ‖z i‖ < r := by
    change z ∈ ball 0 r at h
    rw [ball_pi _ hr, mem_univ_pi] at h
    exact fun i => mem_ball_zero_iff.mp (h i)
  have hs (z : ∀ i, SpinTangent (q i)) (h : z ∈ D) :
      ContDiffAt ℝ 1 (f ∘ graph q) z :=
    (hf z h).comp z (contDiffAt_graph q z (fun i => (hz z h i).trans (by linarith)))
  have hgrad (z : ∀ i, SpinTangent (q i)) (h : z ∈ D) :
      ENNReal.ofReal (‖fderiv ℝ (f ∘ graph q) z‖ ^ 2) ≤
        ENNReal.ofReal (4 * Fintype.card I * H (graph q z)) := by
    rw [hHeq z h]
    exact ENNReal.ofReal_le_ofReal (pullback_derivative_bound q f z
      (fun i => (hz z h i).le.trans (by linarith)) (hf z h))
  have hG : Measurable (fun z =>
      ENNReal.ofReal (4 * Fintype.card I * H (graph q z))) := by
    exact (measurable_const.mul (hH.comp (continuous_graph q).measurable)).ennreal_ofReal
  have h := normalized_convex_pair_le (D := D) measurableSet_ball (convex_ball _ _)
    hpos hfin (f ∘ graph q) hs hG hgrad hr.le
    (fun x hx y hy => (norm_sub_le _ _).trans (by
      have hx' := mem_ball_zero_iff.mp hx
      have hy' := mem_ball_zero_iff.mp hy
      linarith))
  simp only [finrank_tangent_product] at h
  have hae : ∀ᵐ z ∂ν, z ∈ D :=
    (ae_restrict_mem measurableSet_ball).filter_mono (Measure.ae_smul_measure_le _)
  have hpair := pair_lintegral_map (μ := ν) (continuous_graph q).measurable hF
  rw [hpair]
  have heq : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F (graph q x) - F (graph q y)) ^ 2) ∂ν ∂ν) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (graph q x) - f (graph q y)) ^ 2) ∂ν ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hFeq x hx, hFeq y hy]
  rw [heq]
  refine h.trans_eq ?_
  rw [lintegral_map hH.ennreal_ofReal (continuous_graph q).measurable]
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) * Fintype.card I)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

private theorem estimate (N : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 10)
    (hI : Fintype.card I ≤ N) (q : Config I 3) (f : (I → Amb 3) → ℝ)
    (hf : ∀ v : Config I 3, (∀ i, dist (v i) (q i) ≤ 3 * r) →
      ContDiffAt ℝ 1 f (ambientConfig v)) :
    let C := ENNReal.ofReal (4 * r ^ 2) * ((2 : ℝ≥0∞) ^ (3*N)) ^ 2 *
      2 ^ (2*N) * ENNReal.ofReal (4 * (N+1)) * (2 ^ N * 3 ^ (2*N))
    variance (f ∘ ambientConfig) (probProductBall q r) ≤
      C.toReal * ∫ v, rotationEnergy f (ambientConfig v) ∂probProductBall q (3*r) := by
  dsimp only
  classical
  let K := ambientConfig '' {v : Config I 3 | ∀ i, dist (v i) (q i) ≤ 3 * r}
  have hK : IsCompact K := (isCompact_chord q (3*r)).image continuous_ambient
  have hfK (x) (hx : x ∈ K) : ContDiffAt ℝ 1 f x := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact hf v hv
  let F := K.indicator f
  let H := K.indicator (rotationEnergy f)
  obtain ⟨hF, MF, hMF⟩ := bounded_indicator hK
    (fun x hx => (hfK x hx).continuousAt.continuousWithinAt)
  obtain ⟨hH, MH, hMH⟩ := bounded_indicator hK (rotationEnergy_continuousOn f hfK)
  let μ := probProductBall q r
  let largeLaw := probProductBall q (3*r)
  let ν := normalize ((volume : Measure (∀ i, SpinTangent (q i))).restrict (ball 0 r))
  let M := μ.map ambientConfig
  let L := largeLaw.map ambientConfig
  let V := ν.map (graph q)
  have : IsProbabilityMeasure μ := productBall_probability q hr
  have : IsProbabilityMeasure largeLaw := productBall_probability q (by positivity)
  have : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  have hFm : MemLp F 2 M := MemLp.of_bound hF.aestronglyMeasurable MF
    (ae_of_all _ hMF)
  have hlargeLaw : Integrable H L := (MemLp.of_bound (p := 1)
    hH.aestronglyMeasurable MH (ae_of_all _ hMH)).integrable (by norm_num)
  have hFae : F ∘ ambientConfig =ᵐ[μ] f ∘ ambientConfig := by
    filter_upwards [cap_ae q r] with v hv
    have hk : ambientConfig v ∈ K := ⟨v, fun i => (hv i).le.trans (by linarith), rfl⟩
    exact indicator_of_mem hk _
  have hHae : H ∘ ambientConfig =ᵐ[largeLaw] rotationEnergy f ∘ ambientConfig := by
    filter_upwards [cap_ae q (3*r)] with v hv
    have hk : ambientConfig v ∈ K := ⟨v, fun i => (hv i).le, rfl⟩
    exact indicator_of_mem hk _
  have hvar : variance (f ∘ ambientConfig) μ = variance F M := by
    rw [← variance_congr hFae, variance_map hF.aemeasurable
      continuous_ambient.measurable.aemeasurable]
  have hHnon x : 0 ≤ H x := by
    by_cases hx : x ∈ K
    · rw [show H x = rotationEnergy f x from indicator_of_mem hx _]
      exact rotationEnergy_nonneg _ _
    · simp [H, indicator_of_notMem hx]
  have he : (∫⁻ x, ENNReal.ofReal (H x) ∂L) =
      ENNReal.ofReal (∫ v, rotationEnergy f (ambientConfig v) ∂largeLaw) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hlargeLaw (ae_of_all _ hHnon),
      integral_map continuous_ambient.measurable.aemeasurable hH.aestronglyMeasurable]
    congr 1
    exact integral_congr_ae hHae
  have hcomp := normalized_chart_comparison q hr hr'
  dsimp only at hcomp
  have hpair := chart_pair_bound q hr hr' f F H hF hH
    (fun z hz => hfK _ (graph_in_compact q hr hr' z hz))
    (fun z hz => indicator_of_mem (graph_in_compact q hr hr' z hz) _)
    (fun z hz => indicator_of_mem (graph_in_compact q hr hr' z hz) _)
  dsimp only at hpair
  have hE : (∫⁻ x, ENNReal.ofReal (H x) ∂V) ≤
      (2 ^ Fintype.card I * 3 ^ (2 * Fintype.card I)) *
        ∫⁻ x, ENNReal.ofReal (H x) ∂L := by
    have h := lintegral_mono' hcomp.2 (f := fun x => ENNReal.ofReal (H x)) le_rfl
    simpa only [lintegral_smul_measure, smul_eq_mul] using h
  rw [hvar]
  let C : ℝ≥0∞ := ENNReal.ofReal (4 * r ^ 2) * ((2 : ℝ≥0∞) ^ (3*N)) ^ 2 *
    2 ^ (2*N) * ENNReal.ofReal (4 * (N+1)) * (2 ^ N * 3 ^ (2*N))
  change variance F M ≤ C.toReal * ∫ v, rotationEnergy f (ambientConfig v) ∂largeLaw
  have hnon : 0 ≤ ∫ v, rotationEnergy f (ambientConfig v) ∂largeLaw :=
    integral_nonneg fun _ => rotationEnergy_nonneg _ _
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hnon)).mp
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by
    dsimp [C]; finiteness), ← he]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂M ∂M :=
      variance_le_pair_lintegral hFm
    _ ≤ ((2 : ℝ≥0∞) ^ (3 * Fintype.card I)) ^ 2 *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂V ∂V :=
      pair_lintegral_mono hcomp.1 (by finiteness) F
    _ ≤ ((2 : ℝ≥0∞) ^ (3 * Fintype.card I)) ^ 2 *
        (ENNReal.ofReal (4 * r ^ 2) * 2 ^ (2 * Fintype.card I) *
          ENNReal.ofReal (4 * Fintype.card I) *
          ∫⁻ x, ENNReal.ofReal (H x) ∂V) := mul_le_mul_right hpair _
    _ ≤ _ := by
      dsimp [C]
      calc
        _ ≤ ((2 : ℝ≥0∞) ^ (3 * Fintype.card I)) ^ 2 *
            (ENNReal.ofReal (4 * r ^ 2) * 2 ^ (2 * Fintype.card I) *
              ENNReal.ofReal (4 * Fintype.card I) *
              ((2 ^ Fintype.card I * 3 ^ (2 * Fintype.card I)) *
                ∫⁻ x, ENNReal.ofReal (H x) ∂L)) := by gcongr
        _ ≤ _ := by
          calc
            _ = ENNReal.ofReal (4 * r ^ 2) *
                ((2 : ℝ≥0∞) ^ (3 * Fintype.card I)) ^ 2 *
                2 ^ (2 * Fintype.card I) * ENNReal.ofReal (4 * Fintype.card I) *
                (2 ^ Fintype.card I * 3 ^ (2 * Fintype.card I)) *
                ∫⁻ x, ENNReal.ofReal (H x) ∂L := by ac_rfl
            _ ≤ _ := by
              have h₁ : (2 : ℝ≥0∞) ^ (3 * Fintype.card I) ≤ 2 ^ (3 * N) :=
                pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 3 hI)
              have h₂ : (2 : ℝ≥0∞) ^ (2 * Fintype.card I) ≤ 2 ^ (2 * N) :=
                pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hI)
              have h₃ : (4 : ℝ) * Fintype.card I ≤ 4 * (N + 1) := by
                gcongr
                exact_mod_cast Nat.le_succ_of_le hI
              have h₄ : (2 : ℝ≥0∞) ^ Fintype.card I ≤ 2 ^ N :=
                pow_le_pow_right₀ (by norm_num) hI
              have h₅ : (3 : ℝ≥0∞) ^ (2 * Fintype.card I) ≤ 3 ^ (2 * N) :=
                pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hI)
              gcongr

end

end BallPoincare

theorem ProbProductBallPoincare.proof : ProbProductBallPoincare.Stmt := by
  intro N r hr hr'
  let C : ℝ≥0∞ := ENNReal.ofReal (4 * r ^ 2) * ((2 : ℝ≥0∞) ^ (3*N)) ^ 2 *
    2 ^ (2*N) * ENNReal.ofReal (4 * (N+1)) * (2 ^ N * 3 ^ (2*N))
  refine ⟨C.toReal, ENNReal.toReal_pos (by dsimp [C]; positivity)
    (by dsimp [C]; finiteness), ?_⟩
  intro I _ _ hI q f hf
  exact ⟨BallPoincare.productBall_probability q hr,
    BallPoincare.productBall_probability q (by positivity),
    BallPoincare.estimate N r hr hr' hI q f hf⟩

end SigmaModel
