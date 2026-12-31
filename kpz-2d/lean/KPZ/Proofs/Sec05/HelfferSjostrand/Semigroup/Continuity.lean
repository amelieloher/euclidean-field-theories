module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Fixed
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Continuity of the initial-height derivative

On each fixed direction, the derivative `n_t(h)` of (2.4) and (2.5) is jointly continuous in
`(t, h)`. Its variation in the initial height tends to zero in operator norm locally uniformly
in time.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.Foundations.SemigroupDerivative

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

local notation "E" => PeriodicHeight l

variable (b : Parameters η d v ξ P) (h1 : SmoothStart.Stmt) (h2 : FlowTangent.Stmt)

include b h1 in
/-- A polynomial bound in the supremum norm of the flow from zero gives bounded second moments on
bounded time intervals. -/
private theorem Parameters.uniform_two (T : ℝ) (N : ℕ) (C : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ F : Ω → ℝ, AEStronglyMeasurable F P →
      (∀ᵐ ω ∂P, ‖F ω‖ ≤ C * (1 + ‖state η d v ξ t 0 ω‖) ^ N) →
      eLpNorm F 2 P ≤ B := by
  obtain ⟨M, hM, hm⟩ := b.moment_bound h1 0 (N * 2) T
  let B := ENNReal.ofReal (C ^ 2) * (2 ^ (N * 2) * (1 + M))
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hM⟩))
  refine ⟨B ^ (1 / 2 : ℝ), ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne, ?_⟩
  intro t ht F hf hb
  let X := fun ω => ‖state η d v ξ t 0 ω‖
  have hx : Measurable X := (b.measurable_state ht.1 0).norm
  refine (eLpNorm_two_le hf (G := fun ω => ENNReal.ofReal (C ^ 2) *
    ‖(1 + X ω) ^ (N * 2)‖ₑ) ?_).trans ?_
  · filter_upwards [hb] with ω hw
    have hh := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [mul_pow, ← pow_mul] at hh
    rw [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _),
      Real.enorm_of_nonneg (pow_nonneg (by dsimp [X]; positivity) _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs, sq_abs] using hh)
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    have hp : Measurable (fun ω => ‖(1 + X ω) ^ (N * 2)‖ₑ) :=
      ((measurable_const.add hx).pow_const _).enorm
    rw [lintegral_const_mul _ hp]
    unfold B
    gcongr
    exact (lintegral_polynomial_le hx (fun _ => norm_nonneg _) _).trans (by
      dsimp only [X]
      rw [show (fun ω => ‖‖state η d v ξ t 0 ω‖‖ₑ ^ (N * 2)) =
          (fun ω => ‖state η d v ξ t 0 ω‖ₑ ^ (N * 2)) from
        funext fun ω => congrArg (fun y : ℝ≥0∞ => y ^ (N * 2)) (enorm_norm _)]
      exact mul_le_mul_right (add_le_add_right (hm t ht) 1) _)

include b h1 h2 in
/-- A polynomial bound on the test derivative transfers to the operator norm of the mean. -/
public theorem Parameters.mean_growth {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    (T : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ g : E,
      ‖fderiv ℝ (mean η d v P ξ t f) g‖ ≤ K * (1 + ‖g‖) ^ N := by
  obtain ⟨M, hM, hm⟩ := b.uniform_two h1 T N C
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun t ht g => ?_⟩
  let X := fun ω => C * (1 + ‖state η d v ξ t 0 ω‖) ^ N
  have hi := (b.integrable_state_polynomial h1 ht.1 0 N).const_mul C
  have hL : eLpNorm X 2 P ≤ M := hm t ht X hi.aestronglyMeasurable (ae_of_all _ fun ω => by
    change ‖X ω‖ ≤ X ω
    rw [Real.norm_of_nonneg (by dsimp [X]; positivity)])
  have hX : ∫ ω, X ω ∂P ≤ M.toReal := by
    have he := (enorm_integral_le_lintegral_enorm (μ := P) X).trans
      ((eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable).symm.le.trans
        ((eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)).trans hL))
    exact (le_abs_self _).trans (by
      simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono hM.ne he)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ENNReal.toReal_nonneg (by positivity))
  intro a
  rw [(b.fderiv_mean_apply h1 h2 hf hC hg ht.1 g).2]
  let Z := fun ω => sampleDerivative η d v ξ f t g ω a
  have hz := b.integrable_sample h1 h2 hf hg ht.1 g a
  have hb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ X ω * ((1 + ‖g‖) ^ N * ‖a‖) := by
    filter_upwards [b.ae_sample_norm h2 (f := f) ht.1, b.ae_norm_state_le h2 ht.1] with ω hw hω
    have hh := state_poly_le (norm_nonneg _) (norm_nonneg _) (hω g) (norm_nonneg _) N
    calc
      ‖Z ω‖ ≤ (C * (1 + ‖state η d v ξ t g ω‖) ^ N) * ‖a‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact (hw g).trans (hg _))
      _ ≤ (C * ((1 + ‖state η d v ξ t 0 ω‖) ^ N * (1 + ‖g‖) ^ N)) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (norm_nonneg a)
      _ = _ := by dsimp [X]; ring
  calc
    ‖∫ ω, Z ω ∂P‖ ≤ ∫ ω, ‖Z ω‖ ∂P := norm_integral_le_integral_norm Z
    _ ≤ ∫ ω, X ω * ((1 + ‖g‖) ^ N * ‖a‖) ∂P :=
      integral_mono_ae hz.norm (hi.mul_const _) hb
    _ = (∫ ω, X ω ∂P) * ((1 + ‖g‖) ^ N * ‖a‖) := integral_mul_const _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hX (by positivity)

include b h1 h2 in
/-- The transition derivative inherits the Lipschitz bound of the test. -/
public theorem Parameters.mean_norm_le {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {K : NNReal} (hK : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) (g : E) :
    ‖fderiv ℝ (mean η d v P ξ t f) g‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
  intro a
  rw [(b.fderiv_mean_apply h1 h2 hf hC hg ht g).2]
  have hh : ∀ᵐ ω ∂P, ‖sampleDerivative η d v ξ f t g ω a‖ ≤ (K : ℝ) * ‖a‖ := by
    filter_upwards [b.ae_sample_norm h2 (f := f) ht] with ω hw
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hw g).trans (norm_fderiv_le_of_lipschitz ℝ hK)) (norm_nonneg _))
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hh

private theorem tendsto_of_norm_diff_le {A : Type*} [NormedAddCommGroup A]
    {u w : ℕ → A} {a : A} {e : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ i, ‖u i - w i‖ ≤ e i) :
    Tendsto u atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := he.add (tendsto_iff_norm_sub_tendsto_zero.mp hw)
  rw [zero_add] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
    (norm_sub_le_norm_sub_add_norm_sub (u i) (w i) a).trans
      (add_le_add_left (hb i) _)) h

include b h2 in
private theorem ae_state_moving {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, 0 ≤ r i) (hl : Tendsto r atTop (𝓝 t)) {g : ℕ → E} {z : E}
    (hg : Tendsto g atTop (𝓝 z)) :
    ∀ᵐ ω ∂P, Tendsto (fun i => state η d v ξ (r i) (g i) ω) atTop
      (𝓝 (state η d v ξ t z ω)) := by
  filter_upwards [b.ae_state_seq ht hr hl z, ae_all_iff.mpr fun i => b.ae_contract h2 (hr i)]
    with ω hw hc
  exact tendsto_of_norm_diff_le hw (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    (fun i => hc i z (g i))

include b h2 in
private theorem ae_tangent_moving {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, 0 ≤ r i) (hl : Tendsto r atTop (𝓝 t)) {g : ℕ → E} {z : E}
    (hg : Tendsto g atTop (𝓝 z)) (a : E) :
    ∀ᵐ ω ∂P, Tendsto (fun i => tangent η d v ξ (r i) (g i) ω a) atTop
      (𝓝 (tangent η d v ξ t z ω a)) := by
  filter_upwards [b.ae_tangent_seq h2 ht hr hl z a,
    ae_all_iff.mpr fun i => b.ae_tangent h2 (hr i)] with ω hw hc
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul (2 : ℝ)
  rw [mul_zero] at he
  have he' := he.mul_const ‖a‖
  rw [zero_mul] at he'
  apply tendsto_of_norm_diff_le hw he'
  intro i
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hc i z).2.2 (g i)) (norm_nonneg _))

include b h1 h2 in
private theorem direction_seq {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hpol : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i, 0 ≤ r i) (hl : Tendsto r atTop (𝓝 t))
    {g : ℕ → E} {z : E} (hg : Tendsto g atTop (𝓝 z)) (a : E) :
    Tendsto (fun i => fderiv ℝ (mean η d v P ξ (r i) f) (g i) a) atTop
      (𝓝 (fderiv ℝ (mean η d v P ξ t f) z a)) := by
  simp_rw [(b.fderiv_mean_apply h1 h2 hf hC hpol (hr _) _).2,
    (b.fderiv_mean_apply h1 h2 hf hC hpol ht z).2]
  obtain ⟨T, hT⟩ := (Metric.isBounded_range_of_tendsto r hl).exists_norm_le
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto g hg).exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg (g 0)).trans (hR _ (mem_range_self 0))
  have hrT i : r i ∈ Icc 0 T := ⟨hr i, (le_abs_self _).trans (hT _ (mem_range_self i))⟩
  obtain ⟨M, hM, hm⟩ := b.uniform_two h1 T N (C * (1 + R) ^ N * ‖a‖)
  have heval : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine tendsto_integral_of_two (fun i => b.integrable_sample h1 h2 hf hpol (hr i) (g i) a)
    (b.integrable_sample h1 h2 hf hpol ht z a) ?_ hM ?_
  · filter_upwards [ae_state_moving b h2 ht hr hl hg, ae_tangent_moving b h2 ht hr hl hg a]
      with ω hω hJ
    exact heval.continuousAt.tendsto.comp
      (((contDiff_one_iff_fderiv.mp hf).2.continuousAt.tendsto.comp hω).prodMk_nhds hJ)
  · intro i
    apply hm (r i) (hrT i) _ (b.aestronglyMeasurable_sample h2 hf (hr i) (g i) a)
    filter_upwards [b.ae_sample_norm h2 (f := f) (hr i), b.ae_norm_state_le h2 (hr i)]
      with ω hw hω
    have h := state_poly_le (norm_nonneg _) hR0
      ((hω (g i)).trans (add_le_add_right (hR _ (mem_range_self i)) _)) (norm_nonneg _) N
    calc
      _ ≤ (C * (1 + ‖state η d v ξ (r i) (g i) ω‖) ^ N) * ‖a‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          gcongr
          exact (hw (g i)).trans (hpol _))
      _ ≤ (C * ((1 + ‖state η d v ξ (r i) 0 ω‖) ^ N * (1 + R) ^ N)) * ‖a‖ := by
        gcongr
      _ = _ := by ring

private theorem norm_comp_sub_le (D A : E →L[ℝ] ℝ) (J K : E →L[ℝ] E)
    (hJ : ‖J‖ ≤ 1) (hK : ‖K‖ ≤ 1) {r : ℝ} (hr : ‖J - K‖ ≤ r) :
    ‖D.comp J - A.comp K‖ ≤ ‖D - A‖ + ‖A‖ * min 2 r := by
  have he : D.comp J - A.comp K = (D - A).comp J + A.comp (J - K) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hJ)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (le_min ((norm_sub_le _ _).trans (by linarith only [hJ, hK])) hr) (norm_nonneg _))

include b h1 h2 in
private theorem mixed_seq {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hpol : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i, 0 ≤ r i) (hl : Tendsto r atTop (𝓝 t))
    {g : ℕ → E} {z : E} (hg : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun i => ‖fderiv ℝ (mean η d v P ξ (r i) f) (g i) -
      fderiv ℝ (mean η d v P ξ (r i) f) z‖) atTop (𝓝 0) := by
  let D := fun i (y : E) ω => fderiv ℝ f (state η d v ξ (r i) y ω)
  let e := fun i => min 2 (2 * ‖g i - z‖)
  let B := fun i ω => ‖D i (g i) ω - D i z ω‖ + ‖D i z ω‖ * e i
  have hd := (contDiff_one_iff_fderiv.mp hf).2
  have hD (i) (y : E) : AEStronglyMeasurable (D i y) P := by
    let : SecondCountableTopology E :=
      (closedEmbedding_height b.period_pos b.period_lt_top).isEmbedding.secondCountableTopology
    exact hd.comp_aestronglyMeasurable (b.measurable_state (hr i) y).aestronglyMeasurable
  have hDi (i) (y : E) : Integrable (fun ω => ‖D i y ω‖) P := by
    apply ((b.integrable_state_polynomial h1 (hr i) y N).const_mul C).mono' (hD i y).norm
    exact ae_of_all _ fun ω => (norm_norm _).trans_le (hpol _)
  have hBi (i) : Integrable (B i) P :=
    ((hDi i (g i)).add ((hDi i z).mul_const (1 + e i))).mono'
      (((hD i (g i)).sub (hD i z)).norm.add ((hD i z).norm.mul_const _)) (by
        filter_upwards with ω
        have he : 0 ≤ e i := le_min (by norm_num) (by positivity)
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) he))]
        change B i ω ≤ ‖D i (g i) ω‖ + ‖D i z ω‖ * (1 + e i)
        exact (add_le_add_left (norm_sub_le (D i (g i) ω) (D i z ω)) _).trans_eq (by ring))
  have hBpos (i) (ω) : 0 ≤ B i ω :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_min (by norm_num) (by positivity)))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => B i ω) atTop (𝓝 0) := by
    have hz : Tendsto e atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
      have hh := hc.min ((tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul (2 : ℝ))
      simpa only [mul_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using hh
    filter_upwards [ae_state_moving b h2 ht hr hl hg, b.ae_state_seq ht hr hl z]
      with ω hu hv
    have h₁ := hd.continuousAt.tendsto.comp hu
    have h₂ := hd.continuousAt.tendsto.comp hv
    simpa only [B, D, Function.comp_apply, sub_self, norm_zero, mul_zero, add_zero] using
      (h₁.sub h₂).norm.add (h₂.norm.mul hz)
  obtain ⟨T, hT⟩ := (Metric.isBounded_range_of_tendsto r hl).exists_norm_le
  obtain ⟨R', hR'⟩ := (Metric.isBounded_range_of_tendsto g hg).exists_norm_le
  let R := max R' ‖z‖
  have hR : 0 ≤ R := (norm_nonneg z).trans (le_max_right _ _)
  have hrT i : r i ∈ Icc 0 T := ⟨hr i, (le_abs_self _).trans (hT _ (mem_range_self i))⟩
  obtain ⟨M, hM, hm⟩ := b.uniform_two h1 T N (4 * C * (1 + R) ^ N)
  have hBu : ∀ i, eLpNorm (B i) 2 P ≤ M := by
    intro i
    apply hm (r i) (hrT i) _ (hBi i).aestronglyMeasurable
    filter_upwards [b.ae_norm_state_le h2 (hr i)] with ω hω
    let W := (1 + ‖state η d v ξ (r i) 0 ω‖) ^ N
    have hD' (y : E) (hv : ‖y‖ ≤ R) : ‖D i y ω‖ ≤ C * (W * (1 + R) ^ N) := by
      refine (hpol _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact state_poly_le (norm_nonneg _) hR
        ((hω y).trans (add_le_add_right hv _)) (norm_nonneg _) N
    have hu := hD' (g i) ((hR' _ (mem_range_self i)).trans (le_max_left _ _))
    have hv := hD' z (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left (min_le_left (2 : ℝ) (2 * ‖g i - z‖))
      (norm_nonneg (D i z ω))
    rw [Real.norm_of_nonneg (hBpos i ω)]
    change B i ω ≤ 4 * C * (1 + R) ^ N * W
    calc
      B i ω ≤ ‖D i (g i) ω‖ + ‖D i z ω‖ + ‖D i z ω‖ * 2 :=
        add_le_add (norm_sub_le _ _) hmul
      _ ≤ _ := by linarith only [hu, hv]
  have hmean := tendsto_integral_of_two hBi (integrable_zero Ω ℝ P) hlim hM hBu
  change Tendsto (fun i => ∫ ω, B i ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) at hmean
  rw [integral_zero] at hmean
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ hmean
  intro i
  apply ContinuousLinearMap.opNorm_le_bound _
    (integral_nonneg (hBpos i))
  intro a
  let U := fun ω => sampleDerivative η d v ξ f (r i) (g i) ω a
  let V := fun ω => sampleDerivative η d v ξ f (r i) z ω a
  have hU := b.integrable_sample h1 h2 hf hpol (hr i) (g i) a
  have hV := b.integrable_sample h1 h2 hf hpol (hr i) z a
  have heq : (fderiv ℝ (mean η d v P ξ (r i) f) (g i) -
      fderiv ℝ (mean η d v P ξ (r i) f) z) a = ∫ ω, U ω - V ω ∂P := by
    rw [sub_apply, (b.fderiv_mean_apply h1 h2 hf hC hpol (hr i) (g i)).2,
      (b.fderiv_mean_apply h1 h2 hf hC hpol (hr i) z).2]
    exact (integral_sub hU hV).symm
  rw [heq, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hU.sub hV).norm ((hBi i).mul_const _)
  filter_upwards [b.ae_tangent h2 (hr i)] with ω hw
  change ‖U ω - V ω‖ ≤ B i ω * ‖a‖
  rw [show U ω - V ω = (sampleDerivative η d v ξ f (r i) (g i) ω -
      sampleDerivative η d v ξ f (r i) z ω) a from rfl]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_comp_sub_le _ _ _ _ (hw (g i)).2.1 (hw z).2.1 ((hw z).2.2 (g i))) (norm_nonneg _))

private theorem tendsto_nonnegative_product {A : Type*} [TopologicalSpace A] {F : ℝ × E → A}
    {t : ℝ} (ht : 0 ≤ t) {z : E} {a : A}
    (h : ∀ (r : ℕ → ℝ) (g : ℕ → E), (∀ i, 0 ≤ r i) →
      Tendsto r atTop (𝓝 t) → Tendsto g atTop (𝓝 z) →
      Tendsto (fun i => F (r i, g i)) atTop (𝓝 a)) :
    Tendsto F (𝓝[Ici 0] t ×ˢ 𝓝 z) (𝓝 a) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro q hq
  have hr := tendsto_fst.comp hq
  have hg := tendsto_snd.comp hq
  obtain ⟨hl, hp⟩ := tendsto_nhdsWithin_iff.mp hr
  have hc : Continuous (fun r : ℝ => max 0 r) := continuous_const.max continuous_id
  have hclamp := hc.continuousAt.tendsto.comp hl
  rw [max_eq_right ht] at hclamp
  exact (h (fun i => max 0 (q i).1) (fun i => (q i).2) (fun _ => le_max_left _ _) hclamp hg).congr'
    (hp.mono fun i hi => by
      have hi' : 0 ≤ (q i).1 := hi
      simp only [Function.comp_apply, max_eq_right hi'])

include b h1 h2 in
/-- The change of the derivative in height tends to zero locally uniformly in time. -/
public theorem Parameters.mean_mixed {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hpol : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {t : ℝ} (ht : 0 ≤ t) (z : E) :
    Tendsto (fun q : ℝ × E => ‖fderiv ℝ (mean η d v P ξ q.1 f) q.2 -
      fderiv ℝ (mean η d v P ξ q.1 f) z‖) (𝓝[Ici 0] t ×ˢ 𝓝 z) (𝓝 0) :=
  tendsto_nonnegative_product ht fun _ _ hr hl hg => mixed_seq b h1 h2 hf hC hpol ht hr hl hg

include b h1 h2 in
/-- The derivative evaluated on a direction is jointly continuous in time and height. -/
public theorem Parameters.mean_direction_continuous {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hpol : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    (a : E) :
    ContinuousOn (fun q : ℝ × E => fderiv ℝ (mean η d v P ξ q.1 f) q.2 a)
      (Ici 0 ×ˢ univ) := by
  intro q hq
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ]
  exact tendsto_nonnegative_product hq.1 fun _ _ hr hl hg =>
    direction_seq b h1 h2 hf hC hpol hq.1 hr hl hg a

private theorem continuous_of_mixed {A F : Type*}
    [TopologicalSpace A] [NormedAddCommGroup F] {n : ℝ → A → F} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ z, Tendsto (fun q : ℝ × A => ‖n q.1 q.2 - n q.1 z‖)
      (𝓝[Ici 0] t ×ˢ 𝓝 z) (𝓝 0)) : Continuous (n t) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Tendsto (fun _ : A => t) (𝓝 z) (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall (fun _ => ht)⟩
  have hp : Tendsto (fun y : A => (t, y)) (𝓝 z) (𝓝[Ici 0] t ×ˢ 𝓝 z) :=
    hc.prodMk tendsto_id
  exact (h z).comp hp

include b h1 h2 in
/-- At each time the transition operator is continuously differentiable in the height. -/
public theorem Parameters.mean_contDiff {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hpol : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ N)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 1 (mean η d v P ξ t f) := by
  let u := mean η d v P ξ t f
  let n : ℝ → E → E →L[ℝ] ℝ := fun r => fderiv ℝ (mean η d v P ξ r f)
  have hD : Differentiable ℝ u := fun z => (b.fderiv_mean_apply h1 h2 hf hC hpol ht z).1
  have hC' : Continuous (n t) :=
    continuous_of_mixed (n := n) ht (b.mean_mixed h1 h2 hf hC hpol ht)
  exact (contDiff_one_iff_fderiv (f := u)).mpr ⟨hD, hC'⟩

end KPZ.Foundations.SemigroupDerivative
