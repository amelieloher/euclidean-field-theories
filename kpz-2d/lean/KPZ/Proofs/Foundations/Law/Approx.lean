module

public import KPZ.Defs.Noise
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# A white noise at a random test function is a limit of values at countably many test functions

Fix a dense sequence `h` of `H = L²(ℝ × 𝕋_l)`. For a measurable map `f : S → H` and a probability
measure `μ` on `S`, let `sel k X` be the least `n` with `‖h n - f X‖ < 2⁻ᵏ`. Since
`E |ξ(h) - ξ(h')|² = ‖h - h'‖²`, for almost every `ω` and `μ`-almost every `X` the values
`ξ(h (sel k X))(ω)` converge to `ξ(f X)(ω)` (Borel–Cantelli through Tonelli). This is the first
step of the proof that the law of a functional of `ξ` that is not a measurable functional of the
whole process (a mass) is determined by the law of `(ξ(h n))ₙ`.
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.Law

variable {l : ℝ≥0∞}

theorem separable (l : ℝ≥0∞) : SeparableSpace (NoiseSpace l) := by
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  change SeparableSpace (Lp ℝ 2 (spaceTimeMeasure l))
  let : SecondCountableTopology (Lp ℝ 2 (spaceTimeMeasure l)) := Lp.SecondCountableTopology
  exact SecondCountableTopology.to_separableSpace

/-- A fixed dense sequence of `H = L²(ℝ × 𝕋_l)`. -/
noncomputable def dense (l : ℝ≥0∞) : ℕ → NoiseSpace l :=
  haveI := separable l
  (exists_dense_seq (NoiseSpace l)).choose

theorem denseRange_dense (l : ℝ≥0∞) : DenseRange (dense l) := by
  unfold dense
  exact (haveI := separable l; exists_dense_seq (NoiseSpace l)).choose_spec

theorem exists_near (y : NoiseSpace l) (k : ℕ) : ∃ n, dist (dense l n) y < (1 / 2 : ℝ) ^ k :=
  (Metric.denseRange_iff.1 (denseRange_dense l) y ((1 / 2 : ℝ) ^ k) (by positivity)).imp
    fun _ hn => by rwa [dist_comm]

open Classical in
/-- The index of the first element of the dense sequence within `2⁻ᵏ` of `f X`. -/
noncomputable def sel {S : Type*} (f : S → NoiseSpace l) (k : ℕ) (X : S) : ℕ :=
  Nat.find (exists_near (f X) k)

theorem dist_sel_lt {S : Type*} (f : S → NoiseSpace l) (k : ℕ) (X : S) :
    dist (dense l (sel f k X)) (f X) < (1 / 2 : ℝ) ^ k := by
  unfold sel
  exact Nat.find_spec (exists_near (f X) k)

theorem measurable_dense (l : ℝ≥0∞) : Measurable (dense l) := measurable_from_nat

theorem measurable_sel {S : Type*} [MeasurableSpace S] {f : S → NoiseSpace l}
    (hf : Measurable f) (k : ℕ) : Measurable (sel f k) := by
  refine measurable_to_countable' fun m => ?_
  have : sel f k ⁻¹' {m} = {X | dist (dense l m) (f X) < (1 / 2 : ℝ) ^ k} ∩
      ⋂ j ∈ Finset.range m, {X | ¬ dist (dense l j) (f X) < (1 / 2 : ℝ) ^ k} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Finset.mem_range, sel]
    exact Nat.find_eq_iff _
  rw [this]
  refine (measurableSet_lt (by fun_prop : Measurable fun X => dist (dense l m) (f X)) measurable_const).inter
    (Finset.measurableSet_biInter _ fun j _ => (measurableSet_lt (by fun_prop : Measurable fun X => dist (dense l j) (f X))
      measurable_const).compl)

theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ} {P : Measure Ω}
    (hξ : IsWhiteNoise l ξ P) {S : Type*} [MeasurableSpace S] {g : S → NoiseSpace l}
    (hg : Measurable g) : Measurable fun p : S × Ω => ξ (g p.1) p.2 :=
  hξ.measurable_uncurry.comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem memLp_two {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ} {P : Measure Ω}
    (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) : MemLp (ξ h) 2 P :=
  (hξ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two

/-- `E |ξ(a) - ξ(b)|² = ‖a - b‖²`. -/
theorem integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (a b : NoiseSpace l) :
    ∫ ω, (ξ a ω - ξ b ω) ^ 2 ∂P = ‖a - b‖ ^ 2 := by
  have hi (x y : NoiseSpace l) : Integrable (fun ω => ξ x ω * ξ y ω) P :=
    (memLp_two hξ x).integrable_mul (memLp_two hξ y)
  have e : (fun ω => (ξ a ω - ξ b ω) ^ 2) =
      fun ω => ξ a ω * ξ a ω - 2 * (ξ a ω * ξ b ω) + ξ b ω * ξ b ω := by
    funext ω; ring
  have h1 : Integrable (fun ω => ξ a ω * ξ a ω - 2 * (ξ a ω * ξ b ω)) P :=
    (hi a a).sub ((hi a b).const_mul 2)
  rw [e, integral_add h1 (hi b b), integral_sub (hi a a) ((hi a b).const_mul 2),
    integral_const_mul, hξ.integral_mul,
    hξ.integral_mul, hξ.integral_mul, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem lintegral_sq_sub {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (a b : NoiseSpace l) :
    ∫⁻ ω, ENNReal.ofReal ((ξ a ω - ξ b ω) ^ 2) ∂P = ENNReal.ofReal (‖a - b‖ ^ 2) := by
  rw [← integral_sq_sub hξ a b, ofReal_integral_eq_lintegral_ofReal]
  · exact ((memLp_two hξ a).sub (memLp_two hξ b)).integrable_sq
  · exact Filter.Eventually.of_forall fun ω => sq_nonneg _

/-- **Almost sure approximation.** For a measurable `f : S → H` and a probability measure `μ`:
almost surely in `ω`, for `μ`-almost every `X`, `ξ(h (sel k X))(ω) → ξ(f X)(ω)`. -/
theorem ae_tendsto_sel {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) {S : Type*}
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {f : S → NoiseSpace l}
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂μ,
      Tendsto (fun k => ξ (dense l (sel f k X)) ω) atTop (nhds (ξ (f X) ω)) := by
  let G : S × Ω → ℝ≥0∞ := fun p => ∑' k, ENNReal.ofReal
    ((ξ (dense l (sel f k p.1)) p.2 - ξ (f p.1) p.2) ^ 2)
  have hG : Measurable G := by
    refine Measurable.tsum fun k => ENNReal.measurable_ofReal.comp ?_
    refine Measurable.pow_const (Measurable.sub ?_ (measurable_eval hξ hf)) 2
    exact measurable_eval hξ ((measurable_dense l).comp (measurable_sel hf k))
  have hX (X : S) : ∫⁻ ω, G (X, ω) ∂P ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    have hm (k : ℕ) : Measurable fun ω => ENNReal.ofReal
        ((ξ (dense l (sel f k X)) ω - ξ (f X) ω) ^ 2) :=
      ENNReal.measurable_ofReal.comp (Measurable.pow_const (Measurable.sub
        (hξ.measurable_uncurry.of_uncurry_left) (hξ.measurable_uncurry.of_uncurry_left)) 2)
    simp only [G]
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [lintegral_sq_sub hξ]
    apply ENNReal.ofReal_le_ofReal
    have h1 := dist_sel_lt f k X
    rw [dist_eq_norm] at h1
    have h2 : (0 : ℝ) ≤ ‖dense l (sel f k X) - f X‖ := norm_nonneg _
    calc ‖dense l (sel f k X) - f X‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) ^ k) * (1 / 2) ^ k := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = _ := mul_one _
  have hC : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ≠ ⊤ := by
    have : (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = fun k => (2⁻¹ : ℝ≥0∞) ^ k := by
      funext k
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [this, ENNReal.tsum_geometric]
    simp
  have h1 : ∫⁻ ω, ∫⁻ X, G (X, ω) ∂μ ∂P ≠ ⊤ := by
    rw [← lintegral_lintegral_swap hG.aemeasurable]
    refine ne_top_of_le_ne_top hC ?_
    calc ∫⁻ X, ∫⁻ ω, G (X, ω) ∂P ∂μ ≤ ∫⁻ _X, ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ∂μ :=
          lintegral_mono hX
      _ = _ := by simp
  filter_upwards [ae_lt_top (hG.lintegral_prod_left') h1] with ω hω
  filter_upwards [ae_lt_top (hG.comp measurable_prodMk_right) hω.ne] with X hX
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hX.ne
  have h2 : Tendsto (fun k => (ξ (dense l (sel f k X)) ω - ξ (f X) ω) ^ 2) atTop (nhds 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
  simpa using (tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h3))

end KPZ.Foundations.Law
