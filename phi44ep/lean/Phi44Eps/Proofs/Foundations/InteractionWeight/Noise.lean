module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Phi44Eps.Proofs.Foundations.InteractionWeight.Chaining
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Almost every path of the noise is summable with the weight

The target is `weightedDriverOfNoise` (background for `paper/phi44eps.tex`, line 5703). With `aₙ = (9/10)ⁿ` an increment `d` over an interval of the `n`-th dyadic grid of `[0,T]` is at
most `aₙ + aₙ⁻³ d⁴`. So by chaining the maximum of `|W x|` over `[0,T]` is at most `∑ₙ (aₙ + aₙ⁻³ ∑ d⁴)`, and the expectation of this sum is a finite number `maxBound T` that does not
depend on the site. The weight is summable, so by Tonelli the weighted sum over the sites is almost surely finite. The fourth moment is ported from the formalization of the four-dimensional model,
`Phi44/Proofs/P1/DynExist/Gauss4.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

namespace DynWeight

/-! ### The fourth moment -/

private noncomputable def gaussFour : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 1

private theorem gaussFour_lt_top : gaussFour < ⊤ := by
  have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)).lintegral_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
  simp only [id, Real.norm_eq_abs, pow_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem lintegral_pow_four_gaussian (v : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 v = ENNReal.ofReal ((v : ℝ) ^ 2) * gaussFour := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h1, lintegral_map (by fun_prop) (by fun_prop), gaussFour, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, show (√(v : ℝ)) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]

/-! ### The majorant of the maximum -/

private noncomputable def scale (n : ℕ) : ℝ := (9 / 10) ^ n

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

/-- The bound for the increments of the path `b` on the `n`-th grid of `[0,T]`. -/
private noncomputable def levelBound (T : ℝ≥0) (n : ℕ) (b : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (scale n) + ENNReal.ofReal (scale n ^ 3)⁻¹ *
    ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal ((b ((k + 1) * T / 2 ^ n) - b (k * T / 2 ^ n)) ^ 4)

private noncomputable def maxMajorant (T : ℝ≥0) (b : ℝ≥0 → ℝ) : ℝ≥0∞ := ∑' n, levelBound T n b

private theorem abs_le_scale (d : ℝ) {a : ℝ} (ha : 0 < a) : |d| ≤ a + (a ^ 3)⁻¹ * d ^ 4 := by
  have hd : 0 ≤ (a ^ 3)⁻¹ * d ^ 4 := by positivity
  rcases le_total |d| a with h | h
  · linarith
  · have h1 : a ^ 3 ≤ |d| ^ 3 := pow_le_pow_left₀ ha.le h 3
    have h2 : |d| ≤ (a ^ 3)⁻¹ * d ^ 4 := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), show d ^ 4 = |d| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
      calc |d| * a ^ 3 ≤ |d| * |d| ^ 3 := by gcongr
        _ = |d| ^ 4 := by ring
    linarith

private theorem abs_le_maxMajorant {b : ℝ≥0 → ℝ} (hb0 : b 0 = 0) (hc : Continuous b) {s T : ℝ≥0} (hs : s ≤ T) :
    ENNReal.ofReal |b s| ≤ maxMajorant T b := by
  refine abs_le_tsum hb0 hc (fun n k hk => ?_) hs
  refine (ENNReal.ofReal_le_ofReal (abs_le_scale _ (scale_pos n))).trans ?_
  have ha := scale_pos n
  rw [ENNReal.ofReal_add ha.le (by positivity), ENNReal.ofReal_mul (by positivity), levelBound]
  gcongr
  exact Finset.single_le_sum (f := fun k : ℕ => ENNReal.ofReal ((b ((k + 1) * T / 2 ^ n) - b (k * T / 2 ^ n)) ^ 4))
    (fun _ _ => zero_le) (Finset.mem_range.2 hk)

/-- The expectation of the majorant for a Brownian motion. -/
private noncomputable def maxBound (T : ℝ≥0) : ℝ≥0∞ :=
  ∑' n, (ENNReal.ofReal (scale n) + ENNReal.ofReal ((T : ℝ) ^ 2 * (500 / 729) ^ n) * gaussFour)

private theorem maxBound_lt_top (T : ℝ≥0) : maxBound T < ⊤ := by
  have h1 : Summable scale := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable fun n : ℕ => (T : ℝ) ^ 2 * (500 / 729) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [maxBound, ENNReal.tsum_add, ENNReal.tsum_mul_right]
  exact ENNReal.add_lt_top.2 ⟨h1.tsum_ofReal_lt_top, ENNReal.mul_lt_top h2.tsum_ofReal_lt_top gaussFour_lt_top⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    AEMeasurable (fun ω => ENNReal.ofReal ((B s ω - B t ω) ^ 4)) P :=
  (((hB.aemeasurable s).sub (hB.aemeasurable t)).pow_const 4).ennreal_ofReal

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_levelBound {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) (n : ℕ) :
    AEMeasurable (fun ω => levelBound T n fun t => B t ω) P :=
  ((Finset.aemeasurable_fun_sum _ fun _ _ => aemeasurable_increment hB _ _).const_mul _).const_add _

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_maxMajorant {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) :
    AEMeasurable (fun ω => maxMajorant T fun t => B t ω) P :=
  AEMeasurable.tsum fun n => aemeasurable_levelBound hB T n

omit [IsProbabilityMeasure P] in
private theorem lintegral_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s d : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((B (s + d) ω - B s ω) ^ 4) ∂P = ENNReal.ofReal ((d : ℝ) ^ 2) * gaussFour := by
  have h := (hB.hasLaw_sub (s + d) s).lintegral_comp (f := fun z => ENNReal.ofReal (z ^ 4)) (by fun_prop)
  rw [lintegral_pow_four_gaussian] at h
  refine h.trans ?_
  congr 3
  simp

private theorem lintegral_levelBound {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, levelBound T n (fun t => B t ω) ∂P = ENNReal.ofReal (scale n) + ENNReal.ofReal ((T : ℝ) ^ 2 * (500 / 729) ^ n) * gaussFour := by
  have hk (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((B ((k + 1) * T / 2 ^ n) ω - B (k * T / 2 ^ n) ω) ^ 4) ∂P =
      ENNReal.ofReal (((T : ℝ) / 2 ^ n) ^ 2) * gaussFour := by
    rw [show ((k : ℝ≥0) + 1) * T / 2 ^ n = k * T / 2 ^ n + T / 2 ^ n by ring, lintegral_increment hB]
    push_cast
    rfl
  unfold levelBound
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ fun _ _ => aemeasurable_increment hB _ _, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, measure_univ, mul_one, ← mul_assoc, ← mul_assoc]
  congr 2
  have ha := scale_pos n
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (500 / 729 : ℝ) ^ n * (scale n ^ 3 * 2 ^ n) = 1 := by
    rw [scale, ← pow_mul, mul_comm n 3, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  push_cast
  field_simp
  linear_combination (-(T : ℝ) ^ 2) * h1

private theorem lintegral_maxMajorant {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∫⁻ ω, maxMajorant T (fun t => B t ω) ∂P = maxBound T := by
  unfold maxMajorant maxBound
  rw [lintegral_tsum fun n => aemeasurable_levelBound hB T n]
  exact tsum_congr fun n => lintegral_levelBound hB T n

/-! ### The sum over the sites -/

omit [IsProbabilityMeasure P] in
private theorem ae_weighted_lt_top {ε : ℝ} (hε : 0 ≤ ε) {F : Site → Ω → ℝ≥0∞} (hF : ∀ x, AEMeasurable (F x) P) {K : ℝ≥0∞} (hK : K < ⊤)
    (h : ∀ x, ∫⁻ ω, F x ω ∂P ≤ K) : ∀ᵐ ω ∂P, ∑' x, ENNReal.ofReal (dynamicsWeight ε x) * F x ω < ⊤ := by
  have hm (x : Site) : AEMeasurable (fun ω => ENNReal.ofReal (dynamicsWeight ε x) * F x ω) P := (hF x).const_mul _
  refine ae_lt_top' (AEMeasurable.tsum hm) (ne_of_lt ?_)
  rw [lintegral_tsum hm]
  calc ∑' x, ∫⁻ ω, ENNReal.ofReal (dynamicsWeight ε x) * F x ω ∂P ≤ ∑' x, ENNReal.ofReal (dynamicsWeight ε x) * K := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h x
    _ < ⊤ := by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top (summable_dynamicsWeight hε).tsum_ofReal_lt_top hK

private theorem summable_of_weighted {ε : ℝ} {f : Site → ℝ} {F : Site → ℝ≥0∞} (hf : ∀ x, 0 ≤ f x) (hF : ∀ x, ENNReal.ofReal (f x) ≤ F x)
    (h : ∑' x, ENNReal.ofReal (dynamicsWeight ε x) * F x < ⊤) : Summable fun x => dynamicsWeight ε x * f x := by
  have h1 : ∑' x, ENNReal.ofReal (dynamicsWeight ε x * f x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h.ne (ENNReal.tsum_le_tsum fun x => ?_)
    rw [ENNReal.ofReal_mul (dynamicsWeight_pos ε x).le]
    gcongr
    exact hF x
  refine (ENNReal.summable_toReal h1).congr fun x => ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (dynamicsWeight_pos ε x).le (hf x))

end DynWeight

open DynWeight

/-- **Almost every path is in the class** (`Phi44Eps.WeightedDriverOfNoise.Stmt`, background for line 5703). -/
theorem weightedDriverOfNoise : Phi44Eps.WeightedDriverOfNoise.Stmt := by
  intro ε hε Ω _ P _
  refine ⟨fun W hW => ?_, fun φ M hφ hM => ?_⟩
  · have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∑' x, ENNReal.ofReal (dynamicsWeight ε x) * maxMajorant n (fun t => W x t ω) < ⊤ :=
      ae_all_iff.2 fun n => ae_weighted_lt_top hε.1 (fun x => aemeasurable_maxMajorant (hW.brownian x) n) (maxBound_lt_top n)
        fun x => (lintegral_maxMajorant (hW.brownian x) n).le
    have h2 : ∀ᵐ ω ∂P, ∀ x, W x 0 ω = 0 := ae_all_iff.2 fun x => (hW.brownian x).eval_zero_ae_eq_zero
    have h3 : ∀ᵐ ω ∂P, ∀ x, Continuous fun t => W x t ω := ae_all_iff.2 fun x => (hW.brownian x).cont
    filter_upwards [h1, h2, h3] with ω hω h0 hc
    refine ⟨h0, hc, fun T => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge T
    have hne : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
    refine summable_of_weighted (fun x => Real.iSup_nonneg fun _ => abs_nonneg _) (fun x => ?_) (hω n)
    have hfin : maxMajorant n (fun t => W x t ω) ≠ ⊤ := fun htop => by
      have h4 := (ENNReal.le_tsum x).trans_lt (hω n)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (dynamicsWeight_pos ε x)).ne'] at h4
      exact lt_irrefl _ h4
    refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun t => ?_)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (abs_le_maxMajorant (h0 x) (hc x) (t.2.2.trans hn))
  · have h := ae_weighted_lt_top (F := fun x ω => ‖φ ω x‖ₑ) hε.1
      (fun x => ((measurable_pi_apply x).comp hφ).enorm.aemeasurable) ENNReal.ofReal_lt_top hM
    filter_upwards [h] with ω hω
    exact summable_of_weighted (fun x => abs_nonneg _) (fun x => (Real.enorm_eq_ofReal_abs _).ge) hω

end Phi44Eps.Proofs
