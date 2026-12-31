module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The weighted square of a function of `h_s`

Paper `paper/phi44eps.tex`, lines 7186–7194, 7222, 7230 and 7238. The size at `x₀` is at most `4Λ(1 + |y-x₀|/R)` times the size at `y`, if `log(R/s) ≤ Λ` (`size_base_le`). So `𝒲_s[u]` bounds `E[|u|²]`, `E[ς_{s,x₀}|u|²]` and,
up to a small factor, the number `ℳ(u)²` of Lemma 17.2 (`testSq_le`). `lintegral_dot_le` is the inequality of Cauchy and Schwarz with a weight.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

variable {M : ObsModel} {R s Λ : ℝ} {h : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld}

theorem one_le_size (hs : 0 ≤ s) (x : TorusSite M.N) (k : M.Fld) : 1 ≤ M.size s x k := one_le_obsSize hs x k

private theorem logLength {d : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hd : 0 ≤ d) (hΛ : 1 ≤ Λ) (hlog : Real.log (R / s) ≤ Λ) : √(Real.log (Real.exp 1 + d / s)) ≤ 4 * Λ * (1 + d / R) := by
  have hR := hs.trans_le hsR
  have he := Real.exp_one_lt_d9
  have hdR : 0 ≤ d / R := div_nonneg hd hR.le
  have hr : 1 ≤ R / s := (one_le_div hs).2 hsR
  have hl : Real.exp 1 + d / s ≤ R / s * (Real.exp 1 + d / R) := by
    rw [mul_add, show R / s * (d / R) = d / s by field_simp]
    exact add_le_add_left (le_mul_of_one_le_left (Real.exp_pos _).le hr) _
  have h1 := Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (div_nonneg hd hs.le)) hl
  rw [Real.log_mul (div_pos hR hs).ne' (add_pos_of_pos_of_nonneg (Real.exp_pos _) hdR).ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hdR)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 : Real.log (Real.exp 1 + d / s) ≤ 4 * Λ * (1 + d / R) := by nlinarith
  have h4 : 1 ≤ 4 * Λ * (1 + d / R) := by nlinarith
  nlinarith

/-- The size grows only logarithmically (line 7225). -/
theorem size_base_le (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hlog : Real.log (R / s) ≤ Λ) (y : TorusSite M.N) (k : M.Fld) :
    M.size s x₀ k ≤ 4 * Λ * (1 + torusNorm (y - x₀) / R) * M.size s y k := by
  have h1 := (obsSizeShift M.N M.ε s k x₀ y hs).1
  have h2 := logLength (d := torusNorm (x₀ - y)) hs hsR (FiniteSet.torusNorm_nonneg _) hΛ hlog
  rw [show torusNorm (y - x₀) = torusNorm (x₀ - y) by rw [← ObsSize.torusNorm_neg, neg_sub]]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (zero_le_one.trans (one_le_size hs.le y k)))

private theorem one_le_weight (hR : 0 < R) (y : TorusSite M.N) : 1 ≤ 1 + torusNorm (y - x₀) / R := le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg _) hR.le)

/-- The integrand of `𝒲_s[u]`. -/
theorem sum_weight_le (hs : 0 < s) (hR : 0 < R) (k w : M.Fld) : ∑ y, M.size s y k * w y ^ 2 ≤ ∑ y, (1 + torusNorm (y - x₀) / R) ^ 8 * M.size s y k * w y ^ 2 := by
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans (one_le_size hs.le y k)) (one_le_pow₀ (one_le_weight hR y))) (sq_nonneg _)

theorem sqNorm_le_sum (hs : 0 < s) (k w : M.Fld) : sqNorm w ≤ ∑ y, M.size s y k * w y ^ 2 :=
  sum_le_sum fun y _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_size hs.le y k)

theorem lintegral_size_le (hs : 0 < s) (hR : 0 < R) (u : M.Fld → M.Fld) : ∫⁻ k, .ofReal (∑ y, M.size s y k * u k y ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ M.weightedSq R h x₀ s u :=
  lintegral_mono fun k => ENNReal.ofReal_le_ofReal (sum_weight_le hs hR k (u k))

/-- `E[|u|²] ≤ 𝒲_s[u]`. -/
theorem lintegral_sqNorm_le (hs : 0 < s) (hR : 0 < R) (u : M.Fld → M.Fld) : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≤ M.weightedSq R h x₀ s u :=
  (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (sqNorm_le_sum hs k (u k))).trans (lintegral_size_le hs hR u)

private theorem base_mul_le (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hlog : Real.log (R / s) ≤ Λ) (k w : M.Fld) :
    ∑ y, M.size s x₀ k * w y ^ 2 ≤ 4 * Λ * ∑ y, (1 + torusNorm (y - x₀) / R) ^ 8 * M.size s y k * w y ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 := one_le_weight (x₀ := x₀) (hs.trans_le hsR) y
  have h2 : 1 + torusNorm (y - x₀) / R ≤ (1 + torusNorm (y - x₀) / R) ^ 8 := le_self_pow₀ h1 (by norm_num)
  have h3 := one_le_size hs.le y k
  calc M.size s x₀ k * w y ^ 2 ≤ 4 * Λ * (1 + torusNorm (y - x₀) / R) ^ 8 * M.size s y k * w y ^ 2 := by
        refine mul_le_mul_of_nonneg_right ((size_base_le hs hsR hΛ hlog y k).trans ?_) (sq_nonneg _)
        gcongr
    _ = _ := by ring

/-- `E[ς_{s,x₀}(h_s) |u|²] ≤ CΛ 𝒲_s[u]` (line 7230). -/
theorem lintegral_base_le (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hlog : Real.log (R / s) ≤ Λ) (u : M.Fld → M.Fld) :
    ∫⁻ k, .ofReal (M.size s x₀ k * sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (4 * Λ) * M.weightedSq R h x₀ s u := by
  rw [ObsModel.weightedSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun k => ?_
  rw [← ENNReal.ofReal_mul (by positivity), sqNorm, mul_sum]
  exact ENNReal.ofReal_le_ofReal (base_mul_le hs hsR hΛ hlog k (u k))

/-- `ℳ(u)² ≤ E[|u|²] + 5Λq 𝒲_s[u]` with `q = t^{6α}(ρ/s)^{(3-α)/2}` (lines 7219 and 7234). -/
theorem testSq_le (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hlog : Real.log (R / s) ≤ Λ) {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hu : Measurable u) :
    M.testSq R h x₀ ℓ ρ s u ≤ ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h + .ofReal (5 * Λ * ((ρ / ℓ) ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2))) * M.weightedSq R h x₀ s u := by
  set q := (ρ / ℓ) ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hm : Measurable fun k => ENNReal.ofReal (sqNorm (u k)) := by
    unfold sqNorm
    fun_prop
  rw [ObsModel.weightedSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
  refine lintegral_mono fun k => ?_
  have hR := hs.trans_le hsR
  have h0 : 0 ≤ ∑ y, (1 + torusNorm (y - x₀) / R) ^ 8 * M.size s y k * u k y ^ 2 :=
    (sum_nonneg fun y _ => sq_nonneg (u k y)).trans ((sqNorm_le_sum hs k (u k)).trans (sum_weight_le hs hR k (u k)))
  have h00 : 0 ≤ sqNorm (u k) := sum_nonneg fun y _ => sq_nonneg _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h00 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := sum_weight_le (x₀ := x₀) hs hR k (u k)
  have h2 := base_mul_le (x₀ := x₀) hs hsR hΛ hlog k (u k)
  have e : ∑ y, u k y ^ 2 * (1 + q * (M.size s y k + M.size s x₀ k)) = sqNorm (u k) + q * (∑ y, M.size s y k * u k y ^ 2 + ∑ y, M.size s x₀ k * u k y ^ 2) := by
    rw [sqNorm, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  simp only [mul_assoc] at e ⊢
  simp only [← mul_assoc (_ ^ (6 * M.α)), ← hq]
  rw [e]
  have h3 : q * (∑ y, M.size s y k * u k y ^ 2 + ∑ y, M.size s x₀ k * u k y ^ 2) ≤ q * (5 * Λ * ∑ y, (1 + torusNorm (y - x₀) / R) ^ 8 * M.size s y k * u k y ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hq0
    nlinarith
  simp only [mul_assoc] at h3 ⊢
  linarith

/-! ### The inequality of Cauchy and Schwarz -/

theorem sum_abs_mul_le {X : Type*} [Fintype X] (a b : X → ℝ) : ∑ x, |a x| * |b x| ≤ √(∑ x, a x ^ 2) * √(∑ x, b x ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => |a x|) fun x => |b x|
  simpa only [sq_abs] using h

theorem abs_dotProduct_le {X : Type*} [Fintype X] (a b : X → ℝ) : |a ⬝ᵥ b| ≤ ∑ x, |a x| * |b x| := (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)

private theorem ofReal_sqrt_sq {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal √x ^ (2 : ℝ) = .ofReal x := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two, Real.sq_sqrt hx]

/-- The inequality of Cauchy and Schwarz for a pairing, with a weight `w > 0`. -/
theorem lintegral_dot_le {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] {μ : Measure Ω} {a b : Ω → X → ℝ} {w : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) (hw0 : ∀ ω, 0 < w ω) :
    ∫⁻ ω, .ofReal (∑ x, |a ω x| * |b ω x|) ∂μ ≤ (∫⁻ ω, .ofReal (w ω * ∑ x, a ω x ^ 2) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, .ofReal ((w ω)⁻¹ * ∑ x, b ω x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have ma : Measurable fun ω => ENNReal.ofReal √(w ω * ∑ x, a ω x ^ 2) := by fun_prop
  have mb : Measurable fun ω => ENNReal.ofReal √((w ω)⁻¹ * ∑ x, b ω x ^ 2) := by fun_prop
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ma.aemeasurable mb.aemeasurable
  have na (ω : Ω) : 0 ≤ ∑ x, a ω x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have nb (ω : Ω) : 0 ≤ ∑ x, b ω x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Pi.mul_apply, ofReal_sqrt_sq (mul_nonneg (hw0 _).le (na _)), ofReal_sqrt_sq (mul_nonneg (inv_pos.2 (hw0 _)).le (nb _))] at h
  refine le_trans (lintegral_mono fun ω => ?_) h
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (mul_nonneg (hw0 ω).le (na ω)),
    show w ω * (∑ x, a ω x ^ 2) * ((w ω)⁻¹ * ∑ x, b ω x ^ 2) = (∑ x, a ω x ^ 2) * ∑ x, b ω x ^ 2 by field_simp [(hw0 ω).ne'], Real.sqrt_mul (na ω)]
  exact ENNReal.ofReal_le_ofReal (sum_abs_mul_le _ _)

end Phi44Eps.Proofs.Sharp
