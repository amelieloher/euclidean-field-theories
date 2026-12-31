module

public import SigmaModel.Defs.Spin.Window
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Numerical inequalities for the constants of `TiltProjectedCoupling`

Norms of sums of errors with tolerances, the noise moment as a power of the noise scale and the
passage from an average over the anchors to the sum.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

/-- An average bounded with a tolerance below `B^q` bounds the sum by `B^q` times the number. -/
theorem sum_le_of_average {f : ℝ≥0∞} {n : ℕ} (hn : 0 < n) {X δ B q : ℝ} (hq : 0 ≤ q)
    (hB : 0 ≤ B) (h : f / (n : ℝ≥0∞) ≤ ENNReal.ofReal (X + δ)) (hX : X + δ ≤ B^q) :
    f ≤ (n : ℝ≥0∞) * ENNReal.ofReal B ^ q := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ENNReal.div_le_iff hn0 (ENNReal.natCast_ne_top n), mul_comm] at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hB hq]
  exact ENNReal.ofReal_le_ofReal hX

/-- A moment and a tolerance for it are below a moment of a slightly larger scale. -/
theorem rpow_add_le {a δ b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) (hδ : δ ≤ b^q)
    (hc : a + b ≤ c) : a^q + δ ≤ c^q := by
  refine le_trans (add_le_add le_rfl hδ) (le_trans ?_
    (Real.rpow_le_rpow (add_nonneg ha hb) hc (by linarith)))
  have h := NNReal.add_rpow_le_rpow_add ⟨a, ha⟩ ⟨b, hb⟩ hq
  exact_mod_cast h

/-- The chord bound and the window variation, in one moment. -/
theorem chord_numeric {M g₀ g B q : ℝ} (hM : 0 ≤ M) (hg₀ : 0 ≤ g₀) (hgg : g₀ ≤ g)
    (hq : 1 ≤ q) (h : M + 2*g ≤ B) :
    ENNReal.ofReal M ^ q + 2 * (ENNReal.ofReal 2 ^ q * ENNReal.ofReal (g₀^q/2)) ≤
      ENNReal.ofReal B ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have hg : 0 ≤ g := hg₀.trans hgg
  have e : 2 * (ENNReal.ofReal 2 ^ q * ENNReal.ofReal (g₀^q/2)) =
      ENNReal.ofReal (2*g₀) ^ q := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have h3 : ENNReal.ofReal 2 * ENNReal.ofReal (g₀^q/2) = ENNReal.ofReal g₀ ^ q := by
      rw [← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero,
        ENNReal.ofReal_rpow_of_nonneg hg₀ hq0]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hq0, ← h3, h2]
    ring
  rw [e]
  refine (ENNReal.add_rpow_le_rpow_add _ _ hq).trans (ENNReal.rpow_le_rpow ?_ hq0)
  rw [← ENNReal.ofReal_add hM (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The noise moment `B^(-q/2)` is the `q`-th power of the noise scale. -/
theorem rpow_neg_half {B q : ℝ} (hB : 0 < B) : B ^ (-q/2) = spinNoise B ^ q := by
  unfold spinNoise
  rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le,
    ← Real.rpow_neg hB.le]
  congr 1
  ring

/-- A moment of the noise law from the bound of `TiltChordNoise`. -/
theorem lintegral_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (h0 : ∀ w, 0 ≤ f w) {q Cn B A : ℝ} (hq : 1 ≤ q) (hB : 0 < B)
    (hi : Integrable (fun w => f w ^ q) μ) (h : (∫ w, f w ^ q ∂μ) ≤ Cn * B ^ (-q/2))
    (hA : max Cn 1 * spinNoise B ≤ A) :
    ∫⁻ w, ENNReal.ofReal (f w) ^ q ∂μ ≤ ENNReal.ofReal A ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have hs : 0 ≤ spinNoise B := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hm : (1:ℝ) ≤ max Cn 1 := le_max_right _ _
  have hA0 : 0 ≤ A := le_trans (mul_nonneg (zero_le_one.trans hm) hs) hA
  have e : ∫⁻ w, ENNReal.ofReal (f w) ^ q ∂μ = ENNReal.ofReal (∫ w, f w ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => Real.rpow_nonneg (h0 w) _)]
    exact lintegral_congr fun w => ENNReal.ofReal_rpow_of_nonneg (h0 w) hq0
  rw [e, ENNReal.ofReal_rpow_of_nonneg hA0 hq0]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  rw [rpow_neg_half hB]
  have h1 : Cn ≤ max Cn 1 ^ q :=
    (le_max_left _ _).trans (by simpa using Real.rpow_le_rpow_of_exponent_le hm hq)
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs _)).trans ?_
  rw [← Real.mul_rpow (zero_le_one.trans hm) hs]
  exact Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hm) hs) hA hq0

/-- The failure term and the entropy term of one site, below the `p`-th power of the cube of
the scale. -/
theorem bad_numeric {K1 S g g₀ K p X Y : ℝ} (hK1 : 0 ≤ K1) (hS : 1 ≤ S) (hg : 0 ≤ g)
    (hg₀ : 0 ≤ g₀) (hgg : g₀ ≤ g) (hp : 1 ≤ p) (hK : (K1+1) * S^3 ≤ K) {s : ℝ}
    (hs : 0 ≤ s) (hsg : s ≤ S * g) (hX : X ≤ K1 * s^(3*p)) (hY : Y ≤ g₀^(3*p)) :
    X + Y ≤ (K * g^3) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have h3p : 0 ≤ 3*p := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have e : ∀ x : ℝ, 0 ≤ x → x^(3*p) = (x^3)^p := fun x hx => by
    rw [Real.rpow_mul hx]
    norm_num
  have h1 : s^(3*p) ≤ (S^3)^p * g^(3*p) := by
    refine (Real.rpow_le_rpow hs hsg h3p).trans_eq ?_
    rw [Real.mul_rpow hS0 hg, e S hS0]
  have h2 : g₀^(3*p) ≤ g^(3*p) := Real.rpow_le_rpow hg₀ hgg h3p
  have hS3 : (1:ℝ) ≤ (S^3)^p := Real.one_le_rpow (one_le_pow₀ hS) hp0
  have hK2 : K1 * (S^3)^p + 1 ≤ K^p := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hK hp0)
    rw [Real.mul_rpow (by linarith) (by positivity)]
    have h3 : K1 + 1 ≤ (K1+1)^p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ K1+1 by linarith) hp
    nlinarith [mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hS3)]
  rw [Real.mul_rpow hK0 (by positivity), ← e g hg]
  have h4 := mul_le_mul_of_nonneg_left h1 hK1
  have h5 := mul_le_mul_of_nonneg_right hK2 (Real.rpow_nonneg hg (3*p))
  nlinarith

/-- The tolerance of the failure counts. -/
theorem fail_tolerance {M Mmax g : ℝ} (hM : 0 ≤ M) (hMM : M ≤ Mmax) (hg : 0 ≤ g) {d : ℝ}
    (hd : 0 ≤ d) :
    2*M^2 * (2 * Real.sqrt ((1+d) * ((g/(4*(Mmax+1)^2))^2/(1+d)))) ≤ g := by
  have h1 : (0:ℝ) < 1+d := by linarith
  have h2 : (0:ℝ) < Mmax+1 := by linarith
  rw [mul_div_cancel₀ _ h1.ne', Real.sqrt_sq (by positivity),
    show 2*M^2 * (2 * (g/(4*(Mmax+1)^2))) = M^2 * g / (Mmax+1)^2 by
      field_simp
      ring,
    div_le_iff₀ (by positivity), mul_comm g]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM (by linarith) 2) hg

end SigmaModel.TiltProjectedCoupling
