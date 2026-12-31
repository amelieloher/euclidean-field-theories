module

public import Phi44Eps.Proofs.S9.Size.Amplitude
public import Phi44Eps.Proofs.S9.Size.Family
import Phi44Eps.Proofs.S9.Size.Joint
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The mean of an observation

Paper `paper/phi44eps.tex`, line 3046: `E'[h_r] = h + D_{r,R} m_R(h)` with `|m_R(h)| ≤ G_R |h|`. All bounds are of the form `∑_w |L(z-w)| |f(w)| ≤ S c (1 + ρ'(z)/R)` for a kernel with `∑ |L| (1 + ρ/R) ≤ S` and a function with
`|f(w)| ≤ c (1 + ρ'(w)/R)` (`tsum_conv_le`). The result is that the amplitude of the differences of `E'[h_r]` at the length `r` is at most `C (r/R)^{(3-α)/2} |h|_{R,x}` (`amp_mean_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

variable {X : Type} [AddCommGroup X]

/-- The convolution with a function of linear growth, in `[0,∞]`. -/
theorem tsum_conv_le {ρ ρ' : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρ' : ∀ x, 0 ≤ ρ' x) (htri : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z) {R S c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) {L f : X → ℝ}
    (hL : ∑' x, ENNReal.ofReal (|L x| * (1 + ρ x / R)) ≤ ENNReal.ofReal S) (hf : ∀ w, |f w| ≤ c * (1 + ρ' w / R)) (z : X) :
    ∑' w, ENNReal.ofReal |L (z - w) * f w| ≤ ENNReal.ofReal (S * (c * (1 + ρ' z / R))) := by
  have hz : 0 ≤ ρ' z / R := div_nonneg (hρ' z) hR.le
  have h1 (w : X) : ENNReal.ofReal |L (z - w) * f w| ≤ ENNReal.ofReal (|L (z - w)| * (1 + ρ (z - w) / R)) * ENNReal.ofReal (c * (1 + ρ' z / R)) := by
    have hw : 0 ≤ ρ (z - w) / R := div_nonneg (hρ _) hR.le
    rw [← ENNReal.ofReal_mul (by positivity), abs_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ρ' w / R ≤ ρ (z - w) / R + ρ' z / R := by rw [← add_div]; exact div_le_div_of_nonneg_right (htri z w) hR.le
    have h3 : 1 + ρ' w / R ≤ (1 + ρ (z - w) / R) * (1 + ρ' z / R) := by nlinarith [mul_nonneg hw hz]
    have h4 := mul_le_mul_of_nonneg_left ((hf w).trans (mul_le_mul_of_nonneg_left h3 hc)) (abs_nonneg (L (z - w)))
    linarith
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  have h2 : ∑' w, ENNReal.ofReal (|L (z - w)| * (1 + ρ (z - w) / R)) = ∑' x, ENNReal.ofReal (|L x| * (1 + ρ x / R)) := (Equiv.subLeft z).tsum_eq fun x => ENNReal.ofReal (|L x| * (1 + ρ x / R))
  have h3 : ENNReal.ofReal (S * (c * (1 + ρ' z / R))) = ENNReal.ofReal S * ENNReal.ofReal (c * (1 + ρ' z / R)) := ENNReal.ofReal_mul' (by positivity)
  rw [ENNReal.tsum_mul_right, h2, h3]
  exact mul_le_mul_left hL _

/-- The same for the sum in `ℝ`. -/
theorem abs_tsum_conv_le {ρ ρ' : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρ' : ∀ x, 0 ≤ ρ' x) (htri : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z) {R S c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hS : 0 ≤ S) {L f : X → ℝ}
    (hL : ∑' x, ENNReal.ofReal (|L x| * (1 + ρ x / R)) ≤ ENNReal.ofReal S) (hf : ∀ w, |f w| ≤ c * (1 + ρ' w / R)) (z : X) :
    (Summable fun w => L (z - w) * f w) ∧ |∑' w, L (z - w) * f w| ≤ S * (c * (1 + ρ' z / R)) := by
  have h1 := tsum_conv_le hρ hρ' htri hR hc hL hf z
  have h2 : Summable fun w => |L (z - w) * f w| := (ENNReal.summable_toReal (h1.trans_lt ENNReal.ofReal_lt_top).ne).congr fun w => ENNReal.toReal_ofReal (abs_nonneg _)
  have h3 : 0 ≤ S * (c * (1 + ρ' z / R)) := mul_nonneg hS (mul_nonneg hc (by have := div_nonneg (hρ' z) hR.le; linarith))
  refine ⟨h2.of_abs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun w => abs_nonneg _) h2, ENNReal.ofReal_le_ofReal_iff h3] at h1
  have h4 := norm_tsum_le_tsum_norm (f := fun w => L (z - w) * f w) h2
  exact h4.trans h1

variable [Countable X] {p : ℝ → X → ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] {a : ℝ}

/-- The first moment of a mixture of heat kernels over times up to `R²`. -/
theorem tsum_mix_weight_le (hp : HeatFamily p) {ρ : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {R B : ℝ} (hR : 0 < R) (hκ : ∀ᵐ t ∂κ, a ≤ t) (hκR : ∀ᵐ t ∂κ, t ≤ R ^ 2)
    (h3 : ∀ t, 0 ≤ t → t ≤ R ^ 2 → ∑' x, ENNReal.ofReal (p t x * (1 + ρ x / R)) ≤ ENNReal.ofReal B) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ a) :
    ∑' x, ENNReal.ofReal (|mix κ p s x| * (1 + ρ x / R)) ≤ ENNReal.ofReal (κ.real Set.univ * B) := by
  have hw (x : X) : 0 ≤ 1 + ρ x / R := by have := div_nonneg (hρ x) hR.le; linarith
  calc _ = ∑' x, ∫⁻ t, ENNReal.ofReal (p (t - s) x * (1 + ρ x / R)) ∂κ := by
        refine tsum_congr fun x => ?_
        rw [abs_of_nonneg (mix_nonneg hp hκ hs x), ENNReal.ofReal_mul' (hw x), ofReal_mix hp hκ hs, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t => (ENNReal.ofReal_mul' (hw x)).symm
    _ = ∫⁻ t, ∑' x, ENNReal.ofReal (p (t - s) x * (1 + ρ x / R)) ∂κ := (lintegral_tsum fun x => ((hp.measurable s x).mul_const _).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal B ∂κ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hκ, hκR] with t h1 h2
        exact h3 _ (by linarith) (by linarith)
    _ = _ := by rw [lintegral_const, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]

/-- **The amplitude of the mean** (line 3046). `A` bounds the amplitudes at the length `R` of `h` and of its differences in the directions `dirs`. -/
theorem amp_mean_le (hp : HeatFamily p) (e : Fin 3 → X) {ε r R : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hrR : r ≤ R) (hκ : ∀ᵐ t ∂κ, r ^ 2 ≤ t) (hκR : ∀ᵐ t ∂κ, t ≤ R ^ 2) {ρ ρ' : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hρ' : ∀ x, 0 ≤ ρ' x) (htri : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z) {Bκ B S C₁ A : ℝ} (hB : 0 ≤ B) (hS : 0 ≤ S) (hA : 0 ≤ A) (hκm : κ.real Set.univ ≤ Bκ * r ^ (-alphaExp ε))
    (h3 : ∀ t, 0 ≤ t → t ≤ R ^ 2 → ∑' x, ENNReal.ofReal (p t x * (1 + ρ x / R)) ≤ ENNReal.ofReal B) {dirs : List (Fin 3)}
    (hL : ∑' x, ENNReal.ofReal (|r ^ dirs.length * gdiffs e dirs (p (r ^ 2 / 4)) x| * (1 + ρ x / r)) ≤ ENNReal.ofReal S)
    {G : X → ℝ} (hG : ∑' x, ENNReal.ofReal (|G x| * (1 + ρ x / R)) ≤ ENNReal.ofReal (|C₁| * R ^ alphaExp ε)) {h m : X → ℝ}
    (hh : ∀ z, R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ A * (1 + ρ' z / R)) (hhd : ∀ z, R ^ ((3 + alphaExp ε) / 2) * |R ^ dirs.length * gdiffs e dirs h z| ≤ A * (1 + ρ' z / R))
    (hm : ∀ y, ENNReal.ofReal |m y| ≤ ∑' z, ENNReal.ofReal |G (y - z) * h z|) :
    (∀ x, Summable fun y => mix κ p 0 (x - y) * m y) ∧ ∀ z, r ^ ((3 + alphaExp ε) / 2) * |r ^ dirs.length * gdiffs e dirs (fun x => h x + ∑' y, mix κ p 0 (x - y) * m y) z| ≤
      (1 + S * Bκ * B * |C₁|) * ((r / R) ^ ((3 - alphaExp ε) / 2) * A) * (1 + ρ' z / r) := by
  have hR : 0 < R := hr.trans_le hrR
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  have hκ0 : 0 ≤ κ.real Set.univ := measureReal_nonneg
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hTR : 0 < R ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hR _
  have hTr : 0 < r ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hr _
  have hwR (z : X) : 0 ≤ ρ' z / R := div_nonneg (hρ' z) hR.le
  have hwr (z : X) : ρ' z / R ≤ ρ' z / r := div_le_div_of_nonneg_left (hρ' z) hr hrR
  -- the bound of `m`
  set c : ℝ := (R ^ ((3 + alphaExp ε) / 2))⁻¹ * A with hc
  have hc0 : 0 ≤ c := by positivity
  have hh' (z : X) : |h z| ≤ c * (1 + ρ' z / R) := by
    rw [hc, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hTR, mul_comm]
    exact hh z
  have hm' (y : X) : |m y| ≤ |C₁| * R ^ alphaExp ε * c * (1 + ρ' y / R) := by
    have h1 := (hm y).trans (tsum_conv_le hρ hρ' htri hR hc0 hG hh' y)
    rw [ENNReal.ofReal_le_ofReal_iff (by have := hwR y; positivity)] at h1
    linarith
  have hc1 : 0 ≤ |C₁| * R ^ alphaExp ε * c := by positivity
  have hsum (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ r ^ 2) := abs_tsum_conv_le hρ hρ' htri hR hc1 (mul_nonneg hκ0 hB) (tsum_mix_weight_le hp hρ hR hκ hκR h3 hs0 hs) hm'
  refine ⟨fun x => (hsum 0 le_rfl hr2 x).1, fun z => ?_⟩
  -- the smoothed mean
  set c' : ℝ := κ.real Set.univ * B * (|C₁| * R ^ alphaExp ε * c) with hc'
  have hc'0 : 0 ≤ c' := by positivity
  let g : X → ℝ := fun w => ∑' y, mix κ p (r ^ 2 / 4) (w - y) * m y
  have hg (w : X) : |g w| ≤ c' * (1 + ρ' w / r) := by
    refine ((hsum (r ^ 2 / 4) (by linarith) (by linarith) w).2.trans_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_left ?_ hc'0)
    linarith [hwr w]
  have hK (x : X) : HasSum (fun w => p (r ^ 2 / 4) (x - w) * g w) (∑' y, mix κ p 0 (x - y) * m y) :=
    hasSum_conv_assoc hp hκ (by linarith) (by linarith) x (hsum 0 le_rfl hr2 x).1
  have h4 : |r ^ dirs.length * gdiffs e dirs (fun x => ∑' y, mix κ p 0 (x - y) * m y) z| ≤ S * (c' * (1 + ρ' z / r)) := by
    have h5 := (abs_tsum_conv_le hρ hρ' htri hr hc'0 hS hL hg z).2
    rwa [show ∑' w, r ^ dirs.length * gdiffs e dirs (p (r ^ 2 / 4)) (z - w) * g w = r ^ dirs.length * gdiffs e dirs (fun x => ∑' y, mix κ p 0 (x - y) * m y) z by
      rw [← (hasSum_gdiffs e hK dirs z).tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun w => mul_assoc _ _ _] at h5
  -- the two powers of `r/R`
  have hq0 : 0 < r / R := div_pos hr hR
  have hq1 : r / R ≤ 1 := (div_le_one hR).2 hrR
  have e1 : r ^ ((3 + alphaExp ε) / 2) * (r ^ (-alphaExp ε) * (R ^ alphaExp ε * (R ^ ((3 + alphaExp ε) / 2))⁻¹)) = (r / R) ^ ((3 - alphaExp ε) / 2) := by
    rw [Real.div_rpow hr.le hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← mul_assoc, ← Real.rpow_add hr, div_eq_mul_inv (r ^ ((3 - alphaExp ε) / 2)), ← Real.rpow_neg hR.le]
    congr 2 <;> ring
  have e2 : r ^ ((3 + alphaExp ε) / 2) * r ^ dirs.length ≤ (r / R) ^ ((3 - alphaExp ε) / 2) * (R ^ ((3 + alphaExp ε) / 2) * R ^ dirs.length) := by
    have h5 : (r / R) ^ ((3 + alphaExp ε) / 2) ≤ (r / R) ^ ((3 - alphaExp ε) / 2) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
    have h6 : (r / R) ^ dirs.length ≤ 1 := pow_le_one₀ hq0.le hq1
    have h7 : (r / R) ^ ((3 + alphaExp ε) / 2) * (r / R) ^ dirs.length ≤ (r / R) ^ ((3 - alphaExp ε) / 2) * 1 := mul_le_mul h5 h6 (by positivity) (by positivity)
    rw [Real.div_rpow hr.le hR.le _, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity), mul_one] at h7
    exact h7
  have h8 : r ^ ((3 + alphaExp ε) / 2) * |r ^ dirs.length * gdiffs e dirs h z| ≤ (r / R) ^ ((3 - alphaExp ε) / 2) * A * (1 + ρ' z / r) := by
    have h9 := mul_le_mul_of_nonneg_right e2 (abs_nonneg (gdiffs e dirs h z))
    have h10 := hhd z
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ dirs.length)]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ dirs.length)] at h10
    have h11 : A * (1 + ρ' z / R) ≤ A * (1 + ρ' z / r) := mul_le_mul_of_nonneg_left (by linarith [hwr z]) hA
    have h12 := mul_le_mul_of_nonneg_left (h10.trans h11) (by positivity : 0 ≤ (r / R) ^ ((3 - alphaExp ε) / 2))
    linarith
  have h13 : r ^ ((3 + alphaExp ε) / 2) * c' ≤ Bκ * B * |C₁| * ((r / R) ^ ((3 - alphaExp ε) / 2) * A) := by
    have h14 := mul_le_mul_of_nonneg_right hκm (by positivity : 0 ≤ r ^ ((3 + alphaExp ε) / 2) * (B * (|C₁| * R ^ alphaExp ε * c)))
    refine le_trans (le_of_eq ?_) (h14.trans_eq ?_)
    · rw [hc']; ring
    · rw [← e1, hc]; ring
  have h15 := mul_le_mul_of_nonneg_left h4 hTr.le
  have h16 := mul_le_mul_of_nonneg_left h13 (by have := div_nonneg (hρ' z) hr.le; positivity : 0 ≤ S * (1 + ρ' z / r))
  rw [gdiffs_add, mul_add]
  have h17 := mul_le_mul_of_nonneg_left (abs_add_le (r ^ dirs.length * gdiffs e dirs h z) (r ^ dirs.length * gdiffs e dirs (fun x => ∑' y, mix κ p 0 (x - y) * m y) z)) hTr.le
  linarith

end Phi44Eps.Proofs.ObsSize
