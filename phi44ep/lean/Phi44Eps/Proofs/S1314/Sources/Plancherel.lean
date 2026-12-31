module

public import Phi44Eps.Proofs.S1314.Sources.Wave
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1314.Sources.StartTerms
import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Plancherel formula for the second derivative at zero source

Paper `paper/phi44eps.tex`, lines 5209–5225. If `|b̂(p)| ≤ K (1+R|p|)⁴` on `[-π,π]³`, then the bilinear form of the convolution with `b` along two unit tests in units of `R` is at most `C K R^{-α}` (`exists_form_bound`): the factor `(1+R|p|)²` is at most twice the symbol of
`1 - 4R²Δ`, and the second differences of a unit test are of order `R⁻²`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open KernelNorm

/-! ### Transforms of functions with finite support -/

/-- `(2π)⁻³ ∫_{[-π,π]³} f`. -/
private noncomputable def mean (f : Space → ℝ) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, f p

private theorem integrable_zone {f : Space → ℝ} (hf : Continuous f) : IntegrableOn f brillouinZone := hf.continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone

private theorem mean_add {f h : Space → ℝ} (hf : Continuous f) (hh : Continuous h) : mean (fun p => f p + h p) = mean f + mean h := by
  rw [mean, integral_add (integrable_zone hf) (integrable_zone hh), mul_add]
  rfl

private theorem mean_const_mul (c : ℝ) (f : Space → ℝ) : mean (fun p => c * f p) = c * mean f := by
  rw [mean, integral_const_mul, mean]
  ring

private theorem mean_sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : mean (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, mean (f i) := by
  simp only [mean]
  rw [integral_finsetSum _ fun i hi => integrable_zone (hf i hi), mul_sum]

private theorem mean_mono {f h : Space → ℝ} (hf : Continuous f) (hh : Continuous h) (hle : ∀ p ∈ brillouinZone, f p ≤ h p) : mean f ≤ mean h :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_zone hf) (integrable_zone hh) Fourier.measurableSet_brillouinZone hle) (by positivity)

private theorem continuous_cos_dot (x : Site) : Continuous fun p => Real.cos (momentumDot p x) := Real.continuous_cos.comp (Fourier.continuous_momentumDot x)

private theorem continuous_sin_dot (x : Site) : Continuous fun p => Real.sin (momentumDot p x) := Real.continuous_sin.comp (Fourier.continuous_momentumDot x)

private theorem continuous_mul_left (c : ℝ) {f : Space → ℝ} (hf : Continuous f) : Continuous fun p => c * f p := continuous_const.mul hf

/-- The mean of a Fourier series is its coefficient at `0`. -/
private theorem mean_wave_zero {c : Site → ℝ} (hc : Summable c) : mean (wave c) = c 0 := by
  have h1 := ResponseWave.integral_symbol_wave hc id 0
  have h2 (p : Space) : ResponseWave.symbol 0 p = 1 := by simp [ResponseWave.symbol]
  simp only [h2, one_mul, id] at h1
  refine h1.trans ?_
  have h3 (x : Site) : c x * smoothingKernel 0 x = if x = 0 then c 0 else 0 := by
    rw [smoothingKernel, zero_pow two_ne_zero, Kernels.heatKernel_zero]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  simp only [h3]
  exact tsum_ite_eq 0 _

private theorem continuous_wave {b : Site → ℝ} (hb : Summable b) : Continuous (wave b) := ResponseWave.continuous_wave hb id

private theorem hasSum_wave_shift {b : Site → ℝ} (hb : Summable b) (e : Site) (p : Space) : HasSum (fun x => b x * Real.cos (momentumDot p (x - e))) (wave (fun x => b (x + e)) p) := by
  have h1 : Summable fun x => b (x + e) := (Equiv.addRight e).summable_iff.2 hb
  refine (Equiv.addRight e).hasSum_iff.1 ((hasSum_wave h1 p).congr_fun fun x => ?_)
  simp only [Function.comp, Equiv.coe_addRight, add_sub_cancel_right]

/-- The coefficients of an even summable function. -/
private theorem mean_wave {b : Site → ℝ} (hb : Summable b) (hb' : ∀ x, b (-x) = b x) (z : Site) : mean (fun p => wave b p * Real.cos (momentumDot p z)) = b z := by
  have s1 : Summable fun x => b (x + z) := (Equiv.addRight z).summable_iff.2 hb
  have s2 : Summable fun x => b (x + -z) := (Equiv.addRight (-z)).summable_iff.2 hb
  have h1 (p : Space) : wave b p * Real.cos (momentumDot p z) = 1 / 2 * (wave (fun x => b (x + z)) p + wave (fun x => b (x + -z)) p) := by
    refine ((hasSum_wave hb p).mul_right _).unique ((((hasSum_wave_shift hb z p).add (hasSum_wave_shift hb (-z) p)).mul_left (1 / 2)).congr_fun fun x => ?_)
    rw [Fourier.momentumDot_sub_right, Fourier.momentumDot_sub_right, Fourier.momentumDot_neg_right, Real.cos_sub, Real.cos_sub, Real.cos_neg, Real.sin_neg]
    ring
  simp only [h1]
  rw [mean_const_mul, mean_add (continuous_wave s1) (continuous_wave s2), mean_wave_zero s1, mean_wave_zero s2, zero_add, zero_add, hb']
  ring

private theorem mean_cos (z : Site) : mean (fun p => Real.cos (momentumDot p z)) = if z = 0 then 1 else 0 := by
  have hs : Summable (Pi.single z 1 : Site → ℝ) := summable_of_ne_finset_zero (s := {z}) fun x hx => Pi.single_eq_of_ne (by simpa using hx) _
  have h1 (p : Space) : wave (Pi.single z 1) p = Real.cos (momentumDot p z) := by
    rw [wave, tsum_eq_single z fun x hx => by rw [Pi.single_eq_of_ne hx, zero_mul], Pi.single_eq_same, one_mul]
  have h2 := mean_wave_zero hs
  rw [show wave (Pi.single z 1) = fun p => Real.cos (momentumDot p z) from funext h1] at h2
  rw [h2, Pi.single_apply]
  simp only [eq_comm]

/-- The sine transform. -/
private noncomputable def sineWave (b : Site → ℝ) (p : Space) : ℝ := ∑' x, b x * Real.sin (momentumDot p x)

section Finite

variable {u v : Site → ℝ} {S S' : Finset Site}

private theorem wave_eq (hS : ∀ x, x ∉ S → u x = 0) (p : Space) : wave u p = ∑ x ∈ S, u x * Real.cos (momentumDot p x) := tsum_eq_sum fun x hx => by rw [hS x hx, zero_mul]

private theorem sine_eq (hS : ∀ x, x ∉ S → u x = 0) (p : Space) : sineWave u p = ∑ x ∈ S, u x * Real.sin (momentumDot p x) := tsum_eq_sum fun x hx => by rw [hS x hx, zero_mul]

private theorem product_eq (hS : ∀ x, x ∉ S → u x = 0) (hS' : ∀ x, x ∉ S' → v x = 0) (p : Space) : wave u p * wave v p + sineWave u p * sineWave v p = ∑ x ∈ S, ∑ y ∈ S', u x * v y * Real.cos (momentumDot p (y - x)) := by
  rw [wave_eq hS, wave_eq hS', sine_eq hS, sine_eq hS', sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [Fourier.momentumDot_sub_right, Real.cos_sub]
  ring

private theorem continuous_transforms (hS : ∀ x, x ∉ S → u x = 0) : Continuous (wave u) ∧ Continuous (sineWave u) := by
  rw [show wave u = fun p => ∑ x ∈ S, u x * Real.cos (momentumDot p x) from funext (wave_eq hS), show sineWave u = fun p => ∑ x ∈ S, u x * Real.sin (momentumDot p x) from funext (sine_eq hS)]
  exact ⟨continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_cos_dot x), continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_sin_dot x)⟩

/-- Parseval's formula. -/
private theorem mean_square (hS : ∀ x, x ∉ S → u x = 0) : mean (fun p => wave u p ^ 2 + sineWave u p ^ 2) = ∑ x ∈ S, u x ^ 2 := by
  have h1 (p : Space) : wave u p ^ 2 + sineWave u p ^ 2 = ∑ x ∈ S, ∑ y ∈ S, u x * u y * Real.cos (momentumDot p (y - x)) := by rw [← product_eq hS hS, pow_two, pow_two]
  simp only [h1]
  rw [mean_sum _ fun x _ => continuous_finsetSum _ fun y _ => continuous_mul_left _ (continuous_cos_dot _)]
  refine sum_congr rfl fun x hx => ?_
  rw [mean_sum _ fun y _ => continuous_mul_left _ (continuous_cos_dot _), sum_eq_single x (fun y _ hy => by rw [mean_const_mul, mean_cos, ite_eq_right (sub_ne_zero.2 hy), mul_zero]) fun h => absurd hx h,
    mean_const_mul, mean_cos, sub_self, ite_eq_left rfl, mul_one, pow_two]

/-- The bilinear form of a convolution through the transforms. -/
private theorem form_mean {b : Site → ℝ} (hb : Summable b) (hb' : ∀ x, b (-x) = b x) (hS : ∀ x, x ∉ S → u x = 0) (hS' : ∀ x, x ∉ S' → v x = 0) :
    ∑' x, u x * ∑' y, v y * b (y - x) = mean fun p => wave b p * (wave u p * wave v p + sineWave u p * sineWave v p) := by
  have h1 (p : Space) : wave b p * (wave u p * wave v p + sineWave u p * sineWave v p) = ∑ x ∈ S, ∑ y ∈ S', u x * v y * (wave b p * Real.cos (momentumDot p (y - x))) := by
    rw [product_eq hS hS', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have hc (x : Site) : Continuous fun p => wave b p * Real.cos (momentumDot p x) := (continuous_wave hb).mul (continuous_cos_dot x)
  simp only [h1]
  rw [mean_sum _ fun x _ => continuous_finsetSum _ fun y _ => continuous_mul_left _ (hc _), tsum_eq_sum (s := S) fun x hx => by rw [hS x hx, zero_mul]]
  refine sum_congr rfl fun x _ => ?_
  rw [mean_sum _ fun y _ => continuous_mul_left _ (hc _), tsum_eq_sum (s := S') fun y hy => by rw [hS' y hy, zero_mul], mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mean_const_mul, mean_wave hb hb', mul_assoc]

end Finite

/-! ### The second differences -/

/-- `∑_k (u(x+e_k) + u(x-e_k) - 2u(x))`. -/
private def lapDiff (u : Site → ℝ) (x : Site) : ℝ := ∑ k : Fin 3, (u (x + Pi.single k 1) + u (x - Pi.single k 1) - 2 * u x)

private theorem dot_single (p : Space) (k : Fin 3) : momentumDot p (Pi.single k 1) = p k := by
  rw [momentumDot, sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (mem_univ k) h, Pi.single_eq_same]
  simp

private theorem dot_add (p : Space) (x y : Site) : momentumDot p (x + y) = momentumDot p x + momentumDot p y := by
  rw [← sub_neg_eq_add, Fourier.momentumDot_sub_right, Fourier.momentumDot_neg_right, sub_neg_eq_add]

private theorem transform_diff {f : ℝ → ℝ} (hf : ∀ a t, f (a + t) + f (a - t) = 2 * Real.cos t * f a) {u : Site → ℝ} (hu : u.support.Finite) (p : Space) :
    HasSum (fun x => lapDiff u x * f (momentumDot p x)) (-lapSymbol p * ∑' x, u x * f (momentumDot p x)) := by
  have hs (v : Site → ℝ) (hv : v.support.Finite) : Summable v := summable_of_hasFiniteSupport hv
  have h0 : HasSum (fun x => u x * f (momentumDot p x)) (∑' x, u x * f (momentumDot p x)) :=
    (summable_of_hasFiniteSupport (hu.subset fun x hx => left_ne_zero_of_mul hx)).hasSum
  have h1 (k : Fin 3) : HasSum (fun x => (u (x + Pi.single k 1) + u (x - Pi.single k 1) - 2 * u x) * f (momentumDot p x)) ((2 * Real.cos (p k) - 2) * ∑' x, u x * f (momentumDot p x)) := by
    have a1 : Summable fun x => u x * f (momentumDot p (x - Pi.single k 1)) := summable_of_hasFiniteSupport (hu.subset fun x hx => left_ne_zero_of_mul hx)
    have a2 : Summable fun x => u x * f (momentumDot p (x + Pi.single k 1)) := summable_of_hasFiniteSupport (hu.subset fun x hx => left_ne_zero_of_mul hx)
    have b1 := (Equiv.addRight (Pi.single k 1 : Site)).hasSum_iff.2 a1.hasSum
    have b2 := (Equiv.subRight (Pi.single k 1 : Site)).hasSum_iff.2 a2.hasSum
    have b3 := (b1.add b2).sub (h0.mul_left 2)
    have e : ∑' x, u x * f (momentumDot p (x - Pi.single k 1)) + ∑' x, u x * f (momentumDot p (x + Pi.single k 1)) - 2 * ∑' x, u x * f (momentumDot p x) = (2 * Real.cos (p k) - 2) * ∑' x, u x * f (momentumDot p x) := by
      rw [← a1.tsum_add a2, sub_mul, ← tsum_mul_left (a := 2 * Real.cos (p k))]
      refine congrArg₂ (· - ·) (tsum_congr fun x => ?_) rfl
      have := hf (momentumDot p x) (p k)
      rw [Fourier.momentumDot_sub_right, dot_add, dot_single, ← mul_add, add_comm (f _), this]
      ring
    rw [e] at b3
    refine b3.congr_fun fun x => ?_
    simp only [Function.comp, Equiv.coe_addRight, Equiv.subRight_apply, add_sub_cancel_right, sub_add_cancel]
    ring
  have h2 := hasSum_sum fun k (_ : k ∈ univ) => h1 k
  have e : ∑ k, (2 * Real.cos (p k) - 2) * ∑' x, u x * f (momentumDot p x) = -lapSymbol p * ∑' x, u x * f (momentumDot p x) := by
    rw [← sum_mul, lapSymbol, mul_sum, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [e] at h2
  exact h2.congr_fun fun x => by rw [lapDiff, sum_mul]

private theorem finite_lapDiff {u : Site → ℝ} (hu : u.support.Finite) : (lapDiff u).support.Finite := by
  have h1 (k : Fin 3) : (Function.support fun x => u (x + Pi.single k 1)).Finite := (hu.preimage (Equiv.addRight (Pi.single k 1 : Site)).injective.injOn).subset fun x hx => by simpa using hx
  have h2 (k : Fin 3) : (Function.support fun x => u (x - Pi.single k 1)).Finite := (hu.preimage (Equiv.subRight (Pi.single k 1 : Site)).injective.injOn).subset fun x hx => by simpa using hx
  refine ((Set.finite_iUnion fun k => (h1 k).union (h2 k)).union hu).subset fun x hx => ?_
  by_contra h
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h
  refine hx (sum_eq_zero fun k _ => ?_)
  have h3 := h.1 k
  rw [Set.mem_union, not_or] at h3
  have e1 : u (x + Pi.single k 1) = 0 := by simpa using h3.1
  have e2 : u (x - Pi.single k 1) = 0 := by simpa using h3.2
  have e3 : u x = 0 := by simpa using h.2
  rw [e1, e2, e3]
  ring

/-- `u - 4R² Δu`. -/
private def smoothed (R : ℝ) (u : Site → ℝ) (x : Site) : ℝ := u x - 4 * R ^ 2 * lapDiff u x

private theorem finite_smoothed (R : ℝ) {u : Site → ℝ} (hu : u.support.Finite) : (smoothed R u).support.Finite := by
  refine (hu.union (finite_lapDiff hu)).subset fun x hx => ?_
  by_contra h
  rw [Set.mem_union, not_or] at h
  have e1 : u x = 0 := by simpa using h.1
  have e2 : lapDiff u x = 0 := by simpa using h.2
  exact hx (by rw [smoothed, e1, e2, mul_zero, sub_zero])

private theorem transforms_smoothed (R : ℝ) {u : Site → ℝ} (hu : u.support.Finite) (p : Space) :
    wave (smoothed R u) p = (1 + 4 * R ^ 2 * lapSymbol p) * wave u p ∧ sineWave (smoothed R u) p = (1 + 4 * R ^ 2 * lapSymbol p) * sineWave u p := by
  have key {f : ℝ → ℝ} (hf : ∀ a t, f (a + t) + f (a - t) = 2 * Real.cos t * f a) : ∑' x, smoothed R u x * f (momentumDot p x) = (1 + 4 * R ^ 2 * lapSymbol p) * ∑' x, u x * f (momentumDot p x) := by
    have h0 : HasSum (fun x => u x * f (momentumDot p x)) (∑' x, u x * f (momentumDot p x)) := (summable_of_hasFiniteSupport (hu.subset fun x hx => left_ne_zero_of_mul hx)).hasSum
    have h1 := h0.sub ((transform_diff hf hu p).mul_left (4 * R ^ 2))
    rw [(h1.congr_fun (g := fun x => smoothed R u x * f (momentumDot p x)) fun x => by rw [smoothed]; ring).tsum_eq]
    ring
  exact ⟨key fun a t => by rw [Real.cos_add, Real.cos_sub]; ring, key fun a t => by rw [Real.sin_add, Real.sin_sub]; ring⟩

/-- The second difference of a function with bounded second derivatives. -/
private theorem second_diff_le {q : Space → ℝ} (hq : ContDiff ℝ 2 q) (hj : ∀ z, HasJet 9 q z) (z h : Space) : |q (z + h) + q (z - h) - 2 * q z| ≤ 9 * ‖h‖ ^ 2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  have h1 (y : Space) : ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ 9 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hj y 2 le_rfl
  have h2 (a b : Space) : ‖fderiv ℝ q a - fderiv ℝ q b‖ ≤ 9 * ‖a - b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hd.differentiable one_ne_zero).differentiableAt) (fun y _ => h1 y) (Set.mem_univ b) (Set.mem_univ a)
  have hqd : Differentiable ℝ q := hq.differentiable two_ne_zero
  let G : Space → ℝ := fun y => q (y + h) - q y
  have hG (y : Space) : HasFDerivAt G (fderiv ℝ q (y + h) - fderiv ℝ q y) y := by
    refine HasFDerivAt.sub ?_ (hqd y).hasFDerivAt
    exact (hasFDerivAt_comp_add_right h).2 (hqd (y + h)).hasFDerivAt
  have h3 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := G) (C := 9 * ‖h‖) (fun y _ => (hG y).hasFDerivWithinAt) (fun y _ => (h2 _ _).trans_eq (by rw [add_sub_cancel_left])) (Set.mem_univ (z - h)) (Set.mem_univ z)
  have e : G z - G (z - h) = q (z + h) + q (z - h) - 2 * q z := by simp only [G, sub_add_cancel]; ring
  rw [e, sub_sub_cancel, Real.norm_eq_abs] at h3
  exact h3.trans_eq (by ring)

/-- The square sum of `u - 4R²Δu` for a unit test. -/
private theorem exists_square_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε R : ℝ}, 1 ≤ R → ∀ {a : Space} {q : Space → ℝ}, IsUnitTest a q → ∀ F : Finset Site, ∑ x ∈ F, smoothed R (unitSource ε R q) x ^ 2 ≤ C * R ^ (-alphaExp ε) := by
  obtain ⟨C, hC, hsum⟩ := exists_site_power_sum
  refine ⟨109 ^ 2 * 81 * C, by positivity, fun {ε R} hR {a q} hq F => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨ν, hν⟩ : ∃ ν, ν = R ^ (-((3 + alphaExp ε) / 2)) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; exact Real.rpow_pos_of_pos hR0 _
  have hν2 : ν ^ 2 * R ^ 3 = R ^ (-alphaExp ε) := by
    have : (R : ℝ) ^ 3 = R ^ (3 : ℝ) := by exact_mod_cast (Real.rpow_natCast R 3).symm
    rw [pow_two, hν, this, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1
    ring
  let h (k : Fin 3) : Space := R⁻¹ • siteToSpace (Pi.single k 1)
  have hh (k : Fin 3) : ‖h k‖ = R⁻¹ := by
    have : ‖siteToSpace (Pi.single k 1)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, sum_eq_single k (fun j _ hj => by simp [siteToSpace, hj]) (by simp)]
      simp [siteToSpace]
    rw [norm_smul, this, mul_one, norm_inv, Real.norm_of_nonneg hR0.le]
  have hadd (x : Site) (k : Fin 3) : scaledSite R (x + Pi.single k 1) = scaledSite R x + h k ∧ scaledSite R (x - Pi.single k 1) = scaledSite R x - h k := by
    constructor
    · rw [scaledSite, scaledSite, ← smul_add]
      congr 1
      ext j
      simp [siteToSpace]
    · rw [scaledSite, scaledSite, ← smul_sub]
      congr 1
      ext j
      simp [siteToSpace]
  have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have h1 (x : Site) : |smoothed R (unitSource ε R q) x| ≤ 109 * ν := by
    have h2 (k : Fin 3) : |unitSource ε R q (x + Pi.single k 1) + unitSource ε R q (x - Pi.single k 1) - 2 * unitSource ε R q x| ≤ ν * (9 * R⁻¹ ^ 2) := by
      simp only [unitSource, ← hν, (hadd x k).1, (hadd x k).2]
      have h3 := second_diff_le hq.contDiff (fun z => hasJet_unitTest hq z) (scaledSite R x) (h k)
      rw [hh] at h3
      calc _ = ν * |q (scaledSite R x + h k) + q (scaledSite R x - h k) - 2 * q (scaledSite R x)| := by
            rw [← abs_of_pos hν0, ← abs_mul, abs_of_pos hν0]
            congr 1
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hν0.le
    have h3 : |lapDiff (unitSource ε R q) x| ≤ 3 * (ν * (9 * R⁻¹ ^ 2)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h2 k).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h4 : |unitSource ε R q x| ≤ ν := by
      rw [unitSource, ← hν, abs_mul, abs_of_pos hν0]
      exact mul_le_of_le_one_right hν0.le (unitTest_abs_le hq _)
    rw [smoothed]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]
    calc _ ≤ ν + 4 * R ^ 2 * (3 * (ν * (9 * R⁻¹ ^ 2))) := by gcongr
      _ = _ := by field_simp; norm_num
  have h2 (x : Site) (hx : 2 < ‖scaledSite R x - a‖) : smoothed R (unitSource ε R q) x = 0 := by
    have h3 (y : Space) (hy : ‖y - scaledSite R x‖ ≤ 1) : q y = 0 := hq.eq_zero y (by
      have := norm_sub_le_norm_sub_add_norm_sub (scaledSite R x) y a
      rw [norm_sub_rev (scaledSite R x) y] at this
      linarith)
    have h4 (k : Fin 3) : q (scaledSite R x + h k) = 0 ∧ q (scaledSite R x - h k) = 0 := by
      constructor
      · exact h3 _ (by rw [add_sub_cancel_left, hh]; exact hi)
      · exact h3 _ (by rw [sub_sub_cancel_left, norm_neg, hh]; exact hi)
    have h5 : q (scaledSite R x) = 0 := h3 _ (by simp)
    simp only [smoothed, lapDiff, unitSource, (hadd x _).1, (hadd x _).2, (h4 _).1, (h4 _).2, h5]
    simp
  have h3 (x : Site) : smoothed R (unitSource ε R q) x ^ 2 ≤ 109 ^ 2 * 81 * ν ^ 2 * ((1 + ‖scaledSite R x - a‖) ^ 4)⁻¹ := by
    by_cases hx : 2 < ‖scaledSite R x - a‖
    · rw [h2 x hx, zero_pow two_ne_zero]
      positivity
    · have h4 : (1 + ‖scaledSite R x - a‖) ^ 4 ≤ 81 := (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (3 : ℝ)) 4).trans_eq (by norm_num)
      have h5 : 1 ≤ 81 * ((1 + ‖scaledSite R x - a‖) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div₀ (by positivity)]
        exact h4
      calc _ = |smoothed R (unitSource ε R q) x| ^ 2 := (sq_abs _).symm
        _ ≤ (109 * ν) ^ 2 * 1 := by rw [mul_one]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 x) 2
        _ ≤ (109 * ν) ^ 2 * (81 * ((1 + ‖scaledSite R x - a‖) ^ 4)⁻¹) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
  refine (sum_le_sum fun x _ => h3 x).trans ?_
  rw [← mul_sum]
  calc _ ≤ 109 ^ 2 * 81 * ν ^ 2 * (C * R ^ 3) := mul_le_mul_of_nonneg_left (hsum R hR a F) (by positivity)
    _ = 109 ^ 2 * 81 * C * (ν ^ 2 * R ^ 3) := by ring
    _ = _ := by rw [hν2]

/-- **The bilinear form along two unit tests.** -/
theorem exists_form_bound : ∃ C : ℝ, 0 < C ∧ ∀ {ε R K : ℝ} {b : Site → ℝ}, 1 ≤ R → 0 ≤ K → Summable b → (∀ x, b (-x) = b x) → (∀ p ∈ brillouinZone, |wave b p| ≤ K * (1 + R * ‖p‖) ^ 4) → ∀ {a a' : Space} {q q' : Space → ℝ}, IsUnitTest a q → IsUnitTest a' q' →
    |∑' x, unitSource ε R q x * ∑' y, unitSource ε R q' y * b (y - x)| ≤ C * K * R ^ (-alphaExp ε) := by
  obtain ⟨C, hC, hsq⟩ := exists_square_sum
  refine ⟨4 * C + 1, by positivity, fun {ε R K b} hR hK hb hb' hw {a a' q q'} hq hq' => ?_⟩
  have hR0 : 0 < R := by linarith
  have hu : (unitSource ε R q).support.Finite := Transfer.finite_unitSource hR0 (unitTest_compact hq)
  have hv : (unitSource ε R q').support.Finite := Transfer.finite_unitSource hR0 (unitTest_compact hq')
  set u := unitSource ε R q
  set v := unitSource ε R q'
  have hS (w : Site → ℝ) (hw : w.support.Finite) (x : Site) (hx : x ∉ hw.toFinset) : w x = 0 := by simpa using hx
  have hLu := finite_smoothed R hu
  have hLv := finite_smoothed R hv
  rw [form_mean hb hb' (hS u hu) (hS v hv)]
  have c1 := continuous_transforms (hS u hu)
  have c2 := continuous_transforms (hS v hv)
  have c3 := continuous_transforms (hS _ hLu)
  have c4 := continuous_transforms (hS _ hLv)
  let H (p : Space) : ℝ := 2 * K * ((wave (smoothed R u) p ^ 2 + sineWave (smoothed R u) p ^ 2) + (wave (smoothed R v) p ^ 2 + sineWave (smoothed R v) p ^ 2))
  have k3 : Continuous fun p => wave (smoothed R u) p ^ 2 + sineWave (smoothed R u) p ^ 2 := (c3.1.pow 2).add (c3.2.pow 2)
  have k4 : Continuous fun p => wave (smoothed R v) p ^ 2 + sineWave (smoothed R v) p ^ 2 := (c4.1.pow 2).add (c4.2.pow 2)
  have hH : Continuous H := continuous_const.mul (k3.add k4)
  have hf : Continuous fun p => wave b p * (wave u p * wave v p + sineWave u p * sineWave v p) := (continuous_wave hb).mul ((c1.1.mul c2.1).add (c1.2.mul c2.2))
  have hle (p : Space) (hp : p ∈ brillouinZone) : |wave b p * (wave u p * wave v p + sineWave u p * sineWave v p)| ≤ H p := by
    have t0 : 0 ≤ R * ‖p‖ := by positivity
    have t1 : (R * ‖p‖) ^ 2 ≤ 4 * R ^ 2 * lapSymbol p := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left (ResponseWave.norm_sq_le hp) (sq_nonneg R)]
    have t2 : (1 + R * ‖p‖) ^ 4 ≤ 4 * (1 + 4 * R ^ 2 * lapSymbol p) ^ 2 := by
      have t3 : (1 + R * ‖p‖) ^ 2 ≤ 2 * (1 + 4 * R ^ 2 * lapSymbol p) := by linarith [sq_nonneg (1 - R * ‖p‖)]
      calc (1 + R * ‖p‖) ^ 4 = ((1 + R * ‖p‖) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + 4 * R ^ 2 * lapSymbol p)) ^ 2 := pow_le_pow_left₀ (by positivity) t3 2
        _ = _ := by ring
    have t4 : |wave u p * wave v p + sineWave u p * sineWave v p| ≤ 1 / 2 * ((wave u p ^ 2 + sineWave u p ^ 2) + (wave v p ^ 2 + sineWave v p ^ 2)) := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (wave u p - wave v p), sq_nonneg (wave u p + wave v p), sq_nonneg (sineWave u p - sineWave v p), sq_nonneg (sineWave u p + sineWave v p)]
    rw [abs_mul]
    refine (mul_le_mul ((hw p hp).trans (mul_le_mul_of_nonneg_left t2 hK)) t4 (abs_nonneg _) (by positivity)).trans_eq ?_
    simp only [H]
    rw [(transforms_smoothed R hu p).1, (transforms_smoothed R hu p).2, (transforms_smoothed R hv p).1, (transforms_smoothed R hv p).2]
    ring
  have h1 : |mean fun p => wave b p * (wave u p * wave v p + sineWave u p * sineWave v p)| ≤ mean H := by
    rw [abs_le]
    constructor
    · have h2 := mean_mono (continuous_mul_left (-1) hH) hf fun p hp => by linarith [(abs_le.1 (hle p hp)).1]
      rw [mean_const_mul] at h2
      linarith
    · exact mean_mono hf hH fun p hp => (le_abs_self _).trans (hle p hp)
  refine h1.trans ?_
  have hα : 0 ≤ R ^ (-alphaExp ε) := Real.rpow_nonneg hR0.le _
  simp only [H]
  rw [mean_const_mul, mean_add k3 k4, mean_square (hS _ hLu), mean_square (hS _ hLv)]
  calc _ ≤ 2 * K * (C * R ^ (-alphaExp ε) + C * R ^ (-alphaExp ε)) := mul_le_mul_of_nonneg_left (add_le_add (hsq hR hq _) (hsq hR hq' _)) (by positivity)
    _ = 4 * C * (K * R ^ (-alphaExp ε)) := by ring
    _ ≤ (4 * C + 1) * (K * R ^ (-alphaExp ε)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.SourceFlow
