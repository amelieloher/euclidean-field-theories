module

public import Phi44.Defs.P1.LatticeOps
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Taylor estimates for the two-momentum combination

The geometric estimate controls the tail in (e.twomomenta), paper lines
5104–5109, and the cosine series gives the lattice estimate at line 5121.
-/

open Filter Set Metric MeasureTheory
open scoped BigOperators Topology Nat NNReal ENNReal Interval

namespace Phi44.Proofs.Ratio

private theorem series_tail_le {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → E} {s : E} (hs : HasSum a s) {B q : ℝ} (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (ha : ∀ i, ‖a i‖ ≤ B * q ^ i) (n : ℕ) :
    ‖s - ∑ i ∈ Finset.range n, a i‖ ≤ 2 * B * q ^ n := by
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq]; linarith
  have hgeom : Summable (fun i : ℕ => q ^ i) := summable_geometric_of_norm_lt_one hq1
  have hmajor : Summable (fun i : ℕ => (B * q ^ n) * q ^ i) := hgeom.mul_left _
  have hle (i : ℕ) : ‖a (i + n)‖ ≤ (B * q ^ n) * q ^ i := by
    simpa only [pow_add, mul_left_comm, mul_comm, mul_assoc] using ha (i + n)
  have hnorm : Summable (fun i : ℕ => ‖a (i + n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hmajor
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  calc
    ‖∑' i : ℕ, a (i + n)‖ ≤ ∑' i : ℕ, ‖a (i + n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i : ℕ, (B * q ^ n) * q ^ i := hnorm.tsum_le_tsum hle hmajor
    _ = (B * q ^ n) * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq1]
    _ ≤ 2 * B * q ^ n := by
      have hinv : (1 - q)⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - q)]
        linarith
      calc (B * q ^ n) * (1 - q)⁻¹ ≤ (B * q ^ n) * 2 :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg hB (pow_nonneg hq _))
        _ = 2 * B * q ^ n := by ring

private theorem cauchy_mean_le {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hb : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ B) :
    (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖) ≤ B := by
  have hc (θ : ℝ) : circleMap 0 r θ ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
  have hcont : Continuous fun θ : ℝ => ‖f (circleMap 0 r θ)‖ :=
    (hf.continuousOn.comp_continuous (continuous_circleMap 0 r) hc).norm
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hi := intervalIntegral.integral_mono_on (μ := volume) hpi.le
    (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
    (fun θ _ => hb _ (hc θ))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * B) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpi.le)
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]

private theorem taylor_of_coefficients {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {radius : ℝ≥0} {B : ℝ} (hr : 0 < (radius : ℝ)) (hB : 0 ≤ B)
    (hp : HasFPowerSeriesOnBall f p 0 radius) (hcoef : ∀ i, ‖p i‖ ≤ B * (radius : ℝ)⁻¹ ^ i) :
    ∃ a : ℕ → ℂ, ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ (radius : ℝ) / 2 →
      ‖f z - ∑ i ∈ Finset.range n, a i * z ^ i‖ ≤ 2 * B * (‖z‖ / (radius : ℝ)) ^ n := by
  let a (i : ℕ) : ℂ := p i fun _ => 1
  refine ⟨a, fun n z hz => ?_⟩
  have he (i : ℕ) : p i (fun _ => z) = a i * z ^ i := by
    calc
      p i (fun _ => z) = p i (fun _ => z • (1 : ℂ)) := by simp
      _ = a i * z ^ i := by rw [ContinuousMultilinearMap.map_smul_univ, Fin.prod_const, smul_eq_mul, mul_comm]
  have hz' : z ∈ Metric.eball (0 : ℂ) radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
  have hsum : HasSum (fun i => a i * z ^ i) (f z) := by
    simpa only [zero_add, he] using hp.hasSum hz'
  have ha (i : ℕ) : ‖a i * z ^ i‖ ≤ B * (‖z‖ / (radius : ℝ)) ^ i := by
    rw [← he]
    calc
      _ ≤ ‖p i‖ * ‖z‖ ^ i := by
        simpa only [Fin.prod_const] using (p i).le_opNorm (fun _ => z)
      _ ≤ (B * (radius : ℝ)⁻¹ ^ i) * ‖z‖ ^ i := mul_le_mul_of_nonneg_right (hcoef i) (by positivity)
      _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
  exact series_tail_le hsum hB (by positivity) ((div_le_iff₀ hr).2 (by linarith)) ha n

/-- Cauchy's estimate with a geometric remainder on the closed half-disc. -/
public theorem cauchy_taylor {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hb : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ B) :
    ∃ a : ℕ → ℂ, ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ r / 2 →
      ‖f z - ∑ i ∈ Finset.range n, a i * z ^ i‖ ≤ 2 * B * (‖z‖ / r) ^ n := by
  let radius : ℝ≥0 := ⟨r, hr.le⟩
  let p := cauchyPowerSeries f 0 r
  have hp : HasFPowerSeriesOnBall f p 0 radius := hf.hasFPowerSeriesOnBall (R := radius) (show 0 < radius from hr)
  have hcoef (i : ℕ) : ‖p i‖ ≤ B * r⁻¹ ^ i := by
    have h := norm_cauchyPowerSeries_le f 0 r i
    rw [abs_of_pos hr] at h
    exact h.trans (mul_le_mul_of_nonneg_right (cauchy_mean_le hr hf hb) (by positivity))
  exact taylor_of_coefficients (radius := radius) hr hB hp hcoef

/-- A function bounded by two and bounded away from zero at the centre
has a bounded analytic reciprocal on a fixed smaller disc. -/
public theorem reciprocal_disc {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hB : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ 2) (h0 : 1 / 2 ≤ ‖f 0‖) :
    DifferentiableOn ℂ (fun z => (f z)⁻¹) (closedBall 0 (r / 16)) ∧
      ∀ z ∈ closedBall 0 (r / 16), ‖(f z)⁻¹‖ ≤ 4 := by
  obtain ⟨a, ha⟩ := cauchy_taylor hr (by norm_num : (0 : ℝ) ≤ 2) hf hB
  have ha0 : a 0 = f 0 := by
    have h := ha 1 0 (by rw [norm_zero]; positivity)
    rw [Finset.sum_range_one, pow_zero, mul_one, norm_zero, zero_div, pow_one, mul_zero] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm
  have hlower (z : ℂ) (hz : z ∈ closedBall 0 (r / 16)) : 1 / 4 ≤ ‖f z‖ := by
    have hz' : ‖z‖ ≤ r / 16 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have h := ha 1 z (by linarith)
    rw [Finset.sum_range_one, pow_zero, mul_one, pow_one, ha0] at h
    have hq : ‖z‖ / r ≤ 1 / 16 := (div_le_iff₀ hr).2 (by linarith)
    have htri := norm_sub_norm_le (f 0) (f z)
    rw [norm_sub_rev] at htri
    linarith only [h, htri, h0, hq]
  refine ⟨(hf.mono (closedBall_subset_closedBall (by linarith))).inv (fun z hz h => ?_),
    fun z hz => ?_⟩
  · have := hlower z hz
    rw [h, norm_zero] at this
    norm_num at this
  · have hl := hlower z hz
    rw [norm_inv, ← one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl)]
    linarith

private theorem symmetric_remainder {f : ℂ → ℂ} {a : ℕ → ℂ} {r B : ℝ}
    (h : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ r / 2 →
      ‖f z - ∑ i ∈ Finset.range n, a i * z ^ i‖ ≤ 2 * B * (‖z‖ / r) ^ n)
    (he : ∀ t : ℝ, f (-t : ℝ) = f t) {t : ℝ} (ht : |t| ≤ r / 2) (n : ℕ) :
    ‖f t - ((∑ i ∈ Finset.range n, a i * (t : ℂ) ^ i) +
        ∑ i ∈ Finset.range n, a i * (-(t : ℂ)) ^ i) / 2‖ ≤ 2 * B * (|t| / r) ^ n := by
  let P (z : ℂ) := ∑ i ∈ Finset.range n, a i * z ^ i
  have hn : ‖(t : ℂ)‖ = |t| := Complex.norm_real t
  have h₁ := h n (t : ℂ) (hn ▸ ht)
  have h₂ := h n (-(t : ℂ)) (by rwa [norm_neg, hn])
  rw [← Complex.ofReal_neg, he, Complex.ofReal_neg, norm_neg, hn] at h₂
  rw [hn] at h₁
  change ‖f t - (P t + P (-(t : ℂ))) / 2‖ ≤ _
  rw [show f t - (P t + P (-(t : ℂ))) / 2 =
      ((f t - P t) + (f t - P (-(t : ℂ)))) / 2 by ring, norm_div]
  norm_num only [Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num)).trans (by linarith)

private theorem eq_of_quadratic_remainders {f : ℝ → ℂ} {a b d A B : ℝ} {ν γ : ℂ}
    (hd : 0 < d)
    (hν : ∀ t : ℝ, 0 < t → t < d → ‖f t - ((a : ℂ) + ν * (t : ℂ) ^ 2)‖ ≤ A * t ^ 4)
    (hγ : ∀ t : ℝ, 0 < t → t < d → ‖f t - ((b : ℂ) + γ * (t : ℂ) ^ 2)‖ ≤ B * t ^ 4)
    (hab : a = b) : ν = γ := by
  subst b
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖ν - γ‖ ≤ (A + B) * t ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    have h₁ := hν t ht.1 ht.2
    have h₂ := hγ t ht.1 ht.2
    have htri := norm_sub_le (f t - ((a : ℂ) + γ * (t : ℂ) ^ 2))
      (f t - ((a : ℂ) + ν * (t : ℂ) ^ 2))
    rw [show f t - ((a : ℂ) + γ * (t : ℂ) ^ 2) - (f t - ((a : ℂ) + ν * (t : ℂ) ^ 2)) =
      (ν - γ) * (t : ℂ) ^ 2 by ring, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at htri
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht.1)
    nlinarith only [h₁, h₂, htri]
  have hlim : Tendsto (fun t : ℝ => (A + B) * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => (A + B) * t ^ 2) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using h
  have hle : ‖ν - γ‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hsmall
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- The real even restriction of a bounded analytic function has a uniform
sixth-order remainder after the two-momentum cancellation. -/
public theorem analytic_two_momenta {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hb : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ B)
    (he : ∀ t : ℝ, f (-t : ℝ) = f t) {ν : ℂ}
    (hq : ∃ A d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
      ‖f t - (f 0 + ν * (t : ℂ) ^ 2)‖ ≤ A * |t| ^ 4)
    {t : ℝ} (ht : |t| ≤ r / 4) :
    ‖16 * f t - f (2 * t : ℝ) - 15 * f 0 - 12 * ν * (t : ℂ) ^ 2‖ ≤ 160 * B * (|t| / r) ^ 6 := by
  obtain ⟨a, ha⟩ := cauchy_taylor hr hB hf hb
  have h₀ : a 0 = f 0 := by
    have h := ha 1 0 (by simpa only [norm_zero] using (show 0 ≤ r / 2 by positivity))
    rw [Finset.sum_range_one, pow_zero, mul_one, norm_zero, zero_div, pow_one, mul_zero] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm
  have h₄ (u : ℝ) (hu : |u| ≤ r / 2) :
      ‖f u - (f 0 + a 2 * (u : ℂ) ^ 2)‖ ≤ 2 * B * (|u| / r) ^ 4 := by
    have h := symmetric_remainder ha he hu 4
    have hpoly :
        ((∑ i ∈ Finset.range 4, a i * (u : ℂ) ^ i) +
          ∑ i ∈ Finset.range 4, a i * (-(u : ℂ)) ^ i) / 2 =
          f 0 + a 2 * (u : ℂ) ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀]
      ring
    rwa [hpoly] at h
  have h₂ : a 2 = ν := by
    obtain ⟨A, d, hd, hq⟩ := hq
    have ha' (u : ℝ) (hu : 0 < u) (hud : u < min d (r / 2)) :
        ‖(fun v : ℝ => f v - f 0) u - ((0 : ℂ) + a 2 * (u : ℂ) ^ 2)‖ ≤
          (2 * B / r ^ 4) * u ^ 4 := by
      have hh := h₄ u (by rw [abs_of_pos hu]; exact (lt_min_iff.mp hud).2.le)
      rw [abs_of_pos hu, div_pow, show 2 * B * (u ^ 4 / r ^ 4) = (2 * B / r ^ 4) * u ^ 4 by ring] at hh
      simpa only [zero_add, sub_sub] using hh
    have hq' (u : ℝ) (hu : 0 < u) (hud : u < min d (r / 2)) :
        ‖(fun v : ℝ => f v - f 0) u - ((0 : ℂ) + ν * (u : ℂ) ^ 2)‖ ≤ A * u ^ 4 := by
      simpa only [zero_add, sub_sub, abs_of_pos hu] using hq u (by rw [abs_of_pos hu]; exact (lt_min_iff.mp hud).1)
    exact eq_of_quadratic_remainders (a := 0) (b := 0) (lt_min hd (by positivity)) ha' hq' rfl
  have h₆ (u : ℝ) (hu : |u| ≤ r / 2) :
      ‖f u - (f 0 + ν * (u : ℂ) ^ 2 + a 4 * (u : ℂ) ^ 4)‖ ≤ 2 * B * (|u| / r) ^ 6 := by
    have h := symmetric_remainder ha he hu 6
    have hpoly :
        ((∑ i ∈ Finset.range 6, a i * (u : ℂ) ^ i) +
          ∑ i ∈ Finset.range 6, a i * (-(u : ℂ)) ^ i) / 2 =
          f 0 + ν * (u : ℂ) ^ 2 + a 4 * (u : ℂ) ^ 4 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀, h₂]
      ring
    rwa [hpoly] at h
  let err (u : ℝ) := f u - (f 0 + ν * (u : ℂ) ^ 2 + a 4 * (u : ℂ) ^ 4)
  have h₁ : ‖err t‖ ≤ 2 * B * (|t| / r) ^ 6 := h₆ t (by linarith)
  have h₂ : ‖err (2 * t)‖ ≤ 2 * B * (|2 * t| / r) ^ 6 :=
    h₆ (2 * t) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hscale : (|2 * t| / r) ^ 6 = 64 * (|t| / r) ^ 6 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc, mul_pow]
    norm_num
  rw [hscale] at h₂
  rw [show 16 * f t - f (2 * t : ℝ) - 15 * f 0 - 12 * ν * (t : ℂ) ^ 2 =
      16 * err t - err (2 * t) by
    dsimp only [err]
    push_cast
    ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith only [h₁, h₂]

/-- The first coordinate axis of the Brillouin zone. -/
@[expose] public def axis (t : ℝ) : Fin 4 → ℝ := Pi.single 0 t

/-- The Euclidean length along that axis. -/
public theorem euclidNorm_axis (t : ℝ) : euclidNorm (axis t) = |t| := by
  classical
  unfold euclidNorm axis
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Pi.single_eq_same, Real.sqrt_sq_eq_abs]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_pow (by decide : 2 ≠ 0)]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

/-- Restricting the lattice symbol to the first coordinate. -/
public theorem latticeSymbol_axis (t : ℝ) : latticeSymbol (axis t) = 2 * (1 - Real.cos t) := by
  classical
  unfold latticeSymbol axis
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Real.cos_zero, sub_self]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

private theorem cos_remainder (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)| ≤ 2 * |t| ^ 6 := by
  have hq : |t| ^ 2 ≤ 1 / 2 := by nlinarith [abs_nonneg t]
  have ha (i : ℕ) : ‖(-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ)‖ ≤
      1 * (|t| ^ 2) ^ i := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        pow_mul]
    have hi : (1 : ℝ) ≤ ((2 * i).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * i)
    rw [abs_of_nonneg (by positivity : 0 ≤ ((2 * i).factorial : ℝ)), one_mul,
        div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (pow_nonneg (sq_nonneg _) _) hi
  have h := series_tail_le (Real.hasSum_cos t) zero_le_one (sq_nonneg _) hq ha 3
  have hs : (∑ i ∈ Finset.range 3, (-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ)) =
      1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hs, Real.norm_eq_abs] at h
  convert h using 1
  ring

/-- The fourth-order term cancels in the lattice symbol combination at line 5121. -/
public theorem lattice_two_momenta (t : ℝ) (ht : |t| ≤ 1 / 4) :
    |16 * latticeSymbol (axis t) - latticeSymbol (axis (2 * t)) - 12 * t ^ 2| ≤ 320 * |t| ^ 6 := by
  have ht' : |2 * t| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h₁ := cos_remainder t (by linarith)
  have h₂ := cos_remainder (2 * t) ht'
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₂
  rw [show (2 * |t|) ^ 6 = 64 * |t| ^ 6 by ring] at h₂
  rw [latticeSymbol_axis, latticeSymbol_axis]
  have he : 16 * (2 * (1 - Real.cos t)) - 2 * (1 - Real.cos (2 * t)) - 12 * t ^ 2 =
      -(32 * (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24))) +
        2 * (Real.cos (2 * t) - (1 - (2 * t) ^ 2 / 2 + (2 * t) ^ 4 / 24)) := by ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end Phi44.Proofs.Ratio
