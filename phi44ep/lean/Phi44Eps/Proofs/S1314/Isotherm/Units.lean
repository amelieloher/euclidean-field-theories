module

public import Phi44Eps.Statements.S1314.Isotherm
import Phi44Eps.Proofs.S1314.Magnetisation.Cutoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The magnetisation in units of `r = h^{-2/(3+α)}`

Paper `paper/phi44eps.tex`, lines 4844–4852: the powers of `r` and `n` in the comparison with the cutoff at `R = nr`, the passage to the common limit, and the size of `M_*` from that of `g_*`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Isotherm

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- If `F` is close to `G n` with an error `e n → 0`, and each `G n` converges to `a n`, then `a` and `F` converge to the same limit. -/
theorem exists_common_limit {l : Filter ℝ} [l.NeBot] {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {a e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hG : ∀ n, 1 ≤ n → Tendsto (G n) l (𝓝 (a n))) (hF : ∀ n, 1 ≤ n → ∀ᶠ h in l, |F h - G n h| ≤ e n) :
    ∃ L, Tendsto a atTop (𝓝 L) ∧ Tendsto F l (𝓝 L) := by
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun η hη => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually_lt_const (half_pos hη))
    refine ⟨max N 1, fun n hn => ?_⟩
    have hN1 : 1 ≤ max N 1 := le_max_right _ _
    have h1 : |a n - a (max N 1)| ≤ e n + e (max N 1) := by
      refine le_of_tendsto ((hG n (hN1.trans hn)).sub (hG _ hN1)).abs ?_
      filter_upwards [hF n (hN1.trans hn), hF _ hN1] with h h2 h3
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith
    rw [Real.dist_eq]
    linarith [hN n ((le_max_left _ _).trans hn), hN (max N 1) (le_max_left _ _)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  have h3 : 0 < η / 3 := by positivity
  obtain ⟨n, h1, h2, hn⟩ := ((he.eventually_lt_const h3).and ((Metric.tendsto_nhds.1 hL _ h3).and (eventually_ge_atTop 1))).exists
  filter_upwards [hF n hn, Metric.tendsto_nhds.1 (hG n hn) _ h3] with h h4 h5
  rw [Real.dist_eq] at h2 h5 ⊢
  rw [abs_le] at h4
  rw [abs_lt] at h2 h5 ⊢
  constructor <;> linarith

/-- The bound of the amplitude, from e.magn.isotherm at the fixed point and `g_* = 2π²ε/9 + O(ε²)` (line 4852). -/
theorem amplitude_bound {M G C D : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hD : 0 ≤ D) (hDε : D * ε ≤ 1) (hC : 0 ≤ C) (hG : 0 < G)
    (hGε : |G - 2 * Real.pi ^ 2 / 9 * ε| ≤ D * ε ^ 2) (hM : |M * G ^ (1 / 3 : ℝ) - 1| ≤ C * G ^ (1 / 6 : ℝ)) :
    |M / (9 / (2 * Real.pi ^ 2 * ε)) ^ (1 / 3 : ℝ) - 1| ≤ (4 * C + D) * ε ^ (1 / 6 : ℝ) := by
  set A : ℝ := 2 * Real.pi ^ 2 / 9 * ε with hA
  have hpi : 9 < Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hpi' : Real.pi ^ 2 < 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_gt_three]
  have hA2 : 2 * ε ≤ A := by rw [hA]; nlinarith only [hpi, h0]
  have hA3 : A ≤ 20 / 9 * ε := by rw [hA]; nlinarith only [hpi', h0]
  have hA0 : 0 < A := by linarith
  -- `t³ = g_*/(2π²ε/9)`
  obtain ⟨t, ht, htG⟩ : ∃ t : ℝ, 0 < t ∧ G / A = t ^ 3 := ⟨(G / A) ^ (1 / 3 : ℝ), by positivity, by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num⟩
  have hx : |t ^ 3 - 1| ≤ D * ε / 2 := by
    have e : t ^ 3 - 1 = (G - A) / A := by rw [← htG]; field_simp
    rw [e, abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    refine hGε.trans ?_
    calc D * ε ^ 2 = D * ε / 2 * (2 * ε) := by ring
      _ ≤ D * ε / 2 * A := mul_le_mul_of_nonneg_left hA2 (by positivity)
  have hx' := abs_le.1 hx
  have ht2 : 1 / 2 ≤ t := by
    by_contra h
    have h3 : t ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ ht.le (not_le.1 h).le 3
    linarith [hx'.1]
  have ht1 : |t - 1| ≤ D * ε / 2 := by
    refine le_trans ?_ hx
    have e : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
    rw [e, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) ((by nlinarith only [ht] : 1 ≤ t ^ 2 + t + 1).trans (le_abs_self _))
  have hGt : G ^ (1 / 3 : ℝ) = t * A ^ (1 / 3 : ℝ) := by
    have e : G = t ^ 3 * A := by rw [← htG]; field_simp
    rw [e, Real.mul_rpow (by positivity) hA0.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hG6 : G ^ (1 / 6 : ℝ) ≤ 2 * ε ^ (1 / 6 : ℝ) := by
    have h2 : G ≤ 2 ^ (6 : ℝ) * ε := by
      have h3 : G = t ^ 3 * A := by rw [← htG]; field_simp
      have h4 : t ^ 3 ≤ 2 := by linarith [hx'.2]
      have h5 : t ^ 3 * A ≤ 2 * A := mul_le_mul_of_nonneg_right h4 hA0.le
      norm_num
      linarith
    refine (Real.rpow_le_rpow hG.le h2 (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) h0.le, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hε6 : ε ≤ ε ^ (1 / 6 : ℝ) := Real.self_le_rpow_of_le_one h0.le h1 (by norm_num)
  have hinv : 9 / (2 * Real.pi ^ 2 * ε) = A⁻¹ := by rw [hA]; field_simp
  have hA' : 0 < A ^ (1 / 3 : ℝ) := by positivity
  have e : M / (9 / (2 * Real.pi ^ 2 * ε)) ^ (1 / 3 : ℝ) - 1 = ((M * G ^ (1 / 3 : ℝ) - 1) - (t - 1)) / t := by
    rw [hinv, Real.inv_rpow hA0.le, hGt]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  have h6 : |(M * G ^ (1 / 3 : ℝ) - 1) - (t - 1)| ≤ C * (2 * ε ^ (1 / 6 : ℝ)) + D * ε ^ (1 / 6 : ℝ) / 2 := by
    refine (abs_sub _ _).trans (add_le_add (hM.trans (mul_le_mul_of_nonneg_left hG6 hC)) (ht1.trans ?_))
    linarith [mul_le_mul_of_nonneg_left hε6 hD]
  refine h6.trans ?_
  have h7 : 0 ≤ (4 * C + D) * ε ^ (1 / 6 : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left ht2 h7]

/-- `h^{-2/(3+α)} → ∞` as `h ↓ 0`. -/
theorem tendsto_length (h0 : 0 < ε) : Tendsto (fun h : ℝ => h ^ (-(2 / (3 + alphaExp ε)))) (𝓝[>] 0) atTop := by
  have h3 : 0 < 2 / (3 + alphaExp ε) := by unfold alphaExp; positivity
  exact tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos h3)

/-- The magnetisation with the cutoff at the length `R = nr`, `r = h^{-2/(3+α)}`, in units of `r` (line 4848). -/
theorem cut_eq (h0 : 0 < ε) {h r ν : ℝ} (hh : 0 < h) (hν : 0 < ν) (hr : r = h ^ (-(2 / (3 + alphaExp ε)))) :
    h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g lam (cutKernel ε (ν * r)) h =
      ν ^ (-((3 - alphaExp ε) / 2)) * ((ν * r) ^ ((3 - alphaExp ε) / 2) *
        magnetisation ε g lam (cutKernel ε (ν * r)) (fieldAtLength ε (ν * r) (ν ^ ((3 + alphaExp ε) / 2)))) := by
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hh _
  have h1 : fieldAtLength ε (ν * r) (ν ^ ((3 + alphaExp ε) / 2)) = h := by
    rw [← fieldAtLength_one h0.le hh hr, fieldAtLength, fieldAtLength, Real.mul_rpow hν.le hr0.le, mul_right_comm, ← Real.rpow_add hν]
    simp
  have h2 : r ^ ((3 - alphaExp ε) / 2) = h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) := by
    rw [Real.rpow_neg hh.le, ← rpow_length_eq h0.le hh hr, Real.rpow_neg hr0.le, inv_inv]
  rw [h1, ← h2, Real.mul_rpow hν.le hr0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The interaction beyond the length `R = nr` contributes at most `d₁ n^{-α}` times the square of the magnetisation, in units of `r` (line 4844). -/
theorem cut_close (h0 : 0 < ε) (h1 : ε ≤ 1 / 5) (hgb : IsFerroParam g (-lam)) {h r ν : ℝ} (hh : 0 < h) (hν : 0 < ν) (hr : r = h ^ (-(2 / (3 + alphaExp ε)))) :
    |h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g lam 0 h -
        h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g lam (cutKernel ε (ν * r)) h| ≤
      (h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g lam 0 h) ^ 2 * (cutMass ε 1 * ν ^ (-alphaExp ε)) := by
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hh _
  obtain ⟨-, -, hm, hm', a, b⟩ := uniformFieldMagnetisationCutoff ε h0.le h1 g lam hgb (ν * r) h (mul_pos hν hr0) hh
  obtain ⟨c, d⟩ := magnetisation_sub_le hm hm' a b
  have h2 : h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) = r ^ ((3 - alphaExp ε) / 2) := by
    rw [Real.rpow_neg hh.le, ← rpow_length_eq h0.le hh hr, Real.rpow_neg hr0.le, inv_inv]
  have h3 : h = r ^ (-((3 + alphaExp ε) / 2)) := by
    rw [← fieldAtLength_one h0.le hh hr, fieldAtLength, mul_one]
  -- all powers of `r` cancel
  have h4 : r ^ ((3 - alphaExp ε) / 2) * (cutMass ε (ν * r) / h) = (r ^ ((3 - alphaExp ε) / 2)) ^ 2 * (cutMass ε 1 * ν ^ (-alphaExp ε)) := by
    have h5 : r ^ (-alphaExp ε) = r ^ ((3 - alphaExp ε) / 2) * h := by
      rw [h3, ← Real.rpow_add hr0]
      congr 1
      ring
    rw [cutMass, cutMass, Real.one_rpow, Real.mul_rpow hν.le hr0.le, h5]
    field_simp
  rw [h2, ← mul_sub, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 c))]
  refine (mul_le_mul_of_nonneg_left d (by positivity)).trans_eq ?_
  rw [← mul_assoc, h4]
  ring

end Isotherm

end Phi44Eps.Proofs
