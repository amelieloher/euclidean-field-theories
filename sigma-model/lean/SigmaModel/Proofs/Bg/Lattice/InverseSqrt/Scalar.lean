module

public import SigmaModel.Statements.Bg.Lattice.InverseSqrtPolynomial
public import Mathlib.Data.Nat.Choose.Central

/-! # InverseSqrtPolynomial
Scalar inverse-root polynomials for the precision interval at L3906–L3910.
-/

public section

namespace SigmaModel.Bg

private theorem inverseSqrtCoeff_pos_le_one (k : ℕ) : 0 < invSqrtCoeff k ∧ invSqrtCoeff k ≤ 1 := by
  change 0 < (k.centralBinom : ℝ) / 4 ^ k ∧ (k.centralBinom : ℝ) / 4 ^ k ≤ 1
  constructor
  · exact div_pos (by exact_mod_cast k.centralBinom_pos) (by positivity)
  · rw [div_le_one (by positivity)]
    exact_mod_cast k.centralBinom_le_four_pow

private theorem coeff_half (k : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) k = invSqrtCoeff k := by
  induction k with
  | zero => simp [invSqrtCoeff]
  | succ k ih =>
      have step (n : ℕ) :
          (n.factorial : ℝ) * Ring.multichoose (1 / 2 : ℝ) n =
            (ascPochhammer ℕ n).smeval (1 / 2 : ℝ) := by
        rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
      have h := step (k + 1)
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← step, ih] at h
      have hc : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
          2 * ((k.centralBinom : ℝ) * (2 * k + 1)) := by
        exact_mod_cast (Nat.succ_mul_centralBinom_succ k).trans (by ring)
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
      change _ = ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1)
      have hm : Ring.multichoose (1 / 2 : ℝ) (k + 1) =
          invSqrtCoeff k * (1 / 2 + k) / (k + 1) := by
        apply (eq_div_iff hk').2
        apply mul_left_cancel₀ hk
        simpa only [Nat.cast_id, nsmul_eq_mul, pow_one, pow_zero, mul_one,
          mul_assoc, mul_left_comm, mul_comm] using h
      rw [hm, invSqrtCoeff, pow_succ]
      change (k.centralBinom : ℝ) / _ * _ / _ = _
      field_simp
      linarith only [hc]

private theorem coeff_hasSum {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    HasSum (fun k : ℕ => invSqrtCoeff k * u ^ k) (Real.sqrt (1 - u))⁻¹ := by
  have hb : u ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg hu] using hu'
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hb
  have he (k : ℕ) : Ring.multichoose (2⁻¹ : ℝ) k = invSqrtCoeff k := by
    simpa only [one_div] using coeff_half k
  simpa only [zero_add, Real.sqrt_eq_rpow, one_div, ← Ring.multichoose_eq, he,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs

private theorem coeff_partial_tail {u q : ℝ} (hu : 0 ≤ u) (huq : u ≤ q) (hq : q < 1)
    (N : ℕ) :
    let p := ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * u ^ k
    1 ≤ p ∧ 0 ≤ (Real.sqrt (1 - u))⁻¹ - p ∧
      (Real.sqrt (1 - u))⁻¹ - p ≤ q ^ (N + 1) / (1 - q) := by
  dsimp only
  have hs := (hasSum_nat_add_iff' (N + 1)).mpr (coeff_hasSum hu (huq.trans_lt hq))
  have hp : ∀ k : ℕ, 0 ≤ invSqrtCoeff k * u ^ k := fun k =>
    mul_nonneg (inverseSqrtCoeff_pos_le_one k).1.le (pow_nonneg hu k)
  refine ⟨?_, ?_, ?_⟩
  · simpa [invSqrtCoeff] using
      (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  · rw [← hs.tsum_eq]
    exact tsum_nonneg fun k => hp _
  · let qn := q ^ (N + 1)
    have hg := (hasSum_geometric_of_lt_one (hu.trans huq) hq).mul_left qn
    rw [← hs.tsum_eq, div_eq_mul_inv, ← hg.tsum_eq]
    refine hs.summable.tsum_le_tsum (fun k => ?_) hg.summable
    calc
      _ ≤ u ^ (k + (N + 1)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (inverseSqrtCoeff_pos_le_one _).2 (pow_nonneg hu _)
      _ ≤ qn * q ^ k := by
        dsimp only [qn]
        rw [← pow_add, Nat.add_comm k (N + 1)]
        exact pow_le_pow_left₀ hu huq _

theorem InverseSqrtPolynomial.proof : InverseSqrtPolynomial.Stmt := by
  refine ⟨inverseSqrtCoeff_pos_le_one, ?_⟩
  intro c C hc hcC
  have hC := hc.trans_le hcC
  let q := max (1 - c / C) (1 / 2)
  have hq0 : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hq1 : q < 1 := max_lt (by linarith [div_pos hc hC]) (by norm_num)
  refine ⟨2 / (1 - q), q, by positivity, hq0, hq1, ?_⟩
  intro N x hx hxC r
  let u := 1 - x / C
  have hu : 0 ≤ u := sub_nonneg.mpr ((div_le_one hC).2 hxC)
  have huq : u ≤ q := (sub_le_sub_left (div_le_div_of_nonneg_right hx hC.le) _).trans
    (le_max_left _ _)
  let s := Real.sqrt (1 - u)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.2 (huq.trans_lt hq1))
  have hs1 : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [hu])
  let p := ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * u ^ k
  obtain ⟨hp, htail, htail'⟩ := coeff_partial_tail hu huq hq1 N
  change 1 ≤ p at hp
  change 0 ≤ s⁻¹ - p at htail
  change s⁻¹ - p ≤ q ^ (N + 1) / (1 - q) at htail'
  have hx' : x = C * (1 - u) := by dsimp only [u]; field_simp; ring
  have hsx : Real.sqrt x = Real.sqrt C * s := by
    rw [hx', Real.sqrt_mul hC.le]
  have hr : r = (Real.sqrt C)⁻¹ * p := rfl
  have hsp : s * p ≤ 1 := by
    simpa [hs.ne', mul_comm s] using mul_le_mul_of_nonneg_left (sub_nonneg.mp htail) hs.le
  have hres : x * r ^ 2 = (s * p) ^ 2 := by
    rw [hr, mul_pow, inv_pow, Real.sq_sqrt hC.le, hx', mul_pow,
      show s ^ 2 = 1 - u from Real.sq_sqrt (sub_pos.mpr (huq.trans_lt hq1)).le]
    field_simp
  refine ⟨by rw [hr]; exact mul_pos (by positivity) (zero_lt_one.trans_le hp),
    ?_, ?_⟩
  · rw [hr, hsx, mul_inv]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp htail) (by positivity)
  · have hsp0 : 0 ≤ s * p := mul_nonneg hs.le (zero_le_one.trans hp)
    have he : 1 - s * p = s * (s⁻¹ - p) := by
      rw [mul_sub, mul_inv_cancel₀ hs.ne']
    have he' : 1 - s * p ≤ q ^ (N + 1) / (1 - q) := by
      rw [he]
      exact (mul_le_of_le_one_left htail hs1).trans htail'
    rw [hres, abs_of_nonpos (sub_nonpos.mpr (by nlinarith only [hsp0, hsp]))]
    linarith only [he', sq_nonneg (s * p - 1),
      show 2 / (1 - q) * q ^ (N + 1) = 2 * (q ^ (N + 1) / (1 - q)) by ring]

end SigmaModel.Bg
