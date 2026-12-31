module

public import Phi44Eps.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exponents of the union bound

The chaining for `weightedFieldSupremum` (`paper/phi44eps.tex`, lines 6107–6117) uses, at the scale `2⁻ʲ s` and at the site `m` of the rescaled lattice, a threshold whose
square is proportional to `tailExponent j m = (1+j) log(e + |m|_∞/2ʲ)`. The probabilities `exp(-t² tailExponent j m)` are summable over all `j` and `m` once `t² ≥ 24`,
and their sum is at most an absolute constant times `exp(-t²/2)`.
-/

public section

namespace Phi44Eps.Proofs.Suprema

/-- The exponent `(1+j) log(e + |m|_∞/2ʲ)`. -/
noncomputable def tailExponent (j : ℕ) (m : Site) : ℝ := (1 + j) * Real.log (Real.exp 1 + ‖m‖ / 2 ^ j)

theorem one_le_log {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

theorem one_le_tailExponent (j : ℕ) (m : Site) : 1 ≤ tailExponent j m := by
  have h1 : 1 ≤ Real.log (Real.exp 1 + ‖m‖ / 2 ^ j) := one_le_log (by positivity)
  have h2 : (1 : ℝ) ≤ 1 + j := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact one_le_mul_of_one_le_of_one_le h2 h1

/-- The weights `(1+|n|)⁻²`, `n ∈ ℤ`. -/
private noncomputable def weight (n : ℤ) : ℝ := ((1 + ‖n‖) ^ 2)⁻¹

private theorem weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  positivity

private theorem summable_weight : Summable weight := by
  have h : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ => 1 / (m : ℝ) ^ 2) h ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  rw [Real.norm_of_nonneg (weight_nonneg m), one_div, ← sq_abs (m : ℝ), weight, Int.norm_eq_abs]
  gcongr
  linarith

private theorem summable_site : Summable fun m : Site => ((1 + ‖m‖) ^ 6)⁻¹ := by
  have h := (summable_weight.mul_of_nonneg (summable_weight.mul_of_nonneg summable_weight weight_nonneg weight_nonneg) weight_nonneg
    fun p => mul_nonneg (weight_nonneg _) (weight_nonneg _)).comp_injective (i := fun m : Site => (m 0, m 1, m 2)) (by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h
  simp only [Function.comp_apply, weight, ← mul_inv]
  have h0 := norm_le_pi_norm m 0
  have h1 := norm_le_pi_norm m 1
  have h2 := norm_le_pi_norm m 2
  gcongr
  calc
    _ ≤ (1 + ‖m‖) ^ 2 * ((1 + ‖m‖) ^ 2 * (1 + ‖m‖) ^ 2) := by gcongr
    _ = _ := by ring

private theorem exp_tail_le (j : ℕ) (m : Site) :
    Real.exp (-(12 * tailExponent j m)) ≤ ((2 : ℝ)⁻¹) ^ j * ((1 + ‖m‖) ^ 6)⁻¹ := by
  set a := Real.exp 1 + ‖m‖ / 2 ^ j with ha
  have ha0 : 0 < a := by positivity
  have hlog : 1 ≤ Real.log a := one_le_log (by positivity)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlow : (1 + ‖m‖) / 2 ^ j ≤ a := by
    rw [add_div, ha]
    gcongr
    exact (div_le_one_of_le₀ h2 (by positivity)).trans (by linarith)
  have h1 : 7 * (j : ℝ) + 6 * Real.log a ≤ 12 * tailExponent j m := by
    unfold tailExponent
    rw [← ha]
    nlinarith
  have h7 : (2 : ℝ) ^ (7 * j) ≤ Real.exp (7 * (j : ℝ)) := by
    have := pow_le_pow_left₀ (by norm_num) he (7 * j)
    rw [← Real.exp_nat_mul] at this
    simpa using this
  have h6 : ((1 + ‖m‖) / 2 ^ j) ^ 6 ≤ Real.exp (6 * Real.log a) := by
    have := pow_le_pow_left₀ (by positivity) hlow 6
    refine this.trans_eq ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log ha0]
    exact (Real.rpow_ofNat a 6).symm
  rw [Real.exp_neg, inv_pow, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc
    2 ^ j * (1 + ‖m‖) ^ 6 = 2 ^ (7 * j) * ((1 + ‖m‖) / 2 ^ j) ^ 6 := by
      rw [div_pow, ← pow_mul, show 7 * j = j + j * 6 by ring, pow_add]
      field_simp
    _ ≤ Real.exp (7 * (j : ℝ)) * Real.exp (6 * Real.log a) := by gcongr
    _ = Real.exp (7 * (j : ℝ) + 6 * Real.log a) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 h1

private theorem summable_tail : Summable fun p : ℕ × Site => Real.exp (-(12 * tailExponent p.1 p.2)) := by
  refine Summable.of_nonneg_of_le (fun p => (Real.exp_pos _).le) (fun p => exp_tail_le p.1 p.2) ?_
  exact (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_of_nonneg summable_site
    (fun j => by positivity) fun m => by positivity

/-- The sum of all probabilities in the union bound. -/
theorem exists_tail_sum : ∃ S : ℝ, 0 ≤ S ∧ ∀ t : ℝ, 24 ≤ t ^ 2 →
    Summable (fun p : ℕ × Site => 2 * Real.exp (-(t ^ 2 * tailExponent p.1 p.2))) ∧
      ∑' p : ℕ × Site, 2 * Real.exp (-(t ^ 2 * tailExponent p.1 p.2)) ≤ S * Real.exp (-(t ^ 2 / 2)) := by
  refine ⟨∑' p : ℕ × Site, 2 * Real.exp (-(12 * tailExponent p.1 p.2)), tsum_nonneg fun p => by positivity, fun t ht => ?_⟩
  have hs := (summable_tail.mul_left 2).mul_right (Real.exp (-(t ^ 2 / 2)))
  have hle (p : ℕ × Site) : 2 * Real.exp (-(t ^ 2 * tailExponent p.1 p.2)) ≤
      2 * Real.exp (-(12 * tailExponent p.1 p.2)) * Real.exp (-(t ^ 2 / 2)) := by
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith [one_le_tailExponent p.1 p.2]
  have hs' := Summable.of_nonneg_of_le (fun p => by positivity) hle hs
  exact ⟨hs', (hs'.tsum_le_tsum hle hs).trans_eq tsum_mul_right⟩

/-- The exponent at a rounded point is comparable with the weight `log(e + |y|/s)` at the point itself. -/
theorem tailExponent_le {s r : ℝ} {j k : ℕ} {m : Site} (hs : 0 < s) (hr : 0 ≤ r) (hsK : s ≤ 2 * 2 ^ (k + j))
    (hm : ‖m‖ ≤ r / 2 ^ k + 1) : tailExponent j m ≤ 2 * (1 + j) * Real.log (Real.exp 1 + r / s) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrs : 0 ≤ r / s := by positivity
  have h1 : ‖m‖ / 2 ^ j ≤ 2 * (r / s) + 1 := by
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (r / 2 ^ k + 1) / 2 ^ j := by gcongr
      _ = r / 2 ^ (k + j) + 1 / 2 ^ j := by rw [add_div, div_div, pow_add]
      _ ≤ 2 * (r / s) + 1 := by
        refine add_le_add ?_ (div_le_one_of_le₀ h2 (by positivity))
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs]
        nlinarith
  have h2 : Real.log (Real.exp 1 + ‖m‖ / 2 ^ j) ≤ 2 * Real.log (Real.exp 1 + r / s) := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [Real.rpow_two]
    nlinarith
  unfold tailExponent
  have hj : (0 : ℝ) ≤ 1 + j := by positivity
  nlinarith

end Phi44Eps.Proofs.Suprema
