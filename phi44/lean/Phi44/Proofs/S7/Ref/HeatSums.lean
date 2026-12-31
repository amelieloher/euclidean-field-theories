module

public import Phi44.Defs.P1.LatticeOps
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Scalar heat-kernel sums

Paper lines 713–715. A time sum of a four-dimensional Gaussian bound
is bounded by the reciprocal squared distance, and a spatial Gaussian sum
is bounded by one plus the square of the time scale.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Summing the Gaussian heat kernel bound over positive integer times. -/
public theorem ref_heat_time_sum (u : ℝ) (hu : 0 ≤ u) :
    let f (n : ℕ) := ((n + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.exp (-u / ((n + 1 : ℕ) : ℝ))
    Summable f ∧ (∑' n, f n) ≤ 8 / (1 + u) := by
  intro f
  let g (n : ℕ) := 1 / (u + (n : ℝ) + 1)
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hterm (n : ℕ) : f n ≤ 8 * (g n - g (n + 1)) := by
    let j := ((n + 1 : ℕ) : ℝ)
    have hj : 0 < j := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hj1 : 1 ≤ j := Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le n))
    have hju : 0 < j + u := add_pos_of_pos_of_nonneg hj hu
    have hu' : 0 ≤ u / j := div_nonneg hu hj.le
    have harg : 1 + u / j ≤ 2 * Real.exp (u / j / 2) := by
      linarith only [Real.add_one_le_exp (u / j / 2)]
    have hs := pow_le_pow_left₀ (by linarith only [hu'] : 0 ≤ 1 + u / j) harg 2
    rw [mul_pow, ← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (u / j / 2) = u / j by push_cast; ring] at hs
    have hcoef : (1 + u / j) ^ 2 * j ^ 2 = (j + u) ^ 2 := by field_simp [hj.ne']
    have h₁ : f n ≤ 4 / (j + u) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hju)).mpr
      rw [← hcoef]
      change j⁻¹ ^ 2 * Real.exp (-u / j) * ((1 + u / j) ^ 2 * j ^ 2) ≤ 4
      rw [show j⁻¹ ^ 2 * Real.exp (-u / j) * ((1 + u / j) ^ 2 * j ^ 2) =
        (1 + u / j) ^ 2 * Real.exp (-(u / j)) by field_simp [hj.ne']]
      calc
        _ ≤ (2 : ℝ) ^ 2 * Real.exp (u / j) * Real.exp (-(u / j)) :=
          mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; norm_num
    have he : g n - g (n + 1) = 1 / ((j + u) * (j + u + 1)) := by
      dsimp only [g, j]
      push_cast
      field_simp
      ring
    rw [he]
    refine h₁.trans ?_
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (sq_pos_of_pos hju) (mul_pos hju (by linarith only [hju]))).mpr
    have huj : 1 ≤ j + u := by linarith only [hj1, hu]
    nlinarith only [mul_le_mul_of_nonneg_right huj hju.le]
  have hfinite (n : ℕ) : ∑ i ∈ Finset.range n, f i ≤ 8 / (1 + u) := by
    have hh := Finset.sum_le_sum (s := Finset.range n) fun i _ => hterm i
    rw [← Finset.mul_sum, Finset.sum_range_sub'] at hh
    calc
      _ ≤ 8 * (g 0 - g n) := hh
      _ ≤ 8 * g 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (hg n)) (by norm_num)
      _ = _ := by simp only [g, Nat.cast_zero, add_zero, div_eq_mul_inv]; ring
  exact ⟨summable_of_sum_range_le hf hfinite, Real.tsum_le_of_sum_range_le hf hfinite⟩

private theorem heat_exp_int_bound {η : ℝ} (hη : 0 < η) :
    let E (k : ℤ) := Real.exp (-η * |(k : ℝ)|)
    Summable E ∧ (∑' k, E k) ≤ 2 * (1 + η⁻¹) := by
  intro E
  let a := Real.exp (-η)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hg := summable_geometric_of_lt_one ha0 ha1
  have hnat : (fun k : ℕ => E k) = fun k => a ^ k := by
    funext k
    simp only [E, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), a, ← Real.exp_nat_mul]
    rw [mul_comm]
  have hneg : (fun k : ℕ => E (-(k + 1 : ℤ))) = fun k => a * a ^ k := by
    funext k
    rw [← pow_succ']
    simp only [E, Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1), a, ← Real.exp_nat_mul, Nat.cast_succ]
    rw [mul_comm]
  have hsn : Summable (fun k : ℕ => E k) := hnat.symm ▸ hg
  have hsg : Summable (fun k : ℕ => E (-(k + 1 : ℤ))) := hneg.symm ▸ hg.mul_left a
  refine ⟨hsn.of_nat_of_neg_add_one hsg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hsn hsg, hnat, hneg, tsum_mul_left,
    tsum_geometric_of_lt_one ha0 ha1]
  have hnum : (1 - a)⁻¹ ≤ 1 + η⁻¹ := by
    have h : 1 + η ≤ Real.exp η := by simpa only [add_comm 1 η] using Real.add_one_le_exp η
    have ha : a ≤ (1 + η)⁻¹ := by
      dsimp only [a]
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr ha1)).mpr
    have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + η⁻¹ by positivity)
    have hcancel : (1 + η)⁻¹ * (1 + η⁻¹) = η⁻¹ := by field_simp [hη.ne']; ring
    rw [hcancel] at hh
    nlinarith only [hh]
  calc
    _ ≤ (1 - a)⁻¹ + (1 - a)⁻¹ := add_le_add le_rfl (mul_le_of_le_one_left
      (inv_nonneg.mpr (sub_nonneg.mpr ha1.le)) ha1.le)
    _ ≤ _ := by linarith only [hnum]

private theorem heat_prod_sum {G : ℤ → ℝ} (hG : Summable G) (hG₀ : ∀ i, 0 ≤ G i) (d : ℕ) :
    Summable (fun z : Fin d → ℤ => ∏ i, G (z i)) ∧
      (∑' z : Fin d → ℤ, ∏ i, G (z i)) = (∑' i, G i) ^ d := by
  induction d with
  | zero =>
    exact ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have he (z : ℤ × (Fin d → ℤ)) (i : Fin (d + 1)) :
        e z i = Fin.cons (α := fun _ : Fin (d + 1) => ℤ) z.1 z.2 i := rfl
    have hp := hG.mul_of_nonneg ih.1 hG₀ (fun _ => Finset.prod_nonneg fun _ _ => hG₀ _)
    have hm (z : ℤ × (Fin d → ℤ)) : (∏ i, G (e z i)) = G z.1 * (∏ i, G (z.2 i)) := by
      simp only [he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine ⟨e.summable_iff.mp (hp.congr fun z => (hm z).symm), ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hm]
    rw [← hG.tsum_mul_tsum ih.1 hp, ih.2, pow_succ']

/-- The spatial Gaussian sum in four dimensions, with absolute constant. -/
public theorem ref_spatial_gaussian_sum {a : ℝ} (ha : 0 < a) :
    let G (z : Site) := Real.exp (-a * ∑ j, (z j : ℝ) ^ 2)
    Summable G ∧ (∑' z, G z) ≤ (256 * Real.exp 4) * (1 + a⁻¹ ^ 2) := by
  intro G
  let η := Real.sqrt a
  have hη : 0 < η := Real.sqrt_pos.mpr ha
  have hη2 : η ^ 2 = a := Real.sq_sqrt ha.le
  let E (z : ℤ) := Real.exp (-η * |(z : ℝ)|)
  have hE := heat_exp_int_bound hη
  have hp := heat_prod_sum hE.1 (fun _ => (Real.exp_pos _).le) 4
  have hterm (z : Site) : G z ≤ Real.exp 4 * ∏ j, E (z j) := by
    simp only [E, G, ← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Finset.mul_sum, show (4 : ℝ) = ∑ _ : Fin 4, (1 : ℝ) by norm_num,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hh := sq_nonneg (η * |(z j : ℝ)| - 1 / 2)
    rw [show (η * |(z j : ℝ)| - 1 / 2) ^ 2 =
        η ^ 2 * |(z j : ℝ)| ^ 2 - η * |(z j : ℝ)| + 1 / 4 by ring, hη2, sq_abs] at hh
    nlinarith only [hh]
  have hS : Summable G := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm
    (hp.1.mul_left _)
  refine ⟨hS, (hS.tsum_le_tsum hterm (hp.1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, hp.2]
  have hpow : (∑' i, E i) ^ 4 ≤ 256 * (1 + a⁻¹ ^ 2) := by
    have hhh := pow_le_pow_left₀ (tsum_nonneg fun _ => (Real.exp_pos _).le) hE.2 4
    refine hhh.trans ?_
    have he : 1 + η⁻¹ ≤ 2 * max 1 η⁻¹ := by
      linarith only [le_max_left 1 η⁻¹, le_max_right 1 η⁻¹]
    have hmax : (max 1 η⁻¹) ^ 4 ≤ 1 + a⁻¹ ^ 2 := by
      rcases le_total η⁻¹ 1 with h | h
      · rw [max_eq_left h, one_pow]
        linarith only [sq_nonneg a⁻¹]
      · rw [max_eq_right h, show η⁻¹ ^ 4 = a⁻¹ ^ 2 by
          rw [inv_pow, inv_pow, ← hη2, ← pow_mul]]
        linarith
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + η⁻¹) he 4
    rw [mul_pow] at h4
    rw [mul_pow]
    nlinarith only [h4, hmax]
  exact (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans_eq (by ring)

end Phi44.Proofs
