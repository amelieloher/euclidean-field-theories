module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S8b.Coef.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar bounds in the mass comparison of Proposition 8.12

The estimate for the long line uses the stop schedule. The cubic and quadratic
decreases preserve a small error when one factor has exponential decay, as in
paper lines 2166–2168.
-/

namespace Phi44.Proofs

/-- At the scheduled mass, the error factor in `e.longline` is bounded by the
ratio of the current block scale to the stop scale. -/
public theorem coef_scheduled_longline (h : ReferenceSymbols.Stmt)
    (b : ℕ) [NeZero b] :
    ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
      ∀ (s : Stop b θ M) (m : ℕ), m ≤ s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let N := levelSide Q b M m
      ∀ x : TorusSite N,
        |refCov b m N ν (s.sched m) 0 x - refCovZ4 b m ν (torusLift x)| ≤
          C * (1 + torusDist 0 x) * ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  obtain ⟨_c, _hc, C, hC, h⟩ := h
  refine ⟨5 * C, by positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν N x
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := s.three_le_b; omega)
  have ht : s.sched m ≤ 1 :=
    (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb (by omega))).trans (s.upper.trans hθ)
  have hN : Even N := hQ.2.2.1.mul_right _
  have hx := (h b s.three_le_b s.odd_b m ν hν).2.2.2.2 N hN (s.sched m) ⟨s.sched_pos m, ht⟩
  have hS := coef_longline_schedule s hQ hθ hm
  have hpos : 0 ≤ C * (1 + torusDist (0 : TorusSite N) x) :=
    mul_nonneg hC.le (add_nonneg zero_le_one (Real.sqrt_nonneg _))
  exact (hx.2 x).trans ((mul_le_mul_of_nonneg_left hS hpos).trans_eq (by ring))

/-- The factor left after taking out the first covariance drop. -/
private def coef_power_complement (k : ℕ) (u v : ℝ) : ℝ :=
  if k = 2 then u + v else u ^ 2 + u * v + v ^ 2

private theorem coef_complement_bound {B u v : ℝ} (hB : 0 ≤ B)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (k : ℕ) (hk : k = 2 ∨ k = 3) :
    |coef_power_complement k u v| ≤ 3 * B ^ (k - 1) := by
  rcases hk with rfl | rfl
  · exact (abs_add_le _ _).trans (by norm_num; linarith)
  · change |u ^ 2 + u * v + v ^ 2| ≤ _
    have h1 : |u ^ 2 + u * v| ≤ B ^ 2 + B ^ 2 := (abs_add_le _ _).trans
      (add_le_add (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu _) (by
        rw [abs_mul, pow_two]; exact mul_le_mul hu hv (abs_nonneg _) hB))
    have h2 : |v ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv _
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num; ring))

private theorem coef_complement_difference {B d u v u' v' : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (hu' : |u'| ≤ B) (hv' : |v'| ≤ B)
    (hdu : |u - u'| ≤ d) (hdv : |v - v'| ≤ d)
    (k : ℕ) (hk : k = 2 ∨ k = 3) :
    |coef_power_complement k u v - coef_power_complement k u' v'| ≤ 6 * d * B ^ (k - 2) := by
  rcases hk with rfl | rfl
  · change |u + v - (u' + v')| ≤ _
    rw [show u + v - (u' + v') = (u - u') + (v - v') by ring]
    exact (abs_add_le _ _).trans (by norm_num; linarith)
  · change |u ^ 2 + u * v + v ^ 2 - (u' ^ 2 + u' * v' + v' ^ 2)| ≤ _
    have hpow (x y : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) (hxy : |x - y| ≤ d) :
        |x ^ 2 - y ^ 2| ≤ 2 * d * B := by
      rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
      have hs : |x + y| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
      exact (mul_le_mul hxy hs (abs_nonneg _) hd).trans_eq (by ring)
    have hprod : |u * v - u' * v'| ≤ 2 * d * B := by
      rw [show u * v - u' * v' = (u - u') * v + u' * (v - v') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_mul hdu hv (abs_nonneg _) hd
      have h₂ := mul_le_mul hu' hdv (abs_nonneg _) hB
      linarith
    rw [show u ^ 2 + u * v + v ^ 2 - (u' ^ 2 + u' * v' + v' ^ 2) =
      ((u ^ 2 - u' ^ 2) + (u * v - u' * v')) + (v ^ 2 - v' ^ 2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (hpow u u' hu hu' hdu) hprod)) (hpow v v' hv hv' hdv)).trans_eq (by norm_num; ring))

/-- Changing the first drop and the two long lines changes a quadratic or cubic
drop by the sum of the three errors after multiplication by the other bounds. -/
public theorem coef_power_drop_difference {B d E e u v u' v' : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (hu' : |u'| ≤ B) (hv' : |v'| ≤ B)
    (hdu : |u - u'| ≤ d) (hdv : |v - v'| ≤ d)
    (hdrop : |u' - v'| ≤ E) (hdiff : |(u - v) - (u' - v')| ≤ e)
    (k : ℕ) (hk : k = 2 ∨ k = 3) :
    |(u ^ k - v ^ k) - (u' ^ k - v' ^ k)| ≤ e * (3 * B ^ (k - 1)) + E * (6 * d * B ^ (k - 2)) := by
  have hfac (x y : ℝ) : x ^ k - y ^ k = (x - y) * coef_power_complement k x y := by
    rcases hk with rfl | rfl <;> norm_num [coef_power_complement] <;> ring
  rw [hfac u v, hfac u' v', show (u - v) * coef_power_complement k u v -
    (u' - v') * coef_power_complement k u' v' =
    ((u - v) - (u' - v')) * coef_power_complement k u v +
    (u' - v') * (coef_power_complement k u v - coef_power_complement k u' v') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hdiff (coef_complement_bound hB hu hv k hk) (abs_nonneg _) he)
    (mul_le_mul hdrop (coef_complement_difference hB hd hu hv hu' hv' hdu hdv k hk) (abs_nonneg _) hE)

end Phi44.Proofs
