module

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The algebra of Step 4 of Lemma 8.2

Paper `paper/phi44eps.tex`, lines 2424–2435, for real numbers. `t = 𝒯(0)`, `X = χ_R`, `u = χ_R + ∑ J_R 𝒯`, `w = 𝒯₀₀[φ₊(0)²]`, `q = 𝒯₀₀[φ₊(0)⁴]`, `s = ∑_i J_R(i) 𝒯_{i0}[φ₊(0)²]`, `l = λ̄`, and `G = 1 + g`.

* `sum_le`: the sum over `i` of e.crit.parts1 for `j = 0`, multiplied by `J_R(i)`, bounds `g s`.
* `quadratic_le`: the inequality of Cauchy and Schwarz and e.crit.parts2 give `u ≤ C (1+g) 𝒯(0)` (e.crit.S).
-/

public section

namespace Phi44Eps.Proofs.InsertionMass

/-- With `p i = 𝒯_{i0}[φ₊(0)²]`, `v i = ∑_m J(-m) 𝒯(i-m)`: if `(3/2) g p + l T ≤ X + v` at every site, then `g ∑ J p ≤ |l| ∑ J T + X ∑ J + ∑ J v`. -/
theorem sum_le {ι : Type*} {J T p v : ι → ℝ} {g l X : ℝ} (hJ0 : ∀ i, 0 ≤ J i) (hT0 : ∀ i, 0 ≤ T i) (hp0 : ∀ i, 0 ≤ p i) (hg : 0 ≤ g)
    (h : ∀ i, l * T i + 3 / 2 * g * p i ≤ X + v i) (hJ : Summable J) (hJT : Summable fun i => J i * T i) (hJp : Summable fun i => J i * p i) (hJv : Summable fun i => J i * v i) :
    g * ∑' i, J i * p i ≤ |l| * ∑' i, J i * T i + X * ∑' i, J i + ∑' i, J i * v i := by
  have h1 (i : ι) : g * (J i * p i) ≤ |l| * (J i * T i) + X * J i + J i * v i := by
    have h2 := mul_le_mul_of_nonneg_left (h i) (hJ0 i)
    have h3 := mul_le_mul_of_nonneg_right (neg_abs_le l) (mul_nonneg (hJ0 i) (hT0 i))
    have h4 := mul_nonneg hg (mul_nonneg (hJ0 i) (hp0 i))
    linarith only [h2, h3, h4]
  have h5 := ((hJT.hasSum.mul_left |l|).add (hJ.hasSum.mul_left X)).add hJv.hasSum
  exact hasSum_le h1 (hJp.hasSum.mul_left g) h5

/-- The final step: `u ≤ 17 A G 𝒯(0)`. -/
theorem quadratic_le {t u w q s l g A : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) (hg : 0 ≤ g) (hA : 1 ≤ A) (hl : |l| ≤ A * (1 + g)) (hu : u = l * t + 2 * (g * w))
    (hs : g * s ≤ A * (1 + g) * (u + t)) (hq : g / 2 * q ≤ 3 * t + |l| * w + s) (hcs : w ^ 2 ≤ t * q) : u ≤ 17 * (A * (1 + g) * t) := by
  have hG : 1 ≤ 1 + g := by linarith only [hg]
  have ha : 1 ≤ A * (1 + g) := one_le_mul_of_one_le_of_one_le hA hG
  have hga : g ≤ A * (1 + g) := by nlinarith only [hA, hg]
  generalize A * (1 + g) = a at hl hs ha hga ⊢
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  set y := g * w with hy
  have hy0 : 0 ≤ y := mul_nonneg hg hw
  have h1 : u ≤ a * t + 2 * y := by
    have := mul_le_mul_of_nonneg_right ((le_abs_self l).trans hl) ht
    linarith only [this, hu]
  -- `g (g q / 2) ≤ 5 a² t + 3 a y`
  have h2 : g * (g / 2 * q) ≤ 5 * (a * (a * t)) + 3 * (a * y) := by
    have h3 := mul_le_mul_of_nonneg_left hq hg
    have h4 : g * (|l| * w) ≤ a * y := by
      rw [hy, mul_left_comm]
      exact mul_le_mul_of_nonneg_right hl hy0
    have h5 : g * t ≤ a * (a * t) := by
      refine (mul_le_mul_of_nonneg_right hga ht).trans (mul_le_mul_of_nonneg_left ?_ ha0)
      exact le_mul_of_one_le_left ht ha
    have h6 : a * (u + t) ≤ a * (a * t + 2 * y + a * t) := mul_le_mul_of_nonneg_left (add_le_add h1 (le_mul_of_one_le_left ht ha)) ha0
    linarith only [h3, h4, h5, h6, hs]
  have h7 : y ^ 2 ≤ 10 * (a * t) ^ 2 + 6 * ((a * t) * y) := by
    have h8 := mul_le_mul_of_nonneg_left hcs (sq_nonneg g)
    have h9 := mul_le_mul_of_nonneg_left h2 ht
    rw [hy, mul_pow]
    rw [hy] at h9
    linarith only [h8, h9]
  have hz : 0 ≤ a * t := mul_nonneg ha0 ht
  generalize a * t = z at h1 h7 hz ⊢
  have h10 : y ≤ 8 * z := by
    by_contra h
    rw [not_le] at h
    nlinarith only [h, h7, hz, hy0]
  linarith only [h1, h10]

end Phi44Eps.Proofs.InsertionMass
