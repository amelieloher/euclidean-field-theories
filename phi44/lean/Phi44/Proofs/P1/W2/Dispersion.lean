module

public import Phi44.Defs.P1.LatticeOps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Quadratic comparison and quartic error for the lattice symbol (paper lines 3389 and 3401). -/

public noncomputable section

namespace Phi44.Proofs.W2

private theorem euclidNormSq (p : Fin 4 → ℝ) : euclidNorm p ^ 2 = ∑ i, p i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The lattice symbol is bounded above by the continuum symbol. -/
theorem latticeSymbol_le_normSq (p : Fin 4 → ℝ) : latticeSymbol p ≤ euclidNorm p ^ 2 := by
  rw [euclidNormSq, latticeSymbol, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := p i)]

/-- The lower comparison on the Brillouin zone used in paper line 3389. -/
theorem normSq_le_latticeSymbol {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) :
    4 / Real.pi ^ 2 * euclidNorm p ^ 2 ≤ latticeSymbol p := by
  rw [euclidNormSq, latticeSymbol, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp' : |p i| ≤ Real.pi := abs_le.mpr ⟨hp.1 i, hp.2 i⟩
  have h : 2 / Real.pi ^ 2 * p i ^ 2 ≤ 1 - Real.cos (p i) :=
    le_sub_comm.mp (Real.cos_le_one_sub_mul_cos_sq hp')
  calc
    _ = 2 * (2 / Real.pi ^ 2 * p i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private theorem sin_error {t : ℝ} (ht : |t| ≤ 1) : |t - Real.sin t| ≤ |t| ^ 3 / 5 := by
  have h := Real.sin_bound ht
  have h5 : |t| ^ 5 ≤ |t| ^ 3 := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]
    have hp : |t| ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hp
  calc
    |t - Real.sin t| = |(t ^ 3 / 6) - (Real.sin t - (t - t ^ 3 / 6))| := by
      congr 1
      ring
    _ ≤ |t ^ 3 / 6| + |Real.sin t - (t - t ^ 3 / 6)| := abs_sub _ _
    _ ≤ |t| ^ 3 / 5 := by
      rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      linarith [pow_nonneg (abs_nonneg t) 3]

private theorem quartic_error (x : ℝ) : x ^ 2 - 2 * (1 - Real.cos x) ≤ x ^ 4 := by
  by_cases hx : 1 ≤ |x|
  · have hs : 1 ≤ x ^ 2 := by
      rw [← sq_abs x]
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx 2
    nlinarith only [Real.cos_le_one x, mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
  · let t := x / 2
    have ht : |t| ≤ 1 := by
      rw [show t = x / 2 from rfl, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [lt_of_not_ge hx]
    have err := sin_error ht
    have hsum : |t + Real.sin t| ≤ 2 * |t| := by
      have := (abs_add_le t (Real.sin t)).trans (add_le_add_right Real.abs_sin_le_abs _)
      linarith
    have hprod := mul_le_mul err hsum (abs_nonneg _) (by positivity)
    rw [← abs_mul, show (t - Real.sin t) * (t + Real.sin t) = t ^ 2 - Real.sin t ^ 2 by ring] at hprod
    have hcos := Real.sin_sq_eq_half_sub t
    dsimp only [t] at hcos hprod
    rw [show (2 : ℝ) * (x / 2) = x by ring] at hcos
    have h4 : |x / 2| ^ 3 / 5 * (2 * |x / 2|) = x ^ 4 / 40 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have ha : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
             _ = (x ^ 2) ^ 2 := by rw [sq_abs]
             _ = x ^ 4 := by ring
      calc _ = |x| ^ 4 / 40 := by ring
           _ = _ := by rw [ha]
    rw [h4] at hprod
    linarith only [hcos, le_of_abs_le hprod, pow_nonneg (sq_nonneg x) 2,
      show 0 ≤ x ^ 4 by positivity]

/-- The quartic dispersion error in Step 3, before the change of scale. -/
theorem latticeSymbol_quartic (p : Fin 4 → ℝ) :
    |latticeSymbol p - euclidNorm p ^ 2| ≤ euclidNorm p ^ 4 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (latticeSymbol_le_normSq p)), neg_sub,
    show euclidNorm p ^ 4 = (euclidNorm p ^ 2) ^ 2 by ring, euclidNormSq,
    latticeSymbol, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 4, p i ^ 4 := Finset.sum_le_sum fun i _ => quartic_error (p i)
    _ = ∑ i : Fin 4, (p i ^ 2) ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

end Phi44.Proofs.W2
