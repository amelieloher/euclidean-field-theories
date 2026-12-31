module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! Signed finite averaging estimates for L7981–L7985. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinLpLe

/-- Extend a probability-weight estimate to arbitrary real weights on a finite type. -/
theorem signed_average {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (f : ι → Ω → E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
      SpinLpLe μ p (fun q => ∑ i, c i • f i q)
        (a * Real.sqrt (∑ i, c i ^ 2) + b))
    (w : ι → ℝ) :
    SpinLpLe μ p (fun q => ∑ i, w i • f i q)
      (2 * a * Real.sqrt (∑ i, w i ^ 2) + b * ∑ i, |w i|) := by
  classical
  have positive (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
      SpinLpLe μ p (fun q => ∑ i, v i • f i q)
        (a * Real.sqrt (∑ i, v i ^ 2) + b * ∑ i, v i) := by
    let m := ∑ i, v i
    have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hv i
    by_cases hz : m = 0
    · have hvz : ∀ i, v i = 0 := by
        intro i
        have := Finset.single_le_sum (f := v) (fun i _ => hv i) (Finset.mem_univ i)
        change v i ≤ m at this
        linarith [hv i]
      simpa [hvz] using (show SpinLpLe μ p (fun _ : Ω => (0 : E)) 0 from
        SpinLpLe.zero μ p)
    have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    let c := fun i => v i / m
    have hc : ∑ i, c i = 1 := by
      change (∑ i, v i / m) = 1
      rw [← Finset.sum_div]
      exact div_self hz
    have H := (h c (fun i => div_nonneg (hv i) hm) hc).smul m
    have he : (m • (fun q => ∑ i, c i • f i q)) = (fun q => ∑ i, v i • f i q) := by
      funext q
      simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, c]
      congr 1
      ext i
      congr 1
      field_simp
    rw [he, abs_of_nonneg hm] at H
    have hs : (∑ i, c i ^ 2) = (∑ i, v i ^ 2) / m ^ 2 := by
      simp only [c, div_pow, Finset.sum_div]
    rw [hs, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq hm] at H
    convert H using 1
    dsimp [m] at *
    field_simp
  let u := fun i => max (w i) 0
  let v := fun i => max (-w i) 0
  have hu : ∀ i, 0 ≤ u i := fun i => le_max_right .. 
  have hv : ∀ i, 0 ≤ v i := fun i => le_max_right ..
  have H := (positive u hu).sub hp (positive v hv) (by positivity) (by positivity)
  have he : (fun q => ∑ i, u i • f i q) - (fun q => ∑ i, v i • f i q) =
      fun q => ∑ i, w i • f i q := by
    funext q
    simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_smul]
    congr 1
    ext i
    dsimp [u, v]
    congr 1
    by_cases hi : 0 ≤ w i
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · have hi' := le_of_not_ge hi
      simp [max_eq_right hi', max_eq_left (neg_nonneg.mpr hi')]
  rw [he] at H
  refine H.mono ?_
  have hsum : (∑ i, u i) + ∑ i, v i = ∑ i, |w i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [u, v]
    by_cases hi : 0 ≤ w i
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi]
    · have hi' := le_of_not_ge hi
      simp [max_eq_right hi', max_eq_left (neg_nonneg.mpr hi'), abs_of_nonpos hi']
  have hsq (i : ι) : u i ^ 2 ≤ w i ^ 2 ∧ v i ^ 2 ≤ w i ^ 2 := by
    dsimp [u, v]
    by_cases hi : 0 ≤ w i
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sq_nonneg]
    · have hi' := le_of_not_ge hi
      simp [max_eq_right hi', max_eq_left (neg_nonneg.mpr hi'), sq_nonneg]
  have hu' := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hsq i).1)
  have hv' := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hsq i).2)
  nlinarith only [mul_le_mul_of_nonneg_left hu' ha,
    mul_le_mul_of_nonneg_left hv' ha, congrArg (b * ·) hsum]

end SigmaModel.SpinLpLe
