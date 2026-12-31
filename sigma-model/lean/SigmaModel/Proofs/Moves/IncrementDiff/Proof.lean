module

public import SigmaModel.Statements.Moves.Increment
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! `CompactIncrementDifferences` (P2:L1732–1737): time differences of a computed increment.
The third derivative is integrated three times from `0`, which gives the Taylor bounds; the step
is `h = exp (-agr * s / 3) ≤ 1`, so the model error `C h³` costs at most a constant times `h`. -/

public section

namespace SigmaModel

namespace CompactIncrementDifferences

/-- A function vanishing at `0` with derivative bounded by `K` on `[-h, h]` is at most `K h`. -/
private theorem abs_le_of_deriv_le {F F' : ℝ → ℝ} {h K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t ∈ Set.Icc (-h) h, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc (-h) h, |F' t| ≤ K) (h0 : F 0 = 0) :
    ∀ t ∈ Set.Icc (-h) h, |F t| ≤ K * h := by
  intro t ht
  have hz : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have H := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hF x hx).hasDerivWithinAt) (fun x hx => by simpa using hF' x hx) hz ht
  simp only [h0, sub_zero, Real.norm_eq_abs] at H
  exact H.trans (mul_le_mul_of_nonneg_left (abs_le.2 ht) hK)

/-- The second order Taylor remainder at `0` of a `C³` function with third derivative at most
`C`, evaluated in `[-h, h]`. -/
private theorem remainder_le {f : ℝ → ℝ} {C h tmax : ℝ} (hC : 0 ≤ C) (hh : h < tmax)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo (-tmax) tmax))
    (h3 : ∀ t ∈ Set.Ioo (-tmax) tmax, |deriv (deriv (deriv f)) t| ≤ C) :
    ∀ t ∈ Set.Icc (-h) h,
      |f t - f 0 - deriv f 0 * t - deriv (deriv f) 0 * t ^ 2 / 2| ≤ C * h ^ 3 := by
  intro t ht
  have hh0 : 0 ≤ h := by linarith [ht.1, ht.2]
  have hsub : Set.Icc (-h) h ⊆ Set.Ioo (-tmax) tmax := Set.Icc_subset_Ioo (by linarith) hh
  have hf1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo (-tmax) tmax) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (deriv (deriv f)) (Set.Ioo (-tmax) tmax) :=
    hf1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hD : ∀ (F : ℝ → ℝ) (k : WithTop ℕ∞), k ≠ 0 → ContDiffOn ℝ k F (Set.Ioo (-tmax) tmax) →
      ∀ x ∈ Set.Icc (-h) h, HasDerivAt F (deriv F x) x := fun F k hk hF x hx =>
    ((hF.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).differentiableAt hk).hasDerivAt
  have b2 : ∀ x ∈ Set.Icc (-h) h, |deriv (deriv f) x - deriv (deriv f) 0| ≤ C * h :=
    abs_le_of_deriv_le (F' := deriv (deriv (deriv f))) hC
      (fun x hx => (hD _ 1 one_ne_zero hf2 x hx).sub_const _)
      (fun x hx => h3 x (hsub hx)) (sub_self _)
  have b1 : ∀ x ∈ Set.Icc (-h) h,
      |deriv f x - deriv f 0 - deriv (deriv f) 0 * x| ≤ C * h * h := by
    refine abs_le_of_deriv_le (F' := fun x => deriv (deriv f) x - deriv (deriv f) 0)
      (mul_nonneg hC hh0) (fun x hx => ?_) b2 (by simp)
    have := ((hD _ 2 two_ne_zero hf1 x hx).sub_const (deriv f 0)).sub
      ((hasDerivAt_id x).const_mul (deriv (deriv f) 0))
    exact this.congr_deriv (by rw [mul_one])
  have b0 : ∀ x ∈ Set.Icc (-h) h,
      |f x - f 0 - deriv f 0 * x - deriv (deriv f) 0 * x ^ 2 / 2| ≤ C * h * h * h := by
    refine abs_le_of_deriv_le
      (F' := fun x => deriv f x - deriv f 0 - deriv (deriv f) 0 * x)
      (mul_nonneg (mul_nonneg hC hh0) hh0) (fun x hx => ?_) b1 (by simp)
    have := (((hD _ 3 three_ne_zero hf x hx).sub_const (f 0)).sub
      ((hasDerivAt_id x).const_mul (deriv f 0))).sub
      (((hasDerivAt_pow 2 x).const_mul (deriv (deriv f) 0)).div_const 2)
    refine this.congr_deriv ?_
    push_cast
    ring
  exact (b0 t ht).trans_eq (by ring)

end CompactIncrementDifferences

/-- u.cpt.local-drop-test, time differences of a computed increment (P2:L1732–1737). -/
theorem CompactIncrementDifferences.proof : CompactIncrementDifferences.Stmt := by
  intro C agr tmax hC hagr _
  refine ⟨6 * C, by positivity, fun s f g hf h3 hg => ?_⟩
  intro h hh
  have hh0 : 0 < h := Real.exp_pos _
  have hh1 : h ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ agr * s := mul_nonneg hagr.le (Nat.cast_nonneg s)
    linarith
  have hcube : Real.exp (-agr * s) = h ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmem : ∀ t : ℝ, -h ≤ t → t ≤ h → |g t - (f t - f 0)| ≤ C * h ^ 3 := fun t h1 h2 =>
    hcube ▸ hg t ⟨by linarith, by linarith⟩
  have ep := abs_le.1 (hmem h (by linarith) le_rfl)
  have em := abs_le.1 (hmem (-h) le_rfl (by linarith))
  have e0 := abs_le.1 (hmem 0 (by linarith) hh0.le)
  have rp := abs_le.1 (CompactIncrementDifferences.remainder_le hC.le hh hf h3 h
    ⟨by linarith, le_rfl⟩)
  have rm := abs_le.1 (CompactIncrementDifferences.remainder_le hC.le hh hf h3 (-h)
    ⟨le_rfl, by linarith⟩)
  rw [sub_self, sub_zero] at e0
  rw [neg_sq] at rm
  have hCh : 0 ≤ C * h ^ 3 := by positivity
  constructor
  · have h2 : 0 < 2 * h := by positivity
    have key : |g h - g (-h) - deriv f 0 * (2 * h)| ≤ 6 * C * h * (2 * h) := by
      have hsq : C * h ^ 3 ≤ C * h ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0.le hh1 (by norm_num)) hC.le
      rw [abs_le]
      constructor <;> linarith [ep.1, ep.2, em.1, em.2, rp.1, rp.2, rm.1, rm.2]
    rw [div_sub' h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2, mul_comm (2 * h)]
    exact key
  · have h2 : 0 < h ^ 2 := by positivity
    have key : |g h + g (-h) - 2 * g 0 - deriv (deriv f) 0 * h ^ 2| ≤ 6 * C * h * h ^ 2 := by
      rw [abs_le]
      constructor <;>
        linarith [ep.1, ep.2, em.1, em.2, e0.1, e0.2, rp.1, rp.2, rm.1, rm.2]
    rw [div_sub' h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2, mul_comm (h ^ 2)]
    exact key

end SigmaModel
