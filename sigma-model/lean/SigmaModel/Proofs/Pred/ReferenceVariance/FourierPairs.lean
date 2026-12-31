module

public import SigmaModel.Proofs.Obs.Trace.Green
public import SigmaModel.Proofs.Loc.PinLower.FoldedForm
public import SigmaModel.Defs.Pred.Matrix

/-!
# Centered Green pair formula
P2:L5455–5461. The finite Green inverse calculation generalizes
`SigmaModel/Proofs/Obs/Trace/Green.lean` in the sigma-model repository
to an absolutely summable even kernel.
-/

public section

open scoped Matrix

namespace SigmaModel.Pred

open Bg Bg.TorusGreenLemmas ObsTrace Finset

private theorem eigen_re {s : ℕ} [NeZero s] {κ : Lattice → ℝ}
    (hs : Summable (fun z => |κ z|)) (he : ∀ z, κ (-z) = κ z)
    (k x y : Site s s) :
    ∑ z, planeFold s (convKer κ) x z * (rectWave k (z - y)).re =
      formSymbol κ (torusMomentum k) * (rectWave k (x - y)).re := by
  have h := congrArg (fun v : ℂ => (v * star (rectWave k y)).re)
    (LocPin.fold_eigen hs he k x)
  simp only [planeFold, wave_sub, Finset.sum_mul, mul_assoc, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h ⊢
  exact h

private theorem wave_sum_erase {s : ℕ} [NeZero s] (x y : Site s s) :
    ∑ k ∈ univ.erase (0 : Site s s), (rectWave k (x - y)).re =
      (if x = y then (s : ℝ) * s else 0) - 1 := by
  classical
  have h := congrArg Complex.re (wave_sum (x - y))
  simp_rw [wave_symm (x - y)] at h
  rw [Complex.re_sum, ← Finset.sum_erase_add _ _ (mem_univ (0 : Site s s)), zero_wave,
    Complex.one_re] at h
  simp only [sub_eq_zero] at h
  by_cases he : x = y <;> simp [he] at h ⊢ <;> linarith

/-- The centered inverse of a fold, whenever all nonconstant symbols are nonzero. -/
theorem fold_green_left {s : ℕ} [NeZero s] {κ : Lattice → ℝ}
    (hs : Summable (fun z => |κ z|)) (he : ∀ z, κ (-z) = κ z)
    (hne : ∀ k : Site s s, k ≠ 0 → formSymbol κ (torusMomentum k) ≠ 0) :
    planeFold s (convKer κ) * greenMatrix s κ = 1 - meanMatrix (Site s s) := by
  classical
  ext x y
  let N : ℝ := (s : ℝ) * s
  have hs' : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hN : N ≠ 0 := (mul_pos hs' hs').ne'
  change (∑ z, planeFold s (convKer κ) x z * (N⁻¹ *
      ∑ k ∈ univ.erase (0 : Site s s),
        (formSymbol κ (torusMomentum k))⁻¹ * (rectWave k (z - y)).re)) =
      (1 : Matrix (Site s s) (Site s s) ℝ) x y - (Fintype.card (Site s s) : ℝ)⁻¹
  have hc : (Fintype.card (Site s s) : ℝ) = N := site_card
  rw [hc, Matrix.one_apply]
  calc
    _ = N⁻¹ * ∑ k ∈ univ.erase (0 : Site s s), (formSymbol κ (torusMomentum k))⁻¹ *
        ∑ z, planeFold s (convKer κ) x z * (rectWave k (z - y)).re := by
      calc
        _ = ∑ z, ∑ k ∈ univ.erase (0 : Site s s), N⁻¹ *
            ((formSymbol κ (torusMomentum k))⁻¹ *
              (planeFold s (convKer κ) x z * (rectWave k (z - y)).re)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = ∑ k ∈ univ.erase (0 : Site s s), ∑ z, N⁻¹ *
            ((formSymbol κ (torusMomentum k))⁻¹ *
              (planeFold s (convKer κ) x z * (rectWave k (z - y)).re)) := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = N⁻¹ * ∑ k ∈ univ.erase (0 : Site s s), (rectWave k (x - y)).re := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [eigen_re hs he, ← mul_assoc,
        inv_mul_cancel₀ (hne k (Finset.mem_erase.mp hk).1), one_mul]
    _ = _ := by
      rw [wave_sum_erase]
      by_cases he : x = y
      · rw [ite_eq_left he, ite_eq_left he]
        change N⁻¹ * (N - 1) = 1 - N⁻¹
        rw [mul_sub, inv_mul_cancel₀ hN, mul_one]
      · simp [he]

/-- The centered inverse identity implies that every null vector is constant. -/
theorem fold_kernel_constant {s : ℕ} [NeZero s] {κ : Lattice → ℝ}
    (hs : Summable (fun z => |κ z|)) (he : ∀ z, κ (-z) = κ z)
    (hne : ∀ k : Site s s, k ≠ 0 → formSymbol κ (torusMomentum k) ≠ 0)
    (hK : (planeFold s (convKer κ)).transpose = planeFold s (convKer κ))
    (f : Site s s → ℝ) (hf : planeFold s (convKer κ) *ᵥ f = 0) :
    ∃ c : ℝ, ∀ x, f x = c := by
  classical
  have h := congrArg Matrix.transpose (fold_green_left hs he hne)
  have hmean : (meanMatrix (Site s s)).transpose = meanMatrix (Site s s) := by
    ext x y
    simp [meanMatrix]
  have hGK : greenMatrix s κ * planeFold s (convKer κ) = 1 - meanMatrix (Site s s) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      green_symmetric, hK, hmean] using h
  have hz : (1 - meanMatrix (Site s s)) *ᵥ f = 0 := by
    rw [← hGK, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hz
  refine ⟨(Fintype.card (Site s s) : ℝ)⁻¹ * ∑ x, f x, fun x => ?_⟩
  have hx := congrFun hz x
  simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, meanMatrix,
    Matrix.of_apply, ← mul_sum] at hx
  exact sub_eq_zero.mp hx

/-- A difference of Green columns solves the equation for a difference of point masses. -/
theorem fold_green_pair {s : ℕ} [NeZero s] {κ : Lattice → ℝ}
    (hs : Summable (fun z => |κ z|)) (he : ∀ z, κ (-z) = κ z)
    (hne : ∀ k : Site s s, k ≠ 0 → formSymbol κ (torusMomentum k) ≠ 0)
    (x y : Site s s) :
    planeFold s (convKer κ) *ᵥ (fun z => greenMatrix s κ z x - greenMatrix s κ z y) =
      (fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)) := by
  funext z
  have hx := congrFun (congrFun (fold_green_left hs he hne) z) x
  have hy := congrFun (congrFun (fold_green_left hs he hne) z) y
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, meanMatrix,
    Matrix.of_apply] at hx hy
  simp only [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib]
  linarith

/-- The Green covariance of a pair of point masses is its Fourier cosine sum. -/
theorem green_pair_value {s : ℕ} [NeZero s] (κ : Lattice → ℝ) (x y : Site s s) :
    greenMatrix s κ x x + greenMatrix s κ y y - 2 * greenMatrix s κ x y =
      2 * (∑ k ∈ univ.erase (0 : Site s s),
        (1 - (rectWave k (x - y)).re) / formSymbol κ (torusMomentum k)) / (s : ℝ)^2 := by
  let S := univ.erase (0 : Site s s)
  let a (k : Site s s) := (formSymbol κ (torusMomentum k))⁻¹
  let r (k : Site s s) := (rectWave k (x-y)).re
  simp only [greenMatrix, sub_self, wave_zero, Complex.one_re, mul_one, div_eq_mul_inv]
  change ((s : ℝ)*s)⁻¹ * (∑ k ∈ S, a k) +
    ((s : ℝ)*s)⁻¹ * (∑ k ∈ S, a k) -
    2 * (((s : ℝ)*s)⁻¹ * ∑ k ∈ S, a k * r k) = _
  have h : (∑ k ∈ S, a k) - ∑ k ∈ S, a k * r k =
      ∑ k ∈ S, (1-r k)*a k := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  calc
    _ = 2 * (((s : ℝ)*s)⁻¹ * ((∑ k ∈ S, a k) - ∑ k ∈ S, a k * r k)) := by ring
    _ = _ := by rw [h, pow_two]; ring

end SigmaModel.Pred
