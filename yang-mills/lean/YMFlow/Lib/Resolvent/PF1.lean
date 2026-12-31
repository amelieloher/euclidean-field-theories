module

public import Mathlib.Analysis.Matrix.Spectrum
public import YMFlow.Defs.Lattice

/-!
# YMFlow.Lib.Resolvent.PF1

For M4-M6 QuadApprox, moved unchanged except for the namespace,
from `YMFlow.M456.Proofs.LinearSolution` (`LinearSolution/Spec.lean`): `vsq v = Σ_i |v_i|²` and its basic facts;
`eig_ge`: an eigenvector of `M` not orthogonal to `x ⊥ h` has eigenvalue `≥ a` when `M h = 0` and `M ≥ a` on `h^⊥`;
`eig_pow_le`: an eigenvalue `μ` of `M` has `μ^{2n} ≤ Σ_i |Mⁿ e_i|²`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace YMFlow.Lib.Resolvent

/-- `|v|² = Σ_i |v_i|²`. -/
def vsq (v : Dir → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem vsq_nonneg (v : Dir → ℂ) : 0 ≤ vsq v := Finset.sum_nonneg fun _ _ => by positivity

theorem vsq_toLp (v : Dir → ℂ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ Dir)‖ ^ 2 = vsq v := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem re_star_dot_self (w : Dir → ℂ) : (star w ⬝ᵥ w).re = vsq w := by
  simp only [vsq, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- An eigenvector `v` of `M` (eigenvalue `μ`) with `v̄·x ≠ 0`, where `h̄·x = 0`, has `μ ≥ a`, if `M h = 0` and
`⟨w, M w⟩ ≥ a|w|²` on `h^⊥`. -/
theorem eig_ge {M : Matrix Dir Dir ℂ} {h x v : Dir → ℂ} {μ a : ℝ} (hMh : M *ᵥ h = 0)
    (hlow : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 → a * vsq w ≤ (star w ⬝ᵥ (M *ᵥ w)).re)
    (hx : star h ⬝ᵥ x = 0) (hv : M *ᵥ v = (μ : ℂ) • v) (hvx : star v ⬝ᵥ x ≠ 0) : a ≤ μ := by
  set α : ℂ := (star h ⬝ᵥ h)⁻¹ * (star h ⬝ᵥ v)
  set w : Dir → ℂ := v - α • h
  have hw : star h ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, α]
    by_cases hh : star h ⬝ᵥ h = 0
    · have : h = 0 := dotProduct_star_self_eq_zero.1 hh
      simp [this]
    · field_simp; ring
  have hMw : M *ᵥ w = (μ : ℂ) • v := by
    simp only [w, mulVec_sub, mulVec_smul, hMh, smul_zero, sub_zero, hv]
  have hwh : star w ⬝ᵥ h = 0 := by
    have := congrArg star hw
    rw [star_dotProduct, star_star, star_zero] at this
    exact this
  have hwv : star w ⬝ᵥ v = star w ⬝ᵥ w := by
    have : v = w + α • h := by simp [w]
    conv_lhs => rw [this]
    rw [dotProduct_add, dotProduct_smul, hwh, smul_zero, add_zero]
  have hq : (star w ⬝ᵥ (M *ᵥ w)).re = μ * vsq w := by
    rw [hMw, dotProduct_smul, hwv, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    exact re_star_dot_self w
  have h1 := hlow w hw
  rw [hq] at h1
  by_cases hw0 : w = 0
  · exfalso; apply hvx
    have : v = α • h := by
      have := congrArg (· + α • h) hw0
      simpa [w] using this
    rw [this, star_smul, smul_dotProduct, hx, smul_zero]
  · have hpos : 0 < vsq w := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      exact lt_of_lt_of_le (by positivity : 0 < ‖w i‖ ^ 2)
        (Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
    exact le_of_mul_le_mul_right h1 hpos

/-- An eigenvalue `μ` of `M` satisfies `μ^{2n} ≤ Σ_i |Mⁿ e_i|²`. -/
theorem eig_pow_le {M : Matrix Dir Dir ℂ} {v : Dir → ℂ} {μ : ℝ} (hv0 : v ≠ 0) (hv : M *ᵥ v = (μ : ℂ) • v)
    (n : ℕ) : μ ^ (2 * n) ≤ ∑ i, vsq ((M ^ n) *ᵥ Pi.single i 1) := by
  have hpow : (M ^ n) *ᵥ v = ((μ ^ n : ℝ) : ℂ) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul]; push_cast; ring_nf
  have hdec : (M ^ n) *ᵥ v = ∑ i, v i • ((M ^ n) *ᵥ Pi.single i 1) := by
    conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℂ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [mulVec_sum]; simp only [mulVec_smul]
  set u : Dir → (Dir → ℂ) := fun i => (M ^ n) *ᵥ Pi.single i 1
  have hn : ‖(WithLp.toLp 2 ((M ^ n) *ᵥ v) : EuclideanSpace ℂ Dir)‖ ≤
      ∑ i, ‖v i‖ * ‖(WithLp.toLp 2 (u i) : EuclideanSpace ℂ Dir)‖ := by
    rw [hdec, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [WithLp.toLp_smul, norm_smul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖)
    (fun i => ‖(WithLp.toLp 2 (u i) : EuclideanSpace ℂ Dir)‖)
  have hsq : vsq ((M ^ n) *ᵥ v) ≤ vsq v * ∑ i, vsq (u i) := by
    rw [← vsq_toLp]
    have h0 : 0 ≤ ‖(WithLp.toLp 2 ((M ^ n) *ᵥ v) : EuclideanSpace ℂ Dir)‖ := norm_nonneg _
    have h2 := pow_le_pow_left₀ h0 hn 2
    refine h2.trans (hcs.trans (le_of_eq ?_))
    simp only [vsq, vsq_toLp]
  rw [hpow] at hsq
  have hv' : vsq ((((μ ^ n : ℝ) : ℂ)) • v) = μ ^ (2 * n) * vsq v := by
    simp only [vsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hv'] at hsq
  have hpos : 0 < vsq v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact lt_of_lt_of_le (by positivity : 0 < ‖v i‖ ^ 2)
      (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [mul_comm] at hsq
  exact le_of_mul_le_mul_left hsq hpos

end YMFlow.Lib.Resolvent
