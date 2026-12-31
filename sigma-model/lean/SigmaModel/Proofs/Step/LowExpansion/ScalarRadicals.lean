module

public import SigmaModel.Proofs.Step.LowExpansion.ScalarTaylor
public import SigmaModel.Proofs.Step.LowExpansion.RadicalTaylor

/-! Identification of the two radical primitives in the formal sample
for LowExpansionParts (L1926, L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Filter
open scoped Topology

private theorem derivative_mul_vanish {f h : ℝ → ℝ} {r p q : ℕ}
    (hf : ContDiffAt ℝ r f 0) (hh : ContDiffAt ℝ r h 0)
    (hF : ∀ j ≤ r, j < p → iteratedDeriv j f 0 = 0)
    (hH : ∀ j ≤ r, j < q → iteratedDeriv j h 0 = 0) :
    ∀ j ≤ r, j < p + q → iteratedDeriv j (f * h) 0 = 0 := by
  intro j hj hj'
  rw [iteratedDeriv_mul (hf.of_le (by exact_mod_cast hj))
    (hh.of_le (by exact_mod_cast hj))]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rcases (show i < p ∨ j - i < q by omega) with hp | hq
  · rw [hF i (hi'.trans hj) hp, mul_zero, zero_mul]
  · rw [hH (j - i) (by omega) hq, mul_zero]

private theorem derivative_pow_vanish {f : ℝ → ℝ} {r p : ℕ}
    (hf : ContDiffAt ℝ r f 0) (hF : ∀ j ≤ r, j < p → iteratedDeriv j f 0 = 0)
    (k : ℕ) : ∀ j ≤ r, j < k * p → iteratedDeriv j (f ^ k) 0 = 0 := by
  induction k with
  | zero => intro j _ hj; omega
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact derivative_mul_vanish (hf.pow k) hf ih hF

namespace TaylorRealization

variable {X X' : Type} {n : ℕ} {φ : Leg X X' → Amb n} {f h : ℝ → ℝ}
  {F : Formal X X'}

theorem add_error {r : ℕ} (hf : TaylorRealization φ r f F)
    (hh : ContDiffAt ℝ r h 0) (hz : ∀ j ≤ r, iteratedDeriv j h 0 = 0) :
    TaylorRealization φ r (f + h) F := by
  refine ⟨hf.smooth.add hh, fun j hj => ?_⟩
  obtain ⟨ha, he⟩ := hf.coeff j hj
  refine ⟨ha, ?_⟩
  rw [iteratedDeriv_add (hf.smooth.of_le (by exact_mod_cast hj))
    (hh.of_le (by exact_mod_cast hj)), hz j hj, add_zero, he]

theorem compose_remainder (hf : TaylorRealization φ 7 f F)
    (hz : ∀ j < 2, iteratedDeriv j f 0 = 0)
    (P : ℝ → ℝ) (R : ℝ → ℝ) (A : Formal X X')
    (hP : TaylorRealization φ 7 (P ∘ f) A)
    (hR : ContDiffAt ℝ ⊤ R 0) (q : ℝ → ℝ)
    (heq : ∀ t, |t| < 1 / 2 → q t - P t = t ^ 4 * R t) :
    TaylorRealization φ 7 (q ∘ f) A := by
  have hf0 : f 0 = 0 := by simpa using hz 0 (by decide)
  have hR' : ContDiffAt ℝ 7 R (f 0) := by
    rw [hf0]
    exact hR.of_le le_top
  have hr : ContDiffAt ℝ 7 (R ∘ f) 0 := hR'.comp 0 hf.smooth
  have hzero : ∀ j ≤ 7, iteratedDeriv j (f ^ 4 * (R ∘ f)) 0 = 0 := by
    intro j hj
    exact derivative_mul_vanish (f := f ^ 4) (hf.smooth.pow 4) hr
      (p := 8) (q := 0)
      (derivative_pow_vanish hf.smooth (fun j _ h => hz j h) 4)
      (fun j _ h => by omega) j hj (by omega)
  have hT := hP.add_error ((hf.smooth.pow 4).mul hr) hzero
  apply hT.congr
  have hnear : ∀ᶠ t in 𝓝 0, |f t| < 1 / 2 := by
    exact (continuous_abs.continuousAt.comp hf.smooth.continuousAt).eventually
      (gt_mem_nhds (by simp [hf0]))
  filter_upwards [hnear] with t ht
  have h := heq (f t) ht
  change P (f t) + f t ^ 4 * R (f t) = q (f t)
  linarith only [h]

/-- The cubic approximation to the square root gives its exact Taylor coefficients after
composition with an input of order two. -/
theorem sqrt (hf : TaylorRealization φ 7 f F)
    (hz : ∀ j < 2, iteratedDeriv j f 0 = 0) :
    TaylorRealization φ 7 (fun t => Real.sqrt (1 - f t)) (formalSqrt F) := by
  obtain ⟨R, hR, h⟩ := sqrt_cubic_remainder
  have hp : TaylorRealization φ 7 (sqrtPoly ∘ f) (formalSqrt F) := by
    have hq := ((one (φ := φ) (r := 7)).sub (hf.smul (1 / 2))).sub
      ((hf.pow 2).smul (1 / 8)) |>.sub ((hf.pow 3).smul (1 / 16))
    convert hq using 1
    · funext t
      simp [sqrtPoly, Pi.sub_apply, Pi.pow_apply, smul_eq_mul]
      ring
    · rfl
  exact hf.compose_remainder hz sqrtPoly R (formalSqrt F) hp
    (hR 0 (by norm_num)) (fun t => Real.sqrt (1 - t)) h

theorem invSqrt (hf : TaylorRealization φ 7 f F)
    (hz : ∀ j < 2, iteratedDeriv j f 0 = 0) :
    TaylorRealization φ 7 (fun t => (Real.sqrt (1 - f t))⁻¹) (formalInvSqrt F) := by
  obtain ⟨R, hR, h⟩ := invSqrt_cubic_remainder
  have hp : TaylorRealization φ 7 (invSqrtPoly ∘ f) (formalInvSqrt F) := by
    have hq := ((one (φ := φ) (r := 7)).add (hf.smul (1 / 2))).add
      ((hf.pow 2).smul (3 / 8)) |>.add ((hf.pow 3).smul (5 / 16))
    convert hq using 1
    · funext t
      simp [invSqrtPoly, Pi.add_apply, Pi.pow_apply, smul_eq_mul]
      ring
    · rfl
  exact hf.compose_remainder hz invSqrtPoly R (formalInvSqrt F) hp
    (hR 0 (by norm_num)) (fun t => (Real.sqrt (1 - t))⁻¹) h

end TaylorRealization

end SigmaModel.LowExpansionAux
