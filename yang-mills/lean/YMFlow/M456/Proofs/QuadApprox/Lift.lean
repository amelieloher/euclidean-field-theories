module

public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.SUChart.SUChart03

/-!
# l.quadapprox, helper: matrices which are scalar in the Lie index

`liftM s (x,y) = [x.2 = y.2] s(x.1,y.1)`. The flat Hessian is `liftM (g ⊗ g)`; `𝒦` and its polynomials preserve
lifts (`calK_liftM`, `polyCalK_liftM`, with `sK`, the action of `𝒦` on scalar matrices), and every lift commutes
with constant conjugation (`conjInv_liftM`: the basis is orthonormal and `Ad_V` is an isometry).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ}

/-- The scalar matrix `s` on each component: `[x.2 = y.2] s(x.1, y.1)`. -/
def liftM (s : Link ℤ → Link ℤ → ℝ) : LMat N := fun x y => if x.2 = y.2 then s x.1 y.1 else 0

/-- `𝒦 s = K s + s K` on scalar matrices. -/
def sK (K : Kern) (s : Link ℤ → Link ℤ → ℝ) : Link ℤ → Link ℤ → ℝ :=
  fun e e' => (∑' f, K e f * s f e') + ∑' f, s e f * K f e'

theorem liftM_apply (s : Link ℤ → Link ℤ → ℝ) (x y : Link ℤ × LieIdx N) :
    liftM s x y = if x.2 = y.2 then s x.1 y.1 else 0 := rfl

theorem calK_liftM (K : Kern) (s : Link ℤ → Link ℤ → ℝ) :
    calK K (liftM (N := N) s) = liftM (sK K s) := by
  funext x y
  simp only [calK, liftM, sK]
  by_cases h : x.2 = y.2
  · simp only [h, if_true]
  · simp only [h, if_false, mul_zero, zero_mul, tsum_zero, add_zero]

theorem liftM_add (s t : Link ℤ → Link ℤ → ℝ) : liftM (N := N) (s + t) = liftM s + liftM t := by
  funext x y
  simp only [liftM, Pi.add_apply]
  split_ifs <;> simp

theorem liftM_smul (a : ℝ) (s : Link ℤ → Link ℤ → ℝ) : liftM (N := N) (a • s) = a • liftM s := by
  funext x y
  simp only [liftM, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem liftM_zero : liftM (N := N) 0 = 0 := by
  funext x y
  simp [liftM]

theorem liftM_sum {ι : Type} (S : Finset ι) (s : ι → Link ℤ → Link ℤ → ℝ) :
    liftM (N := N) (∑ i ∈ S, s i) = ∑ i ∈ S, liftM (s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [liftM_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftM_add, ih]

theorem iterate_calK_liftM (K : Kern) (s : Link ℤ → Link ℤ → ℝ) (n : ℕ) :
    (calK K)^[n] (liftM (N := N) s) = liftM ((sK K)^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, calK_liftM]

theorem polyCalK_liftM (K : Kern) (P : ℝ[X]) (s : Link ℤ → Link ℤ → ℝ) :
    polyCalK K P (liftM (N := N) s) = liftM (polyApply P (sK K) s) := by
  simp only [polyCalK, polyApply, liftM_sum, liftM_smul, iterate_calK_liftM]

theorem flatHess_eq (p : Plaq ℤ) :
    flatHess (N := N) p = liftM fun e e' => curlTest p e * curlTest p e' := rfl

/-- Every lift commutes with constant conjugation. -/
theorem conjInv_liftM (s : Link ℤ → Link ℤ → ℝ) : (liftM (N := N) s).ConjInv := by
  intro V x y
  have hrow : ∀ β : LieIdx N, ∑ β' : LieIdx N,
      inner ℝ (lieBasis N x.2) (adSU V (lieBasis N β)) * liftM s (x.1, β) (y.1, β') *
        inner ℝ (lieBasis N y.2) (adSU V (lieBasis N β')) =
      s x.1 y.1 * (inner ℝ (adSU V⁻¹ (lieBasis N x.2)) (lieBasis N β) *
        inner ℝ (lieBasis N β) (adSU V⁻¹ (lieBasis N y.2))) := by
    intro β
    rw [Finset.sum_eq_single β]
    · have h1 : inner ℝ (lieBasis N x.2) (adSU V (lieBasis N β)) =
          inner ℝ (adSU V⁻¹ (lieBasis N x.2)) (lieBasis N β) := by
        rw [← YMFlow.Lib.SUChart.ad_inner V (adSU V⁻¹ (lieBasis N x.2)),
          YMFlow.Lib.SUChart.adSU_adSU_inv]
      have h2 : inner ℝ (lieBasis N y.2) (adSU V (lieBasis N β)) =
          inner ℝ (lieBasis N β) (adSU V⁻¹ (lieBasis N y.2)) := by
        rw [real_inner_comm (adSU V⁻¹ (lieBasis N y.2)) (lieBasis N β), ← YMFlow.Lib.SUChart.ad_inner V (adSU V⁻¹ (lieBasis N y.2)),
          YMFlow.Lib.SUChart.adSU_adSU_inv]
      rw [h1, h2, liftM_apply, if_pos rfl]
      ring
    · intro β' _ hβ
      rw [liftM_apply, if_neg (Ne.symm hβ)]
      ring
    · simp
  rw [Finset.sum_congr rfl fun β _ => hrow β, ← Finset.mul_sum,
    OrthonormalBasis.sum_inner_mul_inner, YMFlow.Lib.SUChart.ad_inner, liftM_apply,
    orthonormal_iff_ite.1 (lieBasis N).orthonormal]
  split_ifs <;> simp

end YMFlow.M456.Proofs.QuadApprox
