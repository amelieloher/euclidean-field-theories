module

public import YMFlow.M2.Proofs.FixedField.S1.Dir
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# l.fixedfield: derivatives of homogeneous polynomials

For `M` multilinear in `n` slots, `D^k(M(x,…,x))(0) = 0` if `k ≠ n`
(Mathlib: `= Σ_σ M(v∘σ)` if `k = n`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal `x ↦ (x, …, x)`. -/
def diagL (n : ℕ) : E →L[ℝ] (Fin n → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E

theorem contDiff_diag {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x : E => M (fun _ => x)) :=
  M.contDiff.comp (diagL (E := E) n).contDiff

theorem iter_diag_ne {n k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (hk : k ≠ n) :
    iteratedFDeriv ℝ k (fun x : E => M (fun _ => x)) 0 = 0 := by
  have e : (fun x : E => M (fun _ => x)) = M ∘ diagL n := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right (diagL n) (M.contDiff (n := ⊤)) 0 le_top]
  have h0 : iteratedFDeriv ℝ k M (diagL (E := E) n 0) = 0 := by
    rw [map_zero]
    refine norm_le_zero_iff.1 ((M.norm_iteratedFDeriv_le k 0).trans (le_of_eq ?_))
    rw [Fintype.card_fin]
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · rw [norm_zero, zero_pow (by omega), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
  rw [h0]
  rfl

theorem iter_poly2 {n₁ n₂ l : ℕ} (M₁ : ContinuousMultilinearMap ℝ (fun _ : Fin n₁ => E) ℝ)
    (M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin n₂ => E) ℝ) (c₁ c₂ : ℝ) (v : Fin l → E) :
    iteratedFDeriv ℝ l (fun B => c₁ * M₁ (fun _ => B) + c₂ * M₂ (fun _ => B)) 0 v =
      c₁ * iteratedFDeriv ℝ l (fun B => M₁ (fun _ => B)) 0 v +
        c₂ * iteratedFDeriv ℝ l (fun B => M₂ (fun _ => B)) 0 v := by
  have h1 : ContDiffAt ℝ l (fun B => c₁ * M₁ (fun _ => B)) 0 :=
    (contDiffAt_const.mul (contDiff_diag M₁).contDiffAt)
  have h2 : ContDiffAt ℝ l (fun B => c₂ * M₂ (fun _ => B)) 0 :=
    (contDiffAt_const.mul (contDiff_diag M₂).contDiffAt)
  have e : (fun B => c₁ * M₁ (fun _ => B) + c₂ * M₂ (fun _ => B)) =
      (fun B => c₁ * M₁ (fun _ => B)) + fun B => c₂ * M₂ (fun _ => B) := rfl
  rw [e, iteratedFDeriv_add_apply h1 h2, add_apply]
  have s1 : (fun B => c₁ * M₁ (fun _ => B)) = c₁ • fun B => M₁ (fun _ => B) := by
    funext B; simp [smul_eq_mul]
  have s2 : (fun B => c₂ * M₂ (fun _ => B)) = c₂ • fun B => M₂ (fun _ => B) := by
    funext B; simp [smul_eq_mul]
  rw [s1, s2, iteratedFDeriv_const_smul_apply (contDiff_diag M₁).contDiffAt,
    iteratedFDeriv_const_smul_apply (contDiff_diag M₂).contDiffAt]
  simp [smul_eq_mul]

end YMFlow.M2.Proofs.FixedField.S1
