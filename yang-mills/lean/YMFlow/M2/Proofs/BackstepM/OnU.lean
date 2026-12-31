module

public import YMFlow.M2.Proofs.BackstepM.Bad
public import YMFlow.M2.Proofs.BackstepM.Eval
public import YMFlow.M2.Proofs.BackstepM.Scale
public import YMFlow.M2.Proofs.BackstepM.Setting
public import YMFlow.M2.Proofs.BackstepM.Step2
public import YMFlow.M2.Proofs.BackstepM.Unif

/-!
# BackstepM, helper: the estimate on `𝒰` (Step 4, 12:178-192)

On `𝒰`, `𝓔_V[P(B_{m'})] - 𝒮_{m'}[s,ϱ]P(B_{m'+1})` is the sum of the replacement of `P(B_{m'})` by `χΣ s^k f̃_k`
(Step 2 and the bad event), of the errors of Step 3 for `k ≤ n`, and of the terms of order `k + j > n`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory Filter YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The difference of the lemma, as a function of the coarse field. -/
@[expose] noncomputable def diffV (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Flow K) (m' : ℕ)
    (hm1 : F.Def (m' + 1)) (c₁ : ℝ) (X₀ : Lie N) (R : ℕ) (P : ZPoly N)
    (V : Field (Torus (F.side (m' + 1))) (SU N)) : ℝ :=
  (∫ q, P.eval (Bfield (F.βs m') c₁ X₀ R q.1) ∂(F.condLaw m' hm1 V)) -
    (stepMap K H n Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ))) (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).eval
      (Bfield (F.βs (m' + 1)) c₁ X₀ R V)

/-- The algebra of the collection: the double sum over `k, j ≤ n` is the one over `k + j ≤ n` and the rest. -/
theorem sum_split (n : ℕ) (s : ℝ) (a : ℕ → ℝ) (e : ℕ → ℕ → ℝ) (I : ℝ) :
    I - ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k), s ^ (k + j) * e k j =
      (I - ∑ k ∈ Finset.range (n + 1), s ^ k * a k) +
      ∑ k ∈ Finset.range (n + 1), s ^ k * (a k - ∑ j ∈ Finset.range (n + 1), s ^ j * e k j) +
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), s ^ (k + j) * e k j := by
  have h1 : ∀ k ∈ Finset.range (n + 1), s ^ k * (a k - ∑ j ∈ Finset.range (n + 1), s ^ j * e k j) =
      s ^ k * a k - (∑ j ∈ Finset.range (n + 1 - k), s ^ (k + j) * e k j +
        ∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), s ^ (k + j) * e k j) := by
    intro k _
    rw [Finset.sum_range_add_sum_Ico _ (Nat.sub_le _ _), mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The terms with `k + j > n`. -/
theorem rest_le {n : ℕ} {s T : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) {e : ℕ → ℕ → ℝ} (hT : 0 ≤ T)
    (he : ∀ k ≤ n, ∀ j ≤ n, |e k j| ≤ T) :
    |∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), s ^ (k + j) * e k j| ≤
      s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * T) := by
  have h1 : ∀ k ∈ Finset.range (n + 1), ∀ j ∈ Finset.Ico (n + 1 - k) (n + 1),
      |s ^ (k + j) * e k j| ≤ s ^ (n + 1) * T := by
    intro k hk j hj
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico] at hj
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_of_le_one hs0 hs (by omega)) (he k (by omega) j (by omega)) (abs_nonneg _)
      (by positivity)
  have h2 : ∀ k ∈ Finset.range (n + 1),
      |∑ j ∈ Finset.Ico (n + 1 - k) (n + 1), s ^ (k + j) * e k j| ≤ ((n : ℝ) + 1) * (s ^ (n + 1) * T) := by
    intro k hk
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (h1 k hk)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

end YMFlow.M2.Proofs.BackstepM
