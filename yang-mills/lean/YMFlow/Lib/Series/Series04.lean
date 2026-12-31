module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.Taylor.Taylor09

/-!
# YMFlow.Lib.Series.Series04

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Trunc`
- `YMFlow.M3.Proofs.PolyGen.Mom`
- `YMFlow.M3.Proofs.PolyGen.Af`
- `YMFlow.M3.Proofs.PolyGen.Kc`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open Filter Topology
open YMFlow

theorem sum_pi_fin_succ {m : ℕ} (F : (Fin (m + 1) → Fin 3) → ℝ) :
    ∑ c : Fin (m + 1) → Fin 3, F c = ∑ a : Fin 3, ∑ c' : Fin m → Fin 3, F (Fin.cons a c') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun p => rfl).symm

theorem coefProd_nil (n : ℕ) : coefProd (m := 0) ![] n = if n = 0 then 1 else 0 := by
  simp [coefProd, eq_comm]

/-- **Splitting off the first factor.** -/
theorem coefProd_cons {m : ℕ} (f : Fin 3 → ℝ) (fs : Fin m → Fin 3 → ℝ) (n : ℕ) :
    coefProd (Fin.cons f fs) n = ∑ a : Fin 3, if (a : ℕ) ≤ n then f a * coefProd fs (n - a) else 0 := by
  unfold coefProd
  rw [sum_pi_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
  split_ifs with ha
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : (a : ℕ) + ∑ k, (c k : ℕ) = n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (by omega)]

theorem coefProd_one (f : Fin 3 → ℝ) (n : Fin 3) : coefProd ![f] n = f n := by
  rw [show (![f] : Fin 1 → Fin 3 → ℝ) = Fin.cons f ![] from rfl, coefProd_cons]
  rw [Fin.sum_univ_three]
  fin_cases n <;> simp [coefProd_nil]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

theorem summable_mono (r : ι → ℝ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M)
    (f : ι → ℝ) (M : ℕ) (hf : ∀ i, |f i| ≤ ‖d i‖ ^ M) : Summable fun i => r i * f i := by
  refine Summable.of_norm_bounded (hc M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

theorem sum_Q2 (δ : ℝ) (a b : Dir) :
    δ * ∑ x, (∏ j, (![Pi.single a (1 : ℝ), Pi.single b 1] : Fin 2 → Dir → ℝ) j x) *
      ((Nat.descFactorial 2 2 : ℝ) * (0 : Dir → ℝ) x ^ (2 - 2)) = 2 * δ * if a = b then 1 else 0 := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.descFactorial, Nat.sub_self,
    pow_zero]
  fin_cases a <;> fin_cases b <;> simp [Pi.single_apply] <;> ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- An affine function `c + v·d`. -/
def af (c0 : ℝ) (v d : Dir → ℝ) : ℝ := c0 + ∑ k, v k * d k

theorem af3_eq (c1 c2 c3 : ℝ) (v1 v2 v3 d : Dir → ℝ) :
    af c1 v1 d * af c2 v2 d * af c3 v3 d =
      c1 * c2 * c3 + ∑ a, (c1 * c2 * v3 a + c1 * v2 a * c3 + v1 a * c2 * c3) * d a +
      ∑ a, ∑ b, (c1 * v2 a * v3 b + v1 a * c2 * v3 b + v1 a * v2 b * c3) * (d a * d b) +
      ∑ a, ∑ b, ∑ c', v1 a * v2 b * v3 c' * (d a * d b * d c') := by
  simp only [af, Fin.sum_univ_four]
  ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

theorem summableM {F : ι → LieEnd N} (h : ∀ β γ, Summable fun i => F i β γ) : Summable F :=
  Pi.summable.2 fun β => Pi.summable.2 fun γ => h β γ

theorem tsumM_apply {F : ι → LieEnd N} (h : ∀ β γ, Summable fun i => F i β γ) (β γ : LieIdx N) :
    (∑' i, F i) β γ = ∑' i, F i β γ := by
  have h1 : (∑' i, F i) β = ∑' i, F i β := tsum_apply (summableM h)
  rw [h1]
  exact tsum_apply (Pi.summable.2 fun γ => h β γ)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sum_wv (e : Link ℤ) (h : Dir → ℝ) : ∑ i', YMFlow.Lib.OneStep.wv i' e * h i' = h e.2 := by
  simp [YMFlow.Lib.OneStep.wv]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mul_sub_eq {S S' S'' : Type} (F : TKer N S S') (G H : TKer N S' S'') (hG : F.MulSummable G)
    (hH : F.MulSummable H) (n : Fin 3) (s : S) (s'' : S'') :
    F.mul (G - H) n s s'' = F.mul G n s s'' - F.mul H n s s'' := by
  simp only [TKer.mul, Pi.sub_apply, Matrix.mul_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact (summableM (hG a b s s'')).tsum_sub (summableM (hH a b s s''))
  · simp

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

theorem deriv_zero_eq {F Q : (Dir → ℝ) → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) {m p : ℕ} (hm : m < p) {C : ℝ}
    (h : ‖iteratedFDeriv ℝ m (fun k => F k - Q k) 0‖ ≤ C * enorm4 0 ^ (p - m)) :
    iteratedFDeriv ℝ m F 0 = iteratedFDeriv ℝ m Q 0 := by
  rw [YMFlow.Lib.Misc.enorm4_zero, zero_pow (by omega), mul_zero] at h
  have h0 := norm_le_zero_iff.1 h
  rw [show (fun k => F k - Q k) = F - Q from rfl,
    iteratedFDeriv_sub_apply ((hF.of_le (YMFlow.Lib.Taylor.le_smooth m)).contDiffAt) ((hQ.of_le (YMFlow.Lib.Taylor.le_smooth m)).contDiffAt)] at h0
  exact sub_eq_zero.1 h0

end YMFlow.Lib.Series
