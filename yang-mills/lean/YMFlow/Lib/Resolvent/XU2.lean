module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03

/-!
# YMFlow.Lib.Resolvent.XU2

Library subject `Resolvent`: the bounds of the pull-back of a form by a kernel (Scaling, Statement 4.17, Steps 1 and 2), in the
text of the M2 proof `YMFlow.M2.Proofs.ScalingAll` (`Kernel.lean`: `onorm_pt`, `onorm_pullJ_le`; `Pull.lean`: the estimate inside `pullJ_norm_le`).
The pull-back is written as the sum itself, to which both `Form.pullJ` (M1) and `formPullK` (M2) unfold; `YMFlow.M1.Proofs.Scaling` had the
same proofs for `Form.pullJ`.
-/

public section

open scoped ENNReal

noncomputable section

namespace YMFlow.Lib.Resolvent

attribute [local instance] normSMulCML

theorem ofReal_mul_nnnorm_pull_le {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (K : Kern) (l : ℕ) (F : Form N l)
    (fs : Fin l → Link ℤ) : ENNReal.ofReal (Real.exp (ν * (tupleRadius fs : ℝ))) *
      (‖∑' es : Fin l → Link ℤ, (∏ s, K (es s) (fs s)) • F es‖₊ : ℝ≥0∞) ≤ ∑' es : Fin l → Link ℤ,
        (ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) * (‖F es‖₊ : ℝ≥0∞)) *
          ∏ s, ENNReal.ofReal (|K (es s) (fs s)| * Lib.Resolvent.wt ν (es s) (fs s)) := by
  have h2 : (‖∑' es : Fin l → Link ℤ, (∏ s, K (es s) (fs s)) • F es‖₊ : ℝ≥0∞) ≤
      ∑' es : Fin l → Link ℤ, (‖(∏ s, K (es s) (fs s)) • F es‖₊ : ℝ≥0∞) :=
    Lib.Resolvent.nnnorm_tsum_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
      (fun es => (∏ s, K (es s) (fs s)) • F es)
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  have h3 : (‖(∏ s, K (es s) (fs s)) • F es‖₊ : ℝ≥0∞) =
      (∏ s, ENNReal.ofReal |K (es s) (fs s)|) * (‖F es‖₊ : ℝ≥0∞) := by
    rw [nnnorm_smul, ENNReal.coe_mul, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _),
      ← Finset.abs_prod, ← Lib.Misc.enorm_eq]
  rw [h3]
  have h4 : ENNReal.ofReal (Real.exp (ν * (tupleRadius fs : ℝ))) ≤
      ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) *
        ∏ s, ENNReal.ofReal (Lib.Resolvent.wt ν (es s) (fs s)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun s _ => (Lib.Resolvent.wt_pos _ _ _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (Lib.Resolvent.exp_tupleRadius_le hν es fs)
  calc ENNReal.ofReal (Real.exp (ν * (tupleRadius fs : ℝ))) *
        ((∏ s, ENNReal.ofReal |K (es s) (fs s)|) * (‖F es‖₊ : ℝ≥0∞))
      ≤ (ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) *
        ∏ s, ENNReal.ofReal (Lib.Resolvent.wt ν (es s) (fs s))) *
        ((∏ s, ENNReal.ofReal |K (es s) (fs s)|) * (‖F es‖₊ : ℝ≥0∞)) :=
        mul_le_mul_left h4 _
    _ = (ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) * (‖F es‖₊ : ℝ≥0∞)) *
        ∏ s, ENNReal.ofReal (|K (es s) (fs s)| * Lib.Resolvent.wt ν (es s) (fs s)) := by
      simp_rw [ENNReal.ofReal_mul (abs_nonneg _), Finset.prod_mul_distrib]
      ring

/-- The pull-back of a form by a kernel, `(K^*F)(f_1..f_l) = Σ_{e_1..e_l} Π_s K(e_s,f_s) F(e_1..e_l)`: `‖K^*F‖_ν ≤ Q^l ‖F‖_ν` when
`Σ_f |K(e,f)| wt ν e f ≤ Q`. -/
theorem onorm_pull_le {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (K : Kern) (l : ℕ) (Q : ℝ≥0∞)
    (hQ : ∀ e, Lib.Resolvent.kw ν K e ≤ Q) (F : Form N l) :
    Form.onorm ν (fun fs : Fin l → Link ℤ => ∑' es : Fin l → Link ℤ, (∏ s, K (es s) (fs s)) • F es) ≤ Q ^ l * F.onorm ν := by
  unfold Form.onorm
  have h1 := ofReal_mul_nnnorm_pull_le hν K l F
  calc ∑' fs : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * (tupleRadius fs : ℝ))) *
        (‖∑' es : Fin l → Link ℤ, (∏ s, K (es s) (fs s)) • F es‖₊ : ℝ≥0∞)
      ≤ ∑' fs : Fin l → Link ℤ, ∑' es : Fin l → Link ℤ,
        (ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) * (‖F es‖₊ : ℝ≥0∞)) *
          ∏ s, ENNReal.ofReal (|K (es s) (fs s)| * Lib.Resolvent.wt ν (es s) (fs s)) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑' es : Fin l → Link ℤ, (ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) *
          (‖F es‖₊ : ℝ≥0∞)) * ∏ s, Lib.Resolvent.kw ν K (es s) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun es => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact Lib.Series.tsum_pi_prod l (fun s f => ENNReal.ofReal (|K (es s) f| * Lib.Resolvent.wt ν (es s) f))
    _ ≤ ∑' es : Fin l → Link ℤ, (ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) *
          (‖F es‖₊ : ℝ≥0∞)) * Q ^ l := by
        refine ENNReal.tsum_le_tsum fun es => mul_le_mul_right ?_ _
        calc ∏ s, Lib.Resolvent.kw ν K (es s) ≤ ∏ _s : Fin l, Q := Finset.prod_le_prod' fun s _ => hQ _
          _ = Q ^ l := by simp
    _ = Q ^ l * ∑' es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * (tupleRadius es : ℝ))) *
          (‖F es‖₊ : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, mul_comm]

/-- A multilinear map given by a weighted sum of a form with weighted sum at most one, with weights at most `a`: its norm is at most `a^l`. -/
theorem norm_le_pow_of_tsum {N l : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (F : Form N l) (hF1 : F.onorm ν ≤ 1) {a : ℝ} (ha0 : 0 ≤ a)
    {A : Fin l → Link ℤ → ℝ} (hAb : ∀ s e, |A s e| ≤ a) (T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (hAeq : ∀ X, T X = ∑' es : Fin l → Link ℤ, (∏ s, A s (es s)) * F es X) : ‖T‖ ≤ a ^ l := by
  have hF : F.onorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF1
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun X => ?_
  have hsum := Lib.Series.summable_term F hν hF A hAb X
  rw [hAeq X]
  calc ‖∑' es : Fin l → Link ℤ, (∏ s, A s (es s)) * F es X‖
      ≤ ∑' es : Fin l → Link ℤ, ‖(∏ s, A s (es s)) * F es X‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' es : Fin l → Link ℤ, (a ^ l * ‖F es‖) * ∏ t, ‖X t‖ := by
        refine Summable.tsum_le_tsum (fun es => ?_) hsum.norm
          (((Lib.Series.summable_norm_F F hν hF).mul_left (a ^ l)).mul_right _)
        rw [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
        have h1 : ∏ s, |A s (es s)| ≤ a ^ l := by
          calc ∏ s, |A s (es s)| ≤ ∏ _s : Fin l, a :=
                Finset.prod_le_prod (fun s _ => abs_nonneg _) fun s _ => hAb s _
            _ = a ^ l := by simp
        have h2 : ‖F es X‖ ≤ ‖F es‖ * ∏ t, ‖X t‖ := (F es).le_opNorm X
        calc (∏ s, |A s (es s)|) * ‖F es X‖ ≤ a ^ l * (‖F es‖ * ∏ t, ‖X t‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ = a ^ l * (∑' es : Fin l → Link ℤ, ‖F es‖) * ∏ t, ‖X t‖ := by
        rw [tsum_mul_right, tsum_mul_left]
    _ ≤ a ^ l * 1 * ∏ t, ‖X t‖ := by
        have := Lib.Series.tsum_norm_le_one F hν hF1
        have h0 : 0 ≤ ∏ t, ‖X t‖ := Finset.prod_nonneg fun t _ => norm_nonneg _
        have h3 : 0 ≤ a ^ l := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h3) h0
    _ = a ^ l * ∏ t, ‖X t‖ := by ring

end YMFlow.Lib.Resolvent
