module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Paper.Defs.HS
public import YMFlow.Defs.Admissible
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import YMFlow.Defs.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Taylor.Taylor38

/-!
# The Maxwell coefficient of `D²𝓡_m(0)` (x.remainder, `Maxwell`)

With `s = β^{-1/2}` every term of `𝓡_m` is a term `r(sA)` of `S̄_m` at the scale `1` or a term
`-β^{1-h} a_Y(θ_x exp(sA))`; so `D²𝓡_m(0) = s² D²S̄_m(0) - Σ_h β^{1-h} s² K_h`, with `D²S̄_m(0)` the kernel of
l.torusmoment (Maxwell coefficient `β`) and `K_h` the kernels of the actions (TorusMoment `tsum_wterm`,
Maxwell coefficients `1` for `h = 0` and `0` for `h ≥ 1`). The coefficient is `s²β - s²β = 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Scaling of the field: `D^k(f(s·))(0) = s^k D^k f(0)`. -/
theorem dirDeriv_smul (f : Field ℤ (Lie N) → ℝ) {s : ℝ} (hs : s ≠ 0) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) :
    dirDeriv (fun A => f (s • A)) 0 es Xs = s ^ k * dirDeriv f 0 es Xs := by
  unfold dirDeriv
  set g : (Fin k → ℝ) → ℝ := fun t => f (0 + ∑ i, t i • atLink (es i) (Xs i))
  set L : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs)
  have e1 : (fun t : Fin k → ℝ => f (s • (0 + ∑ i, t i • atLink (es i) (Xs i)))) = g ∘ L := by
    funext t
    simp only [g, L, Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_mk0, zero_add, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  rw [e1]
  have e2 := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (L 0)) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e2
  rw [e2, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e3 : (fun i : Fin k => (L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) (Pi.single i 1)) =
      fun i => s • (Pi.single i 1 : Fin k → ℝ) := by
    funext i
    simp [L, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0]
  rw [e3, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-! ## Linear combinations of kernels with a Maxwell coefficient -/

theorem summable_wave (Y : Kern) (i i' : Dir) (h : Summable fun z : Pt ℤ => |Y (0, i) (z, i')|)
    (k : Dir → ℝ) :
    Summable fun z : Pt ℤ =>
      (Y (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) := by
  refine Summable.of_norm_bounded h fun z => ?_
  have e : ∑ a, (k a : ℂ) * (z a : ℂ) = ((∑ a, k a * (z a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, e, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem symbolK_lin {ι : Type} (S : Finset ι) (a : ι → ℝ) (Y : ι → Kern)
    (hY : ∀ l i i', Summable fun z : Pt ℤ => |Y l (0, i) (z, i')|) (k : Dir → ℝ) :
    Kern.symbolK (fun e e' => ∑ l ∈ S, a l * Y l e e') k =
      ∑ l ∈ S, (a l : ℂ) • Kern.symbolK (Y l) k := by
  ext i i'
  simp only [Kern.symbolK, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum fun l _ => (summable_wave (Y l) i i' (hY l i i') k).mul_left _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tsum_mul_left]

/-- A linear combination of kernels with Maxwell coefficients `π_l` has the coefficient `Σ a_l π_l`. -/
theorem hasMaxwell_lin {ι : Type} (S : Finset ι) (a : ι → ℝ) (Y : ι → Kern) (π : ι → ℝ)
    (h : ∀ l, (Y l).HasMaxwell (π l)) :
    Kern.HasMaxwell (fun e e' => ∑ l ∈ S, a l * Y l e e') (∑ l ∈ S, a l * π l) := by
  have hY : ∀ l i i', Summable fun z : Pt ℤ => |Y l (0, i) (z, i')| := fun l => (h l).1
  refine ⟨fun i i' => ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (summable_sum (s := S) fun l _ => (hY l i i').mul_left |a l|)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun l _ => abs_mul _ _
  · choose C hC using fun l => (h l).2
    refine ⟨∑ l ∈ S, |a l| * C l, fun k => ?_⟩
    rw [symbolK_lin S a Y hY k]
    have e : ∑ l ∈ S, (a l : ℂ) • Kern.symbolK (Y l) k - ((∑ l ∈ S, a l * π l : ℝ) : ℂ) • symbolK0 k =
        ∑ l ∈ S, (a l : ℂ) • (Kern.symbolK (Y l) k - (π l : ℂ) • symbolK0 k) := by
      push_cast
      rw [Finset.sum_smul]
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [e, Finset.sum_mul]
    refine (Lib.Misc.mnorm_sum _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [Lib.Misc.mnorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC l k) (abs_nonneg _)

/-! ## Sums over the index of `𝓡_m` -/

theorem hasSum_fin_prod {n : ℕ} {T : Type} {f : Fin n × T → ℝ} {a : Fin n → ℝ}
    (h : ∀ k, HasSum (fun t => f (k, t)) (a k)) : HasSum f (∑ k, a k) := by
  classical
  have h1 : ∀ k, HasSum (fun p : Fin n × T => if p.1 = k then f p else 0) (a k) := fun k => by
    refine (Function.Injective.hasSum_iff (g := fun t : T => (k, t))
      (fun t t' h => (Prod.ext_iff.1 h).2) fun p hp => ?_).1 ?_
    · rw [if_neg]
      rintro rfl
      exact hp ⟨p.2, rfl⟩
    · convert h k using 1
      funext t
      simp
  have h2 := hasSum_sum (s := Finset.univ) fun k _ => h1 k
  convert h2 using 1
  funext p
  simp

/-- The terms of `𝓡_m` of the blocks of `S̄_m` are those of `S̄_m` at the scale `1` at `sA`. -/
theorem rem_inl_eq (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (t : Pt ℤ × Finset (Link ℤ)) :
    F.remTerm m hm q W (Sum.inl t) =
      fun A => F.sbarTerm m hm 1 (Sum.inl t) (F.βs m ^ (-(1 : ℝ) / 2) • A) := by
  funext A
  simp [Flow.remTerm, Flow.sbarTerm]

theorem rem_inr_inl_eq (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ)) :
    F.remTerm m hm q W (Sum.inr (Sum.inl i)) =
      fun A => F.sbarTerm m hm 1 (Sum.inr i) (F.βs m ^ (-(1 : ℝ) / 2) • A) := by
  funext A
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := i
  simp [Flow.remTerm, Flow.sbarTerm]

theorem rem_inr_inr_eq (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (h : Fin (q + 1)) (t : Pt ℤ × Finset (Link ℤ)) :
    F.remTerm m hm q W (Sum.inr (Sum.inr (h, t))) =
      fun A => (fun A => (-(F.βs m ^ ((1 : ℝ) - h))) * (W h).a t.2 (translate t.1 (expField A)))
        (F.βs m ^ (-(1 : ℝ) / 2) • A) := by
  funext A
  simp only [Flow.remTerm, neg_mul]

theorem hasSum_rem_W (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (h : Fin (q + 1)) (e e' : Link ℤ) (X Y : Lie N) :
    HasSum (fun t => dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr (h, t)))) 0 ![e, e'] ![X, Y])
      ((-(F.βs m ^ ((1 : ℝ) - h)) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2) * (W h).kernel e e' *
        inner ℝ X Y) := by
  have hβ := (F.adm m hm).three_le
  have hs : F.βs m ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have e1 : ∀ t : Pt ℤ × Finset (Link ℤ),
      dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr (h, t)))) 0 ![e, e'] ![X, Y] =
        (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 * dirDeriv (fun A => (-(F.βs m ^ ((1 : ℝ) - h))) *
          (W h).a t.2 (translate t.1 (expField A))) 0 ![e, e'] ![X, Y] := fun t => by
    rw [rem_inr_inr_eq]
    exact dirDeriv_smul (fun A => (-(F.βs m ^ ((1 : ℝ) - h))) *
      (W h).a t.2 (translate t.1 (expField A))) hs _ _
  simp only [e1]
  have h1 := (Lib.Taylor.summable_wterm (W h).toLocalTerms (-(F.βs m ^ ((1 : ℝ) - h))) e e' X Y).of_abs.hasSum
  rw [Lib.Taylor.tsum_wterm] at h1
  convert h1.mul_left ((F.βs m ^ (-(1 : ℝ) / 2)) ^ 2) using 1
  all_goals first | rfl | ring

/-- The sums of the second derivatives of the terms of `𝓡_m` at `0`. -/
theorem hasSum_rem (hT : M2.TorusMoment.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ) (W : Fin (q + 1) → LocalAction N c' Cj') (e e' : Link ℤ)
    (X Y : Lie N) :
    HasSum (fun i => dirDeriv (F.remTerm m hm q W i) 0 ![e, e'] ![X, Y])
      ((∑ o : Option (Fin (q + 1)), Option.elim o
        ((F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 * M2.TorusMoment.sbarKernel F m hm e e')
        (fun h => (-(F.βs m ^ ((1 : ℝ) - h)) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2) *
          (W h).kernel e e')) * inner ℝ X Y) := by
  obtain ⟨_, _, _, _, _, _, _, hall⟩ := hT
  obtain ⟨_, _, _, hsum, htsum, _⟩ := hall F m hm
  have hβ := (F.adm m hm).three_le
  have hs : F.βs m ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hsb := (hsum e e' X Y).of_abs
  have h1 : HasSum (fun t => dirDeriv (F.remTerm m hm q W (Sum.inl t)) 0 ![e, e'] ![X, Y])
      ((F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 *
        ∑' t, dirDeriv (F.sbarTerm m hm 1 (Sum.inl t)) 0 ![e, e'] ![X, Y]) := by
    have e1 : ∀ t, dirDeriv (F.remTerm m hm q W (Sum.inl t)) 0 ![e, e'] ![X, Y] =
        (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 * dirDeriv (F.sbarTerm m hm 1 (Sum.inl t)) 0 ![e, e'] ![X, Y] :=
      fun t => by rw [rem_inl_eq]; exact dirDeriv_smul (F.sbarTerm m hm 1 (Sum.inl t)) hs _ _
    simp only [e1]
    exact (hsb.comp_injective Sum.inl_injective).hasSum.mul_left _
  have h2 : HasSum (fun i => dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 ![e, e'] ![X, Y])
      ((F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 *
        ∑' i, dirDeriv (F.sbarTerm m hm 1 (Sum.inr i)) 0 ![e, e'] ![X, Y]) := by
    have e1 : ∀ i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 ![e, e'] ![X, Y] =
        (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 * dirDeriv (F.sbarTerm m hm 1 (Sum.inr i)) 0 ![e, e'] ![X, Y] :=
      fun i => by rw [rem_inr_inl_eq]; exact dirDeriv_smul (F.sbarTerm m hm 1 (Sum.inr i)) hs _ _
    simp only [e1]
    exact (hsb.comp_injective Sum.inr_injective).hasSum.mul_left _
  have h3 := hasSum_fin_prod (f := fun p => dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr p))) 0
    ![e, e'] ![X, Y]) fun h => hasSum_rem_W F m hm q W h e e' X Y
  have h4 := HasSum.sum (f := fun i => dirDeriv (F.remTerm m hm q W i) 0 ![e, e'] ![X, Y]) h1
    (HasSum.sum (f := fun i => dirDeriv (F.remTerm m hm q W (Sum.inr i)) 0 ![e, e'] ![X, Y]) h2 h3)
  convert h4 using 1
  have e5 := (hsb.comp_injective Sum.inl_injective).tsum_sum (hsb.comp_injective Sum.inr_injective)
  have e6 : ∑' i, dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y] =
      M2.TorusMoment.sbarKernel F m hm e e' * inner ℝ X Y := htsum e e' X Y
  rw [e5] at e6
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]
  rw [add_mul, Finset.sum_mul, ← add_assoc, ← mul_add, e6]
  ring

/-- The Maxwell clause. -/
theorem maxwell (hT : M2.TorusMoment.Stmt N ε K) : M2.Remainder.Maxwell N ε K := by
  intro q Fd F m hm
  have hN := K.two_le_N
  obtain ⟨_, _, _, hii, _⟩ := Fd.isFlow
  have hmax0 := fun m => (hii m).2.1
  have hmaxh := fun m => (hii m).2.2
  obtain ⟨_, _, _, _, _, _, _, hall⟩ := id hT
  set a : Option (Fin (q + 1)) → ℝ := fun o => Option.elim o ((F.βs m ^ (-(1 : ℝ) / 2)) ^ 2)
    (fun h => -(F.βs m ^ ((1 : ℝ) - h)) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2) with ha
  set Y : Option (Fin (q + 1)) → Kern := fun o => Option.elim o (M2.TorusMoment.sbarKernel F m hm)
    (fun h => (Fd.W m h).kernel) with hY
  have hF : (fun e e' X X' => ∑' i, dirDeriv (F.remTerm m hm q (Fd.W m) i) 0 ![e, e'] ![X, X']) =
      fun e e' X X' => (fun e e' => ∑ o ∈ Finset.univ, a o * Y o e e') e e' * inner ℝ X X' := by
    funext e e' X X'
    rw [(hasSum_rem hT F m hm q (Fd.W m) e e' X X').tsum_eq]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    cases o <;> rfl
  rw [hF, Lib.Resolvent.scalarPart_inner hN]
  have hπ := hasMaxwell_lin Finset.univ a Y
    (fun o => Option.elim o (F.βs m) (fun h => if h = 0 then 1 else 0)) (fun o => by
      cases o with
      | none => exact (hall F m hm).2.2.2.2.2
      | some h =>
        show (Fd.W m h).kernel.HasMaxwell (if h = 0 then 1 else 0)
        by_cases h0 : h = 0
        · subst h0; rw [if_pos rfl]; exact hmax0 m
        · rw [if_neg h0]; exact hmaxh m h fun h' => h0 (Fin.ext h'))
  convert hπ using 1
  rw [Fintype.sum_option]
  simp only [ha, Option.elim, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Fin.val_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
  ring

end YMFlow.M2.Proofs.Remainder
