module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Paper.Defs.S6
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.pertconv, helper: exponentially convergent sequences

A sequence of forms is *good* at the rate `ν` with the constants `C ≥ 0`, `c` if `‖X_m‖_ν ≤ C` and
`‖X_n - X_m‖_ν ≤ Ce^{-cm}` for `m ≤ n` (08:340-344, in Cauchy form); numbers likewise. Good sequences are
closed under sums, differences, products with good numbers and shifts; they have limits.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ}

/-- Good sequences of forms. -/
def GoodF {l : ℕ} (ν C c : ℝ) (X : ℕ → Form N l) : Prop :=
  0 ≤ C ∧ (∀ m, (X m).wnorm ν ≤ ENNReal.ofReal C) ∧
    ∀ m n, m ≤ n → (X n - X m).wnorm ν ≤ ENNReal.ofReal (C * Real.exp (-(c * m)))

/-- Good sequences of numbers. -/
def GoodR (C c : ℝ) (x : ℕ → ℝ) : Prop :=
  0 ≤ C ∧ (∀ m, |x m| ≤ C) ∧ ∀ m n, m ≤ n → |x n - x m| ≤ C * Real.exp (-(c * m))

/-- Convergent sequences of forms at the rate `ν`. -/
def ConvF {l : ℕ} (ν : ℝ) (X : ℕ → Form N l) : Prop := ∃ C c : ℝ, 0 < c ∧ GoodF ν C c X

/-- Convergent sequences of numbers. -/
def ConvR (x : ℕ → ℝ) : Prop := ∃ C c : ℝ, 0 < c ∧ GoodR C c x

theorem mul_exp_mono {C C' c c' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') (h : c' ≤ c) (m : ℕ) :
    C * Real.exp (-(c * m)) ≤ C' * Real.exp (-(c' * m)) :=
  mul_le_mul hCC (Lib.Misc.exp_mono_le h m) (Real.exp_pos _).le (hC.trans hCC)

theorem GoodF.mono {l : ℕ} {ν C c ν' C' c' : ℝ} {X : ℕ → Form N l} (h : GoodF ν C c X) (hν : ν' ≤ ν)
    (hC : C ≤ C') (hc : c' ≤ c) : GoodF ν' C' c' X :=
  ⟨h.1.trans hC, fun m => (Lib.OneStep.wnorm_mono_Actions _ hν).trans ((h.2.1 m).trans (ENNReal.ofReal_le_ofReal hC)),
    fun m n hmn => (Lib.OneStep.wnorm_mono_Actions _ hν).trans ((h.2.2 m n hmn).trans
      (ENNReal.ofReal_le_ofReal (mul_exp_mono h.1 hC hc m)))⟩

theorem GoodR.mono {C c C' c' : ℝ} {x : ℕ → ℝ} (h : GoodR C c x) (hC : C ≤ C') (hc : c' ≤ c) :
    GoodR C' c' x :=
  ⟨h.1.trans hC, fun m => (h.2.1 m).trans hC, fun m n hmn => (h.2.2 m n hmn).trans
    (mul_exp_mono h.1 hC hc m)⟩

theorem ConvF.mono {l : ℕ} {ν ν' : ℝ} {X : ℕ → Form N l} (h : ConvF ν X) (hν : ν' ≤ ν) : ConvF ν' X := by
  obtain ⟨C, c, hc, h⟩ := h
  exact ⟨C, c, hc, h.mono hν le_rfl le_rfl⟩

/-! ## Algebra -/

theorem GoodF.sub {l : ℕ} {ν C₁ c₁ C₂ c₂ : ℝ} {X Y : ℕ → Form N l} (hX : GoodF ν C₁ c₁ X)
    (hY : GoodF ν C₂ c₂ Y) : GoodF ν (C₁ + C₂) (min c₁ c₂) (fun m => X m - Y m) := by
  refine ⟨add_nonneg hX.1 hY.1, fun m => ?_, fun m n hmn => ?_⟩
  · refine (Lib.OneStep.wnorm_sub_le _ _ ν).trans ((add_le_add (hX.2.1 m) (hY.2.1 m)).trans ?_)
    rw [← ENNReal.ofReal_add hX.1 hY.1]
  · have e : (X n - Y n) - (X m - Y m) = (X n - X m) - (Y n - Y m) := by abel
    rw [e]
    refine (Lib.OneStep.wnorm_sub_le _ _ ν).trans ((add_le_add (hX.2.2 m n hmn) (hY.2.2 m n hmn)).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hX.1 (Real.exp_pos _).le)
      (mul_nonneg hY.1 (Real.exp_pos _).le), add_mul]
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_exp_mono hX.1 le_rfl (min_le_left _ _) m)
      (mul_exp_mono hY.1 le_rfl (min_le_right _ _) m))

theorem GoodF.add {l : ℕ} {ν C₁ c₁ C₂ c₂ : ℝ} {X Y : ℕ → Form N l} (hX : GoodF ν C₁ c₁ X)
    (hY : GoodF ν C₂ c₂ Y) : GoodF ν (C₁ + C₂) (min c₁ c₂) (fun m => X m + Y m) := by
  refine ⟨add_nonneg hX.1 hY.1, fun m => ?_, fun m n hmn => ?_⟩
  · refine (Lib.Taylor.wnorm_add_le _ _ ν).trans ((add_le_add (hX.2.1 m) (hY.2.1 m)).trans ?_)
    rw [← ENNReal.ofReal_add hX.1 hY.1]
  · have e : (X n + Y n) - (X m + Y m) = (X n - X m) + (Y n - Y m) := by abel
    rw [e]
    refine (Lib.Taylor.wnorm_add_le _ _ ν).trans ((add_le_add (hX.2.2 m n hmn) (hY.2.2 m n hmn)).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hX.1 (Real.exp_pos _).le)
      (mul_nonneg hY.1 (Real.exp_pos _).le), add_mul]
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_exp_mono hX.1 le_rfl (min_le_left _ _) m)
      (mul_exp_mono hY.1 le_rfl (min_le_right _ _) m))

theorem ConvF.sub {l : ℕ} {ν : ℝ} {X Y : ℕ → Form N l} (hX : ConvF ν X) (hY : ConvF ν Y) :
    ConvF ν (fun m => X m - Y m) := by
  obtain ⟨C₁, c₁, h₁, hX⟩ := hX
  obtain ⟨C₂, c₂, h₂, hY⟩ := hY
  exact ⟨_, _, lt_min h₁ h₂, hX.sub hY⟩

theorem ConvF.add {l : ℕ} {ν : ℝ} {X Y : ℕ → Form N l} (hX : ConvF ν X) (hY : ConvF ν Y) :
    ConvF ν (fun m => X m + Y m) := by
  obtain ⟨C₁, c₁, h₁, hX⟩ := hX
  obtain ⟨C₂, c₂, h₂, hY⟩ := hY
  exact ⟨_, _, lt_min h₁ h₂, hX.add hY⟩

theorem ConvF.zero {l : ℕ} (ν : ℝ) : ConvF ν (fun _ => (0 : Form N l)) := by
  have h0 : ∀ ν : ℝ, (0 : Form N l).wnorm ν = 0 := fun ν => by
    unfold Form.wnorm
    simp only [ENNReal.iSup_eq_zero, ENNReal.tsum_eq_zero, mul_eq_zero, ENNReal.coe_eq_zero]
    intros
    right
    exact nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
  refine ⟨0, 1, one_pos, le_rfl, fun m => by rw [h0]; exact zero_le, fun m n _ => ?_⟩
  rw [sub_zero, h0]
  exact zero_le

theorem ConvF.sum {l : ℕ} {ν : ℝ} {ι : Type} (s : Finset ι) (X : ι → ℕ → Form N l)
    (h : ∀ i ∈ s, ConvF ν (X i)) : ConvF ν (fun m => ∑ i ∈ s, X i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConvF.zero (N := N) (l := l) ν
  | insert j s hj ih =>
    have := (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert hj] using this

theorem ConvF.shift {l : ℕ} {ν : ℝ} {X : ℕ → Form N l} (h : ConvF ν X) :
    ConvF ν (fun m => X (m + 1)) := by
  obtain ⟨C, c, hc, h0, h1, h2⟩ := h
  refine ⟨C, c, hc, h0, fun m => h1 (m + 1), fun m n hmn => (h2 (m + 1) (n + 1) (by omega)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0))⟩
  push_cast
  nlinarith

theorem GoodF.smul {l : ℕ} {ν C₁ c₁ C₂ c₂ : ℝ} {x : ℕ → ℝ} {X : ℕ → Form N l} (hx : GoodR C₁ c₁ x)
    (hX : GoodF ν C₂ c₂ X) : GoodF ν (2 * C₁ * C₂) (min c₁ c₂) (fun m => x m • X m) := by
  obtain ⟨hC₁, hx1, hx2⟩ := hx
  obtain ⟨hC₂, hX1, hX2⟩ := hX
  have hb : ∀ (r : ℝ) (F : Form N l) (A B : ℝ), |r| ≤ A → F.wnorm ν ≤ ENNReal.ofReal B → 0 ≤ A →
      (r • F).wnorm ν ≤ ENNReal.ofReal (A * B) := fun r F A B hr hF hA => by
    refine (Lib.OneStep.wnorm_smul_le r F ν).trans ?_
    rw [ENNReal.ofReal_mul hA]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa using hr)
  refine ⟨by positivity, fun m => ?_, fun m n hmn => ?_⟩
  · refine (hb _ _ _ _ (hx1 m) (hX1 m) hC₁).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · have e : x n • X n - x m • X m = x n • (X n - X m) + (x n - x m) • X m := by
      rw [smul_sub, sub_smul (x n) (x m) (X m)]; abel
    rw [e]
    refine (Lib.Taylor.wnorm_add_le _ _ ν).trans ((add_le_add (hb _ _ _ _ (hx1 n) (hX2 m n hmn) hC₁)
      (hb _ _ _ _ (hx2 m n hmn) (hX1 m) (by positivity))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_exp_mono hC₂ le_rfl (min_le_right c₁ c₂) m
    have h2 := mul_exp_mono hC₁ le_rfl (min_le_left c₁ c₂) m
    have he := (Real.exp_pos (-(min c₁ c₂ * m))).le
    nlinarith

theorem ConvF.smul {l : ℕ} {ν : ℝ} {x : ℕ → ℝ} {X : ℕ → Form N l} (hx : ConvR x) (hX : ConvF ν X) :
    ConvF ν (fun m => x m • X m) := by
  obtain ⟨C₁, c₁, h₁, hx⟩ := hx
  obtain ⟨C₂, c₂, h₂, hX⟩ := hX
  exact ⟨_, _, lt_min h₁ h₂, GoodF.smul hx hX⟩

/-! ## Numbers -/

theorem GoodR.add {C₁ c₁ C₂ c₂ : ℝ} {x y : ℕ → ℝ} (hx : GoodR C₁ c₁ x) (hy : GoodR C₂ c₂ y) :
    GoodR (C₁ + C₂) (min c₁ c₂) (fun m => x m + y m) := by
  refine ⟨add_nonneg hx.1 hy.1, fun m => (abs_add_le _ _).trans (add_le_add (hx.2.1 m) (hy.2.1 m)),
    fun m n hmn => ?_⟩
  have e : x n + y n - (x m + y m) = (x n - x m) + (y n - y m) := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((hx.2.2 m n hmn).trans
    (mul_exp_mono hx.1 le_rfl (min_le_left _ _) m)) ((hy.2.2 m n hmn).trans
    (mul_exp_mono hy.1 le_rfl (min_le_right _ _) m)))

theorem GoodR.mul {C₁ c₁ C₂ c₂ : ℝ} {x y : ℕ → ℝ} (hx : GoodR C₁ c₁ x) (hy : GoodR C₂ c₂ y) :
    GoodR (2 * C₁ * C₂) (min c₁ c₂) (fun m => x m * y m) := by
  obtain ⟨hC₁, hx1, hx2⟩ := hx
  obtain ⟨hC₂, hy1, hy2⟩ := hy
  refine ⟨by positivity, fun m => ?_, fun m n hmn => ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (hx1 m) (hy1 m) (abs_nonneg _) hC₁
    nlinarith
  · have e : x n * y n - x m * y m = x n * (y n - y m) + (x n - x m) * y m := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hx1 n) ((hy2 m n hmn).trans (mul_exp_mono hC₂ le_rfl (min_le_right c₁ c₂) m))
      (abs_nonneg _) hC₁
    have h2 := mul_le_mul ((hx2 m n hmn).trans (mul_exp_mono hC₁ le_rfl (min_le_left c₁ c₂) m))
      (hy1 m) (abs_nonneg _) (by positivity)
    nlinarith

theorem ConvR.add {x y : ℕ → ℝ} (hx : ConvR x) (hy : ConvR y) : ConvR (fun m => x m + y m) := by
  obtain ⟨C₁, c₁, h₁, hx⟩ := hx
  obtain ⟨C₂, c₂, h₂, hy⟩ := hy
  exact ⟨_, _, lt_min h₁ h₂, hx.add hy⟩

theorem ConvR.mul {x y : ℕ → ℝ} (hx : ConvR x) (hy : ConvR y) : ConvR (fun m => x m * y m) := by
  obtain ⟨C₁, c₁, h₁, hx⟩ := hx
  obtain ⟨C₂, c₂, h₂, hy⟩ := hy
  exact ⟨_, _, lt_min h₁ h₂, hx.mul hy⟩

theorem ConvR.const (a : ℝ) : ConvR (fun _ => a) :=
  ⟨|a|, 1, one_pos, abs_nonneg a, fun _ => le_rfl, fun m n _ => by
    rw [sub_self, abs_zero]; exact mul_nonneg (abs_nonneg a) (Real.exp_pos _).le⟩

/-- Polynomials of convergent numbers converge. -/
theorem ConvR.eval {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x : Fin k → ℕ → ℝ) (hx : ∀ i, ConvR (x i)) :
    ConvR (fun m => MvPolynomial.eval (fun i => x i m) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using ConvR.const a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hx i)

/-! ## Limits -/

theorem GoodR.limit {C c : ℝ} {x : ℕ → ℝ} (hc : 0 < c) (h : GoodR C c x) :
    ∃ xinf : ℝ, ∀ m, |x m - xinf| ≤ C * Real.exp (-(c * m)) := by
  obtain ⟨hC, -, h2⟩ := h
  have hb : Tendsto (fun N : ℕ => 2 * (C * Real.exp (-(c * N)))) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => Real.exp (-(c * N))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    simpa using (this.const_mul C).const_mul 2
  have hcs : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (C * Real.exp (-(c * N)))) (fun n m N hn hm => ?_) hb
    rw [Real.dist_eq]
    have e : x n - x m = (x n - x N) - (x m - x N) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [h2 N n hn, h2 N m hm]
  obtain ⟨xinf, hlim⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨xinf, fun m => ?_⟩
  have ht : Tendsto (fun n => |x m - x n|) atTop (𝓝 |x m - xinf|) :=
    (tendsto_const_nhds.sub hlim).abs
  refine le_of_tendsto ht (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
  rw [abs_sub_comm]
  exact h2 m n hn

end YMFlow.M2.Proofs.PertConv
