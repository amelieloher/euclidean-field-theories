module

public import YMFlow.M2.Proofs.Slope.Res
public import YMFlow.M2.Proofs.Slope.Val
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Torus.PJ2

/-!
# l.slope, helper: the symbols of `□ = 𝒦 + ∇^{(t)}∇^{(t)*}` (11:415-436)

`□̂_0 = |k|² + D`, `D = K̂_∞ - K̂_0 + |h|² - |k|² = O(|k|³)` independent of `X`; `□̂_1`, `□̂_2` are bounded with one
(no) derivative uniformly in `X`, and `□̂_1(0) = -2 ad_X Ω`. The same data for `∇^{(t)*}∇^{(t)}`, whose symbol is
`|h|²`. The block symbols (`blk`, `hvec_eq`, `hcol_mul_hcolH`, `blk_symbolK0`) and `cov_zero`, `link_fst_one` are copied
from `Proofs/CovOps/SymK.lean`, `SymC.lean`, `Zero.lean`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff ComplexOrder

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Block symbols (copied) -/

/-- The symbol of `𝒦` at `t = 0`, from x.covops. -/
theorem Kcoarse_symbol {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (X : Lie N) (Kinf : Kern)
    (hK : ∀ (y y' : Pt ℤ) (a a' : CellIdx 1 N), Kcoarse W0 X 0 y y' a a' =
      if a.2.2 = a'.2.2 then Kinf (a.link y) (a'.link y') else 0)
    {Oz : Pt ℤ → Fin 3 → Matrix (CellIdx 1 N) (CellIdx 1 N) ℝ}
    (h : (Kcoarse W0 X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Oz) (k : Dir → ℝ) :
    tSymbol Oz 0 k = Lib.Taylor.blk N (Kinf.symbolK k) := by
  ext a a'
  have e : ∀ z, Oz z 0 a a' = if a.2.2 = a'.2.2 then Kinf (0, a.2.1) (z, a'.2.1) else 0 := fun z => by
    rw [← Lib.Taylor.cov_zero h 0 z, hK, Lib.Misc.link_fst_one, Lib.Misc.link_fst_one, zero_add]
  simp only [tSymbol, e, Lib.Taylor.blk]
  split_ifs
  · simp only [Kern.symbolK, Matrix.of_apply]
    refine tsum_congr fun z => ?_
    congr 1
    unfold ewave kdot
    push_cast
    rw [mul_comm]
  · simp

/-! ## The difference `D` -/

theorem cos_cubic (x : ℝ) : |2 - 2 * Real.cos x - x ^ 2| ≤ 5 * |x| ^ 3 := by
  have h0 := abs_nonneg x
  rcases le_total |x| 1 with h | h
  · have h1 := Real.cos_bound h
    have h2 : |x| ^ 4 ≤ |x| ^ 3 := pow_le_pow_of_le_one h0 h (by norm_num)
    have h3 : 0 ≤ |x| ^ 3 := by positivity
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · have h1 := Real.neg_one_le_cos x
    have h2 := Real.cos_le_one x
    have h3 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h (by norm_num)
    have h4 : 1 ≤ |x| ^ 3 := one_le_pow₀ h
    have h5 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h6 : 0 ≤ |x| ^ 2 := by positivity
    rw [h5, abs_le]
    constructor <;> linarith

theorem hSq_sub_le (k : Dir → ℝ) : |M2.hSq k - Lib.Torus.jw 0 k ^ 2| ≤ 20 * ‖k‖ ^ 3 := by
  have e : M2.hSq k - Lib.Torus.jw 0 k ^ 2 = ∑ i, (2 - 2 * Real.cos (k i) - k i ^ 2) := by
    rw [Lib.Torus.jw_sq, M2.hSq, Finset.sum_sub_distrib]
    simp only [Lib.Torus.normSq_exp_sub_one]
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ : Dir => 5 * ‖k‖ ^ 3) fun i _ => (cos_cubic (k i)).trans ?_).trans ?_)
  · have : |k i| ^ 3 ≤ ‖k‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 3
    linarith
  · simp
    linarith

/-- `D = K̂_∞ + hh* - |k|²`. -/
def Dbox (N : ℕ) (Kinf : Kern) : Lib.Torus.MF (CellIdx 1 N) (CellIdx 1 N) := fun k =>
  Lib.Taylor.blk N (Kinf.symbolK k) + hh N k * (hh N k).conjTranspose - mS (CellIdx 1 N) 0 k

theorem Dbox_bound (Kinf : Kern) {C : ℝ}
    (hC : ∀ k : Dir → ℝ, mnorm (Kinf.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4) (a b : CellIdx 1 N) :
    ∃ C' : ℝ, ∀ k, ‖k‖ ≤ 19 → ‖Dbox N Kinf k a b‖ ≤ C' * ‖k‖ ^ 3 := by
  refine ⟨|C| * 304 + 20, fun k hk => ?_⟩
  have e : Dbox N Kinf k = Lib.Taylor.blk N (Kinf.symbolK k - symbolK0 k) +
      ((M2.hSq k - Lib.Torus.jw 0 k ^ 2 : ℝ) : ℂ) • (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ) := by
    have e1 : Lib.Taylor.blk N (Kinf.symbolK k - symbolK0 k) = Lib.Taylor.blk N (Kinf.symbolK k) - Lib.Taylor.blk N (symbolK0 k) := by
      ext a a'
      simp only [Lib.Taylor.blk, Matrix.sub_apply]
      split_ifs <;> simp
    rw [e1, Lib.Taylor.blk_symbolK0, Dbox, mS]
    simp only [hh]
    push_cast
    module
  have hn := norm_nonneg k
  have b1 : ‖Lib.Taylor.blk N (Kinf.symbolK k - symbolK0 k) a b‖ ≤ |C| * 304 * ‖k‖ ^ 3 := by
    have h1 : ‖Lib.Taylor.blk N (Kinf.symbolK k - symbolK0 k) a b‖ ≤ mnorm (Kinf.symbolK k - symbolK0 k) := by
      simp only [Lib.Taylor.blk]
      split_ifs
      · exact (norm_le_pi_norm (fun j => (Kinf.symbolK k - symbolK0 k) a.2.1 j) b.2.1).trans
          (norm_le_pi_norm (fun i j => (Kinf.symbolK k - symbolK0 k) i j) a.2.1)
      · rw [norm_zero]; exact norm_nonneg _
    have h2 : kEuc k ^ 4 ≤ (2 * ‖k‖) ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Lib.Misc.kEuc_le_two_norm k) 4
    have h3 : (2 * ‖k‖) ^ 4 ≤ 304 * ‖k‖ ^ 3 := by
      have : 0 ≤ ‖k‖ ^ 3 := by positivity
      nlinarith
    calc _ ≤ C * kEuc k ^ 4 := h1.trans (hC k)
      _ ≤ |C| * kEuc k ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (Real.sqrt_nonneg _) 4)
      _ ≤ |C| * (304 * ‖k‖ ^ 3) := mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg C)
      _ = _ := by ring
  have b2 : ‖(((M2.hSq k - Lib.Torus.jw 0 k ^ 2 : ℝ) : ℂ) • (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ)) a b‖ ≤
      20 * ‖k‖ ^ 3 := by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ) a b‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    calc _ ≤ |M2.hSq k - Lib.Torus.jw 0 k ^ 2| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hSq_sub_le k
  rw [e, Matrix.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add b1 b2)

/-! ## The symbols of `∇∇*` -/

theorem box_sym (hC : M2.Covariant.Stmt) {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (X : Lie N)
    {Kz : Pt ℤ → Fin 3 → Matrix (CellIdx 1 N) (CellIdx 1 N) ℝ}
    (hK : (Kcoarse W0 X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Kz) :
    ∃ Bz, (Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj).IsCovariantWith
        (M2.adCell X 1) (M2.adCell X 1) Bz ∧ ∀ k,
      tSymbol Bz 0 k = tSymbol Kz 0 k + hh N k * (hh N k).conjTranspose ∧
      tSymbol Bz 1 k = tSymbol Kz 1 k + moyal1 (M2.adCell X 1) (hh N) (fun k => (hh N k).conjTranspose) k ∧
      tSymbol Bz 2 k = tSymbol Kz 2 k + moyal2 (M2.adCell X 1) (hh N) (fun k => (hh N k).conjTranspose) k := by
  obtain ⟨Oz, hO⟩ := Lib.Taylor.gradCoarse_cov X
  have P1 := hC.2.1
  have hA := P1 (CellIdx 1 N) (FunIdx 1 N) (FunIdx 1 N) (M2.adCell X 1) (M2.adFun X 1) (M2.adFun X 1)
    (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adFun_transpose X 1) (Lib.Taylor.adFun_transpose X 1) _ _ Oz _ hO (Lib.Torus.cov_one (M2.adFun X 1))
  obtain ⟨Az, hAz⟩ := hA.2.1
  have hB := P1 (CellIdx 1 N) (FunIdx 1 N) (CellIdx 1 N) (M2.adCell X 1) (M2.adFun X 1) (M2.adCell X 1)
    (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adFun_transpose X 1) (Lib.Taylor.adCell_transpose X 1) _ _ Oz Az hO hAz
  obtain ⟨Gz, hGz⟩ := hB.1
  refine ⟨_, Lib.Taylor.isCovariantWith_add hK hGz, fun k => ?_⟩
  have s0 : tSymbol Oz 0 = hh N := funext fun k => (Lib.Taylor.tSymbol_gradCoarse X hO k).1
  have s1 : tSymbol Oz 1 = fun _ => 0 := funext fun k => (Lib.Taylor.tSymbol_gradCoarse X hO k).2.1
  have s2 : tSymbol Oz 2 = fun _ => 0 := funext fun k => (Lib.Taylor.tSymbol_gradCoarse X hO k).2.2
  have a0 : tSymbol Az 0 = fun k => (hh N k).conjTranspose := funext fun k => by rw [hA.2.2.1 Az hAz 0 k, s0]
  have a1 : tSymbol Az 1 = fun _ => 0 := funext fun k => by rw [hA.2.2.1 Az hAz 1 k, s1]; simp
  have a2 : tSymbol Az 2 = fun _ => 0 := funext fun k => by rw [hA.2.2.1 Az hAz 2 k, s2]; simp
  obtain ⟨g0, g1, g2⟩ := hB.2.2.2 Gz hGz k
  rw [s0, a0] at g0
  rw [s0, s1, a0, a1] at g1
  rw [s0, s1, s2, a0, a1, a2, Lib.Taylor.moyal1_zero_right, Lib.Taylor.moyal1_zero_left] at g2
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at g1 g2
  rw [Lib.Torus.tSymbol_add hC hK hGz, Lib.Torus.tSymbol_add hC hK hGz, Lib.Torus.tSymbol_add hC hK hGz, g0, g1, g2]
  exact ⟨rfl, rfl, rfl⟩

/-- The order `t` of `𝒦∇ = 0` (11:430). -/
theorem ker_sym (hC : M2.Covariant.Stmt) {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (X : Lie N)
    {Kz : Pt ℤ → Fin 3 → Matrix (CellIdx 1 N) (CellIdx 1 N) ℝ}
    (hK : (Kcoarse W0 X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Kz)
    (h0 : (Kcoarse W0 X).mul (gradCoarse X) = 0) (k : Dir → ℝ) :
    tSymbol Kz 1 k * hh N k + moyal1 (M2.adCell X 1) (tSymbol Kz 0) (hh N) k = 0 := by
  obtain ⟨Oz, hO⟩ := Lib.Taylor.gradCoarse_cov X
  have hZ : ((Kcoarse W0 X).mul (gradCoarse X)).IsCovariantWith (M2.adCell X 1) (M2.adFun X 1)
      (fun z n => if z = 0 ∧ n = 0 then 0 else 0) := by
    rw [h0]
    exact Lib.Taylor.isCovariantWith_const 0 (by simp) (fun n y y' => by simp)
  have h := ((hC.2.1 (CellIdx 1 N) (CellIdx 1 N) (FunIdx 1 N) (M2.adCell X 1) (M2.adCell X 1) (M2.adFun X 1)
    (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adFun_transpose X 1) _ _ Kz Oz hK hO).2.2.2 _ hZ k).2.1
  have s0 : tSymbol Oz 0 = hh N := funext fun k => (Lib.Taylor.tSymbol_gradCoarse X hO k).1
  have s1 : tSymbol Oz 1 = fun _ => 0 := funext fun k => (Lib.Taylor.tSymbol_gradCoarse X hO k).2.1
  have z1 : tSymbol (fun z n => if z = 0 ∧ n = 0 then (0 : Matrix (CellIdx 1 N) (FunIdx 1 N) ℝ) else 0) 1 k = 0 := by
    ext i j; simp [tSymbol]
  rw [z1, s0, s1, Matrix.mul_zero, zero_add] at h
  exact h.symm

end YMFlow.M2.Proofs.Slope
