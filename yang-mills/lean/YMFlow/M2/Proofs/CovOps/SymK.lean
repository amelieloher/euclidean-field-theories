module

public import YMFlow.M2.Proofs.CovOps.SymC
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.SUChart.PJ1
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor29

/-!
# x.covops, helper: the lower bound for the symbol of `𝒦 + ∇^{(t)}∇^{(t)*}` at `t = 0`

The symbol is `K̂_∞ + hh*` on each component, and `K̂_∞ ≥ cK̂_0 = c(|h|² - hh*)` (l.km (ii)), so it is at least
`c₀|h|²` for `c₀ ≤ c ≤ 1`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem blk_psd (M : Matrix Dir Dir ℂ) (h : M.PosSemidef) : (Lib.Taylor.blk N M).PosSemidef := by
  classical
  have h1 := (Matrix.PosSemidef.one (n := LieIdx N) (R := ℂ)).kronecker h
  have h2 := h1.submatrix (fun a : CellIdx 1 N => (a.2.2, a.2.1))
  have e : Lib.Taylor.blk N M = (Matrix.kroneckerMap (fun x y => x * y) (1 : Matrix (LieIdx N) (LieIdx N) ℂ) M).submatrix
      (fun a : CellIdx 1 N => (a.2.2, a.2.1)) (fun a : CellIdx 1 N => (a.2.2, a.2.1)) := by
    ext a a'
    simp [Lib.Taylor.blk, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [e]
  exact h2

/-- The symbol of `𝒦` at `t = 0`. -/
theorem Kcoarse_symbol (W0 : LocalAction N c Cj) (X : Lie N) (Kinf : Kern)
    (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y)
    {Oz : Pt ℤ → Fin 3 → Matrix (CellIdx 1 N) (CellIdx 1 N) ℝ}
    (h : (Kcoarse W0 X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Oz) (k : Dir → ℝ) :
    tSymbol Oz 0 k = Lib.Taylor.blk N (Kinf.symbolK k) := by
  ext a a'
  have e : ∀ z, Oz z 0 a a' = if a.2.2 = a'.2.2 then Kinf (0, a.2.1) (z, a'.2.1) else 0 := fun z => by
    rw [← Lib.Taylor.cov_zero h 0 z, Kcoarse_zero W0 X Kinf hK, Lib.Misc.link_fst_one, Lib.Misc.link_fst_one, zero_add]
  simp only [tSymbol, e, Lib.Taylor.blk]
  split_ifs
  · simp only [Kern.symbolK, Matrix.of_apply]
    refine tsum_congr fun z => ?_
    congr 1
    unfold ewave kdot
    push_cast
    rw [mul_comm]
  · simp

theorem tSymbol_add {ι κ : Type} [Fintype ι] [Fintype κ] {adE : Matrix ι ι ℝ} {adE' : Matrix κ κ ℝ}
    {O O' : TKernel ι κ} {Oz Oz' : Pt ℤ → Fin 3 → Matrix ι κ ℝ} (h : O.IsCovariantWith adE adE' Oz)
    (h' : O'.IsCovariantWith adE adE' Oz') (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (Oz + Oz') n k = tSymbol Oz n k + tSymbol Oz' n k := by
  have hs : ∀ {O : TKernel ι κ} {Oz : Pt ℤ → Fin 3 → Matrix ι κ ℝ}, O.IsCovariantWith adE adE' Oz → ∀ i j,
      Summable fun z => ((Oz z n i j : ℝ) : ℂ) * ewave k z := fun h i j =>
    Summable.of_norm ((cov_summable h n i j).congr fun z => by
      rw [norm_mul, Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  ext i j
  simp only [tSymbol, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul]
  exact (hs h i j).tsum_add (hs h' i j)

/-- **The symbol of `𝒦 + ∇^{(t)}∇^{(t)*}` at `t = 0` is at least `c₀|h|²`**, with its covariance. -/
theorem gradgrad (hC : M2.Covariant.Stmt) (W0 : LocalAction N c Cj) (X : Lie N) (Kinf : Kern)
    (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y) {c₁ c₀ : ℝ} (h01 : c₀ ≤ c₁) (h1 : c₁ ≤ 1)
    (hL : ∀ k, (c₁ : ℂ) • symbolK0 k ≤ Kinf.symbolK k) :
    M2.IsCov (M2.adCell X 1) (M2.adCell X 1) (Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj) ∧
    ∀ Pz, (Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj).IsCovariantWith
        (M2.adCell X 1) (M2.adCell X 1) Pz →
      ∀ k, (tSymbol Pz 0 k - ((c₀ * M2.hSq k : ℝ) : ℂ) •
        (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ)).PosSemidef := by
  obtain ⟨Oz, hO⟩ := Lib.Taylor.gradCoarse_cov X
  obtain ⟨Kz, hKz⟩ := Lib.SUChart.isCov_Kcoarse W0 X
  have P1 := hC.2.1
  have hZ : (0 : TKernel (FunIdx 1 N) (FunIdx 1 N)).IsCovariantWith (M2.adFun X 1) (M2.adFun X 1)
      (fun z n => if z = 0 ∧ n = 0 then 0 else 0) :=
    Lib.Taylor.isCovariantWith_const 0 (by simp) (fun n y y' => by simp)
  have hA := P1 (CellIdx 1 N) (FunIdx 1 N) (FunIdx 1 N) (M2.adCell X 1) (M2.adFun X 1) (M2.adFun X 1)
    (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adFun_transpose X 1) (Lib.Taylor.adFun_transpose X 1) _ _ Oz _ hO hZ
  obtain ⟨Az, hAz⟩ := hA.2.1
  have hB := P1 (CellIdx 1 N) (FunIdx 1 N) (CellIdx 1 N) (M2.adCell X 1) (M2.adFun X 1) (M2.adCell X 1)
    (Lib.Taylor.adCell_transpose X 1) (Lib.Taylor.adFun_transpose X 1) (Lib.Taylor.adCell_transpose X 1) _ _ Oz Az hO hAz
  obtain ⟨Bz, hBz⟩ := hB.1
  refine ⟨⟨_, Lib.Taylor.isCovariantWith_add hKz hBz⟩, fun Pz hPz k => ?_⟩
  rw [Lib.Misc.coef_unique hPz (Lib.Taylor.isCovariantWith_add hKz hBz), tSymbol_add hKz hBz, Kcoarse_symbol W0 X Kinf hK hKz,
    (hB.2.2.2 Bz hBz k).1, hA.2.2.1 Az hAz 0 k, (Lib.Taylor.tSymbol_gradCoarse X hO k).1]
  have hh : 0 ≤ M2.hSq k := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have p1 : (Lib.Taylor.blk N (Kinf.symbolK k - (c₁ : ℂ) • symbolK0 k)).PosSemidef :=
    blk_psd _ (Matrix.le_iff.1 (hL k))
  have p2 : (((1 - c₁ : ℝ) : ℂ) • ((Lib.Taylor.hcol k : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ) *
      (Lib.Taylor.hcol k).conjTranspose)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose _).smul (by exact_mod_cast sub_nonneg.2 h1)
  have p3 : ((((c₁ - c₀) * M2.hSq k : ℝ) : ℂ) • (1 : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast mul_nonneg (sub_nonneg.2 h01) hh)
  have e1 : Lib.Taylor.blk N (Kinf.symbolK k - (c₁ : ℂ) • symbolK0 k) =
      Lib.Taylor.blk N (Kinf.symbolK k) - (c₁ : ℂ) • Lib.Taylor.blk N (symbolK0 k) := by
    ext a a'
    simp only [Lib.Taylor.blk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e1, Lib.Taylor.blk_symbolK0] at p1
  convert (p1.add p2).add p3 using 1
  push_cast
  module

end YMFlow.M2.Proofs.CovOps
