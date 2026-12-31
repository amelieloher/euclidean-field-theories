module

public import YMFlow.M2.Proofs.Slope.Cmp
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Torus.PJ2
import YMFlow.Lib.Torus.PJ3

/-!
# l.slope, helper: the resolvent `(□ + η²)⁻¹` (11:415-441)

For a family `□_l` of covariant `t`-kernels with the symbols `|k|² + D`, `P₁`, `P₂` (`SqData`; `□̂_0 ≥ c|h|²`) the
`t`-kernel `(□ + η²)⁻¹` is covariant, its symbols satisfy the recursion `RecData` (l.covariant (i), (iii)), and
so the symbol of order `t²` is the one of the model up to `O(⟨k⟩⁻⁵)` (`SqData.resolvent`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff ComplexOrder

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## A quadratic lower bound and the inverse -/

/-! ## The coefficients of constants -/

/-! ## The resolvent -/

variable {Λ : Type} {e : Λ → ℝ}

/-- The data of a family `□_l` (11:415-424). -/
structure SqData (e : Λ → ℝ) (A : Λ → Matrix ι ι ℝ) (Po : Λ → Matrix ι ι ℂ) (B : Λ → TKernel ι ι)
    (Bz : Λ → Pt ℤ → Fin 3 → Matrix ι ι ℝ) (D : Λ → Lib.Torus.MF ι ι) : Prop where
  he : Lib.Torus.EOk e
  hAt : ∀ l, (A l).transpose = -A l
  hA : ∃ B, ∀ l, Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B
  hPo : ∃ B, ∀ l, Lib.Misc.mb (Po l) ≤ B
  cov : ∀ l, (B l).IsCovariantWith (A l) (A l) (Bz l)
  sym : ∀ l k, tSymbol (Bz l) 0 k = mS ι 0 k + D l k
  hD : Lib.Torus.OS e 2 3 D
  hP1 : Lib.Torus.OS e 1 0 fun l => tSymbol (Bz l) 1
  hP1o : Lib.Torus.OS e 1 1 fun l k => tSymbol (Bz l) 1 k - Po l
  hP2 : Lib.Torus.OS e 0 0 fun l => tSymbol (Bz l) 2
  pos : ∃ c : ℝ, 0 < c ∧ ∀ l k,
    (tSymbol (Bz l) 0 k - ((c * M2.hSq k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef

omit [Fintype ι] in
theorem mS_split (η : ℝ) (k : Dir → ℝ) : mS ι η k = mS ι 0 k + ((η ^ 2 : ℝ) : ℂ) • 1 := by
  rw [mS, mS, Lib.Torus.jw_sq, Lib.Torus.jw_sq, ← add_smul]
  congr 1
  push_cast
  ring

namespace SqData

variable {A : Λ → Matrix ι ι ℝ} {Po : Λ → Matrix ι ι ℂ} {B : Λ → TKernel ι ι}
  {Bz : Λ → Pt ℤ → Fin 3 → Matrix ι ι ℝ} {D : Λ → Lib.Torus.MF ι ι}

theorem cov_shift (H : SqData e A Po B Bz D) (l : Λ) (s : ℝ) :
    (B l + s • TKernel.one).IsCovariantWith (A l) (A l) (Bz l + Lib.Torus.cz ι s) :=
  Lib.Taylor.isCovariantWith_add (H.cov l) (Lib.Torus.cov_cz (A l) s)

theorem sym_shift (hC : M2.Covariant.Stmt) (H : SqData e A Po B Bz D) (l : Λ) (s : ℝ) (k : Dir → ℝ) :
    tSymbol (Bz l + Lib.Torus.cz ι s) 0 k = tSymbol (Bz l) 0 k + (s : ℂ) • 1 ∧
      tSymbol (Bz l + Lib.Torus.cz ι s) 1 k = tSymbol (Bz l) 1 k ∧ tSymbol (Bz l + Lib.Torus.cz ι s) 2 k = tSymbol (Bz l) 2 k := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Lib.Torus.tSymbol_add hC (H.cov l) (Lib.Torus.cov_cz (A l) s), Lib.Torus.tSymbol_cz] <;> simp

theorem posDef (hC : M2.Covariant.Stmt) (H : SqData e A Po B Bz D) (l : Λ) {s : ℝ} (hs : 0 < s)
    {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} (hO : (B l + s • TKernel.one).IsCovariantWith (A l) (A l) Oz)
    (k : Dir → ℝ) : (tSymbol Oz 0 k).PosDef := by
  obtain ⟨c, hc, hp⟩ := H.pos
  rw [Lib.Misc.coef_unique hO (H.cov_shift l s), (H.sym_shift hC l s k).1]
  exact Lib.Torus.posDef_shift (mul_nonneg hc.le (Lib.Torus.hSq_nonneg k)) hs (hp l k)

/-- **The symbol of `(□ + η²)⁻¹` at `t²`** (11:441). -/
theorem resolvent (hC : M2.Covariant.Stmt) (H : SqData e A Po B Bz D) :
    ∃ Rz : Λ → Pt ℤ → Fin 3 → Matrix ι ι ℝ,
      (∀ l, (B l + (e l ^ 2) • TKernel.one).inv.IsCovariantWith (A l) (A l) (Rz l)) ∧
      Lib.Torus.Ord0 e (-5) fun l k => tSymbol (Rz l) 2 k - -(gS ι (e l) k * RecData.Mn A Po e l k) := by
  have hs : ∀ l, 0 < e l ^ 2 := fun l => pow_pos (H.he l).1 2
  have h3 := fun l => hC.2.2.2.1.2.1 ι (A l) (H.hAt l) _ _ (H.cov_shift l (e l ^ 2)) fun k =>
    (H.posDef hC l (hs l) (H.cov_shift l (e l ^ 2)) k).isUnit
  choose Rz hRz using fun l => (h3 l).1
  refine ⟨Rz, hRz, ?_⟩
  have h1 := fun l k => (hC.2.1 ι ι ι (A l) (A l) (A l) (H.hAt l) (H.hAt l) (H.hAt l) _ _ _ _
    (H.cov_shift l (e l ^ 2)) (hRz l)).2.2.2 (Lib.Torus.cz ι 1) ((h3 l).2.1.symm ▸ Lib.Torus.cov_one (A l)) k
  have hs0 : ∀ l k, tSymbol (Bz l + Lib.Torus.cz ι (e l ^ 2)) 0 k = mS ι (e l) k + D l k := fun l k => by
    rw [(H.sym_shift hC l _ k).1, H.sym, mS_split (e l) k]; abel
  have f0 : ∀ l, tSymbol (Bz l + Lib.Torus.cz ι (e l ^ 2)) 0 = fun k => mS ι (e l) k + D l k := fun l => funext (hs0 l)
  have f1 : ∀ l, tSymbol (Bz l + Lib.Torus.cz ι (e l ^ 2)) 1 = tSymbol (Bz l) 1 := fun l =>
    funext fun k => (H.sym_shift hC l _ k).2.1
  have f2 : ∀ l, tSymbol (Bz l + Lib.Torus.cz ι (e l ^ 2)) 2 = tSymbol (Bz l) 2 := fun l =>
    funext fun k => (H.sym_shift hC l _ k).2.2
  simp only [f0, f1, f2, Lib.Torus.tSymbol_cz, if_true, Complex.ofReal_one, one_smul, one_ne_zero, if_false,
    show (2 : Fin 3) ≠ 0 by decide] at h1
  have h0 : Lib.Torus.Ord0 e (-2) fun l => tSymbol (Rz l) 0 := by
    obtain ⟨c, hc, hp⟩ := H.pos
    refine Lib.Torus.ord0_of_entries fun i j => ⟨(min (c / 4) 1)⁻¹, fun l k hk => ?_⟩
    have hm : 0 < min (c / 4) 1 := lt_min (by positivity) one_pos
    have hj := Lib.Torus.jw_pos (H.he l).1 k
    have hb : min (c / 4) 1 * Lib.Torus.jw (e l) k ^ 2 ≤ c * M2.hSq k + e l ^ 2 := by
      rw [Lib.Torus.jw_sq, mul_add]
      have hS : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have a1 := mul_le_mul_of_nonneg_right (min_le_left (c / 4) 1) hS
      have a2 := mul_le_mul_of_nonneg_right (min_le_right (c / 4) 1) (hs l).le
      have a3 := mul_le_mul_of_nonneg_left (Lib.Torus.hSq_ge hk) hc.le
      linarith
    have hM : ((mS ι (e l) k + D l k) - ((min (c / 4) 1 * Lib.Torus.jw (e l) k ^ 2 : ℝ) : ℂ) •
        (1 : Matrix ι ι ℂ)).PosSemidef := by
      have p1 : ((((c * M2.hSq k + e l ^ 2) - min (c / 4) 1 * Lib.Torus.jw (e l) k ^ 2 : ℝ) : ℂ) •
          (1 : Matrix ι ι ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hb)
      convert (hp l k).add p1 using 1
      rw [H.sym, mS_split (e l) k]
      push_cast
      module
    have := Lib.Torus.entry_inv_le (mul_pos hm (pow_pos hj 2)) hM (h1 l k).1.symm i j
    rwa [mul_inv, ← zpow_natCast, ← zpow_neg] at this
  refine RecData.main (P1 := fun l => tSymbol (Bz l) 1) (P2 := fun l => tSymbol (Bz l) 2)
    (R0 := fun l => tSymbol (Rz l) 0) (R1 := fun l => tSymbol (Rz l) 1) (D := D)
    { he := H.he, hA := H.hA, hPo := H.hPo, hD := H.hD, hP1 := H.hP1, hP1o := H.hP1o, hP2 := H.hP2,
      s0 := fun l => Lib.Torus.sm_tSymbol hC (hRz l) 0, s1 := fun l => Lib.Torus.sm_tSymbol hC (hRz l) 1,
      s2 := fun l => Lib.Torus.sm_tSymbol hC (hRz l) 2, h0 := h0, r0 := fun l k => (h1 l k).1.symm,
      r1 := fun l k => (h1 l k).2.1.symm, r2 := fun l k => ?_ }
  have := (h1 l k).2.2.symm
  simpa only using this

end SqData

end YMFlow.M2.Proofs.Slope
