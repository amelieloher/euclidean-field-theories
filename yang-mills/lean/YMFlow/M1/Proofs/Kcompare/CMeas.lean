module

public import YMFlow.M1.Proofs.Kcompare.Event
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Kcompare, helper: `P̃_V` is a probability measure and `V ↦ ⟨f⟩(V)` is Borel (Step 2)

Copied from the CondLaw and PolyZero helpers (proofs of other nodes may not be imported): the density
of `P̃_V` is bounded above and below, so `P̃_V` is a probability measure; `V ↦ P̃_V` is a Markov kernel,
so `V ↦ ∫ g(·, V) dP̃_V` is Borel for Borel `g`; the fields `A(U,V)`, `B(V)` and the cut-off `χ` are
Borel.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## The density of `P̃_V` -/

/-! ## The fields of Definition 6.6 are Borel -/

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-! ## Bounds on `χ` and `A` -/

open Classical in
theorem norm_Afld_lt (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (hL : 0 < Real.log (F.βs m))
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (h : S.chi U V ≠ 0) (e : Link (Torus (F.side m))) :
    ‖S.Afld U V e‖ < 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
  have hp : 0 < Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_pos_of_pos hL _
  by_cases he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · unfold EventSetting.chi at h
    have h1 := (Finset.prod_ne_zero_iff.1 h) e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have : 2 ≤ ‖S.Afld U V e‖ / Real.log (F.βs m) ^ (2 * D + 7) := by
      rw [le_div_iff₀ hp]; linarith
    exact h1 (hχ.2.2.2 _ this)
  · have : S.Afld U V e = 0 := by
      unfold EventSetting.Afld
      rw [if_neg he]
    rw [this, norm_zero]
    linarith

theorem norm_Bfld_le (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 1 < F.βs m)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (f : Link (Torus (F.side (m + 1)))) :
    ‖S.Bfld V f‖ ≤ Real.log (F.βs m) ^ D := by
  classical
  have hs : 0 < S.s := Real.rpow_pos_of_pos (by linarith) _
  have h0 : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg (Real.log_nonneg hα.le) _
  unfold EventSetting.Bfld
  split_ifs with h
  · have := (S.event V h.1 f h.2).2
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs]
    exact this
  · simpa using h0

end YMFlow.M1.Kcompare
