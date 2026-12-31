module
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.PowerSeries.Inverse
public import YMFlow.Lib.Poly.PC1

/-!
# x.polybridge, helper: the weighted `ℓ¹` norms of kernels

`nrm r ρ₀ F = Σ_s e^{r max(ρ₀, rad s)} |F s|`, `rad s` the largest distance of a slot of `s` from the anchor set (the
weight of `polyLocNorm`; `ρ₀` is the distance of slots fixed outside, e.g. the slot of a derivative), and
`tot r ρ₀ P D = Σ_{d ≤ D} nrm r ρ₀ (P d)`. For a family of degree at most `D`, `polyLocNorm = tot` (`polyLocNorm_eq`).
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow YMFlow.M2

section Gen

variable {N : ℕ} {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] (pos : X → Pt R) (Ys : Finset (Pt R))

variable {pos Ys}

theorem nrm_mono_rate {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (ρ0 : ℕ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) :
    Lib.Poly.nrm pos Ys r ρ0 F ≤ Lib.Poly.nrm pos Ys r' ρ0 F :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (Lib.Poly.exp_le_exp_of hr hrr le_rfl) (abs_nonneg _)

theorem tot_mono_rate {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (ρ0 : ℕ) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ)
    (D : ℕ) : Lib.Poly.tot pos Ys r ρ0 P D ≤ Lib.Poly.tot pos Ys r' ρ0 P D :=
  Finset.sum_le_sum fun _ _ => nrm_mono_rate hr hrr _ _

theorem polyLocNorm_eq (r : ℝ) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) {D : ℕ} (hP : ∀ d, D < d → P d = 0) :
    polyLocNorm pos Ys r P = ENNReal.ofReal (Lib.Poly.tot pos Ys r 0 P D) := by
  have e : ∀ d, ∑' s : Fin d → X × LieIdx N,
      ENNReal.ofReal (Real.exp (r * posRadius pos Ys (fun i => (s i).1))) * (‖P d s‖₊ : ENNReal) =
        ENNReal.ofReal (Lib.Poly.nrm pos Ys r 0 (P d)) := fun d => by
    rw [tsum_fintype, Lib.Poly.nrm, ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.norm_eq_abs, ofReal_norm]
    simp only [Lib.Poly.rad, Nat.zero_max]
    rfl
  unfold polyLocNorm
  simp only [e]
  rw [tsum_eq_sum (s := range (D + 1)) fun d hd => by
    rw [hP d (by simp only [mem_range] at hd; omega)]
    simp [Lib.Poly.nrm]]
  rw [Lib.Poly.tot, ENNReal.ofReal_sum_of_nonneg fun _ _ => Lib.Poly.nrm_nonneg _ _ _]

end Gen

section Ops

variable {N : ℕ} {Fi Co R : Type} [Fintype Fi] [Fintype Co] [CommRing R] [CoordAbs R]
  {pos : Fi ⊕ Co → Pt R} {Ys : Finset (Pt R)}

end Ops

end YMFlow.M2.Proofs.PolyBridge
