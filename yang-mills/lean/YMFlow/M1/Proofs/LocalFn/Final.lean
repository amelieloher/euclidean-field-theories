module

public import YMFlow.M1.Proofs.LocalFn.Piece1
public import YMFlow.M1.Proofs.LocalFn.Piece2
public import YMFlow.M1.Proofs.LocalFn.Level
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Lib.Taylor.PJ1
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Proofs.LocalFn.PolyK
public import YMFlow.Lib.Taylor.PJ2
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Facts

/-!
# LocalFn, helper: the proof of Statement 8.8 from the statements it uses
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem cP_pos {d : ℕ} (P : Poly N d) : 0 < (1 + (P.wnorm 1).toReal)⁻¹ := by
  have : 0 ≤ (P.wnorm 1).toReal := ENNReal.toReal_nonneg
  positivity

theorem sc_wnorm_one {k : ℕ} {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hk4 : k ≤ 4)
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X) :
    (polySc (1 + ((polyK G X k hk4 hCk).wnorm 1).toReal)⁻¹ (polyK G X k hk4 hCk)).wnorm 1 ≤ 1 := by
  set P0 := polyK G X k hk4 hCk
  have hfin : P0.wnorm 1 ≠ ⊤ := polyK_wnorm_ne_top 1
  refine (sc_wnorm_le _ (cP_pos P0).le P0 1).trans ?_
  have h1 : ENNReal.ofReal (P0.wnorm 1).toReal = P0.wnorm 1 := ENNReal.ofReal_toReal hfin
  have hw : 0 ≤ (P0.wnorm 1).toReal := ENNReal.toReal_nonneg
  calc ENNReal.ofReal (1 + (P0.wnorm 1).toReal)⁻¹ * P0.wnorm 1
      = ENNReal.ofReal (1 + (P0.wnorm 1).toReal)⁻¹ * ENNReal.ofReal (P0.wnorm 1).toReal := by rw [h1]
    _ = ENNReal.ofReal ((1 + (P0.wnorm 1).toReal)⁻¹ * (P0.wnorm 1).toReal) :=
        (ENNReal.ofReal_mul (cP_pos P0).le).symm
    _ ≤ 1 := by
        refine ENNReal.ofReal_le_one.2 ?_
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith

end YMFlow.M1.LocalFn
