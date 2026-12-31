module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep10
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor32
public import YMFlow.Lib.Torus.Torus08

/-!
# YMFlow.Lib.Taylor.Taylor36

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.Hess`
- `YMFlow.M1.Proofs.PerRule.Exch`
- `YMFlow.M1.Proofs.Symbols.GreenShift`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hessian_normalize (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) :
    (YMFlow.Lib.OneStep.normLT W).hessian e e' X' Y' = (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym,
      (YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) * YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e')) *
        W.hessian (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') X' Y' := by
  rw [hessian_eq_coverForm, YMFlow.Lib.OneStep.normLT_a, YMFlow.Lib.OneStep.coverForm_normalize]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_two, hessian_eq_coverForm]
  have : (fun i => YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) ((![e, e'] : Fin 2 → Link ℤ) i)) =
      ![YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e, YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e'] := by
    funext i; fin_cases i <;> rfl
  rw [this]
  rfl

theorem kernel_normalize (W : LocalTerms N c Cj) : (YMFlow.Lib.OneStep.normLT W).kernel = Kern.pointAvg W.kernel := by
  funext e e'
  have h1 : ∀ σ : PointSym, Kern.pull (inversePointSym σ) W.kernel e e' =
      YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) * YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') *
        W.kernel (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') := fun σ => by
    simp only [Kern.pull, YMFlow.Lib.LatticeSym.sg_lk_inv]
    rfl
  have h2 : (YMFlow.Lib.OneStep.normLT W).kernel e e' = (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym,
      YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) * YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') *
        W.kernel (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') := by
    unfold LocalTerms.kernel scalarPart
    simp only [hessian_normalize, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  show _ = (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, Kern.pull σ W.kernel e e'
  rw [h2]
  congr 1
  calc _ = ∑ σ : PointSym, Kern.pull (inversePointSym σ) W.kernel e e' :=
        Finset.sum_congr rfl fun σ _ => (h1 σ).symm
    _ = _ := Fintype.sum_equiv YMFlow.Lib.OneStep.invEquiv _ _ (fun σ => rfl)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem hasSum_mixedDeriv_tTerm (W : LocalTerms N c Cj) (x : Pt (Torus L)) (U : Field (Torus L) (SU N))
    {l : ℕ} (As : Fin l → Field (Torus L) (Lie N)) :
    HasSum (fun X => mixedDeriv (YMFlow.Lib.Torus.tTerm W.a L x X) As U)
      (iteratedFDeriv ℝ l ((fun b => ∑' X, chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U b) ∘ betaS (YMFlow.Lib.Torus.UL L) As) 0
        (fun i => Pi.single i 1)) := by
  have hβ : ContDiffAt ℝ l (betaS (YMFlow.Lib.Torus.UL L) As) 0 :=
    (contDiffAt_betaS (YMFlow.Lib.Torus.UL L) As).of_le (by exact_mod_cast le_top)
  obtain ⟨h1, h2, h3⟩ := YMFlow.Lib.Torus.torus_series W x U
  have hFi : ∀ X, ContDiffAt ℝ l (chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U) 0 := fun X =>
    (YMFlow.Lib.Torus.isCk_tTerm W x X U).of_le (by exact_mod_cast le_top)
  have := (hasSum_iteratedFDeriv_comp (Fi := fun X => chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U)
    (Ff := fun b => ∑' X, chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U b) (β := betaS (YMFlow.Lib.Torus.UL L) As) (l := l)
    hFi (h1 l) hβ (betaS_zero _ _) (fun k _ => h2 k) (fun k _ => h3 k)).1
  have h4 := ContinuousMultilinearMap.hasSum_eval this (fun i => Pi.single i 1)
  have e : (fun X => mixedDeriv (YMFlow.Lib.Torus.tTerm W.a L x X) As U) = fun X =>
      iteratedFDeriv ℝ l (chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U ∘ betaS (YMFlow.Lib.Torus.UL L) As) 0
        (fun i => Pi.single i 1) := funext fun X => mixedDeriv_eq_comp (YMFlow.Lib.Torus.dependsOn_univ _) As U
  rw [e]
  exact h4

theorem mixedDeriv_torusSum (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N))
    {l : ℕ} (As : Fin l → Field (Torus L) (Lie N)) :
    mixedDeriv (torusSum (L := L) W.a) As U =
      ∑ x : Pt (Torus L), ∑' X, mixedDeriv (YMFlow.Lib.Torus.tTerm W.a L x X) As U := by
  have hβ : ContDiffAt ℝ l (betaS (YMFlow.Lib.Torus.UL L) As) 0 :=
    (contDiffAt_betaS (YMFlow.Lib.Torus.UL L) As).of_le (by exact_mod_cast le_top)
  have hcd : ∀ x : Pt (Torus L), ContDiffAt ℝ l
      ((fun b => ∑' X, chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U b) ∘ betaS (YMFlow.Lib.Torus.UL L) As) 0 := fun x => by
    have := (YMFlow.Lib.Torus.torus_series W x U).1 l
    exact (by rw [betaS_zero]; exact this : ContDiffAt ℝ l _ (betaS (YMFlow.Lib.Torus.UL L) As 0)).comp 0 hβ
  rw [mixedDeriv_eq_comp (YMFlow.Lib.Torus.dependsOn_univ _) As U, YMFlow.Lib.Torus.chart_torusSum]
  have e : (fun b : YMFlow.Lib.Torus.UL L → Lie N => ∑ x : Pt (Torus L), ∑' X, chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U b) ∘
      betaS (YMFlow.Lib.Torus.UL L) As = fun s => ∑ x : Pt (Torus L),
        ((fun b => ∑' X, chart (YMFlow.Lib.Torus.tTerm W.a L x X) (YMFlow.Lib.Torus.UL L) U b) ∘ betaS (YMFlow.Lib.Torus.UL L) As) s := rfl
  rw [e, iteratedFDeriv_fun_sum_apply fun x _ => hcd x, sum_apply]
  exact Finset.sum_congr rfl fun x _ => (hasSum_mixedDeriv_tTerm W x U As).tsum_eq.symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Matrix

theorem hsq_add_int (κ : Dir → ℝ) (n : Pt ℤ) :
    hsq (κ + fun α => 2 * Real.pi * (n α : ℝ)) = hsq κ := by
  unfold hsq hvec
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Complex.exp (Complex.I * (((κ + fun α => 2 * Real.pi * (n α : ℝ)) i : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (κ i : ℂ)) := by
    have := YMFlow.Lib.Torus.exp_int_period_Symbols 1 (κ i : ℂ) (n i)
    simpa using this
  rw [this]

end YMFlow.Lib.Taylor
