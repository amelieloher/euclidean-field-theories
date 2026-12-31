module

public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.OneForm.Assembly
import Phi44.Proofs.S12.OneForm.Pair
import Phi44.Proofs.S12.OneForm.Quartic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Bochner identity for one-forms of the spins, (e.oneform), paper lines 4151–4155. -/

public section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs

open OneForm

private theorem hessian_partial {L : ℕ} [NeZero L] {H : TorusField L → ℝ}
    (hH : ContDiff ℝ ∞ H) (z : TorusField L) (i j : TorusSite L) :
    hessian H z i j = sitePartial j (sitePartial i H) z := by
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdf := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change _ = fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1)) z (Pi.single j 1)
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

theorem oneFormIdentity_of (h : FlowDomain.Stmt) : OneFormIdentity.Stmt := by
  classical
  intro L hL mass g hg μ H S v U hv hU
  have hd : HasGibbsDensity H := by
    have transfer (N : ℕ) [NeZero N] (hN : N = L)
        (hGibbs : HasGibbsDensity (gibbsEnergy N mass g)) : HasGibbsDensity H := by
      subst N
      exact hGibbs
    exact transfer _ (by simp [levelSide]) (h 1 L 0 mass g hg).1
  have hH : ContDiff ℝ ∞ H := smoothGibbsEnergy mass g
  have hμ : μ = gibbsLaw H := rfl
  simp only [hμ] at hU ⊢
  obtain ⟨C, hC, hCbound⟩ := quarticSecondPartials (L := L) mass g (1 / 4) hg (by norm_num)
  let q := fun z => ∑ j, (sitePartial j H z)^2
  let P := fun z (i j : TorusSite L) => sitePartial j (sitePartial i H) z
  have hP₀ (z : TorusField L) : (∑ i, ∑ j, |P z i j|) ≤ C + (1 / 4) * q z := hCbound z
  have hsub (z : TorusField L) (i j : TorusSite L) : |P z i j| ≤ ∑ u, |P z i u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg (P z i u)) (Finset.mem_univ j)
  have hTrace (z : TorusField L) : (∑ i, P z i i) ≤ C + (1 / 4) * q z :=
    (Finset.sum_le_sum (fun i _ => (le_abs_self _).trans (hsub z i i))).trans (hP₀ z)
  have hP (i j : TorusSite L) (z : TorusField L) : |P z i j| ≤ (C + 1) * driftWeight H z ^ 2 := by
    have h₁ := (hsub z i j).trans ((Finset.single_le_sum
      (fun u _ => Finset.sum_nonneg fun w _ => abs_nonneg (P z u w))
      (Finset.mem_univ i)).trans (hP₀ z))
    have hq : 0 ≤ q z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [driftWeightSq]
    change _ ≤ (C + 1) * (1 + q z)
    nlinarith only [h₁, hq, mul_nonneg hC hq]
  have hw (i : TorusSite L) :
      MemLp (fun z => driftWeight H z • v z i) 2 (gibbsLaw H) :=
    (weakWeightEstimate hH hd hTrace (hU i)).1
  have hDrift (i : TorusSite L) :
      MemLp (fun z => sitePartial i H z • v z i) 2 (gibbsLaw H) :=
    driftMemLp hH (hU i).1 (hw i) i
  have hCurvature (i j : TorusSite L) :
      Integrable (fun z => conj (v z i) * (P z i j : ℂ) * v z j) (gibbsLaw H) := by
    simpa only [P, curvatureProduct] using integrableInner (hw i)
      (curvatureMemLp hH (hU j).1 (hw j) i j (hP i j))
  simp_rw [hessian_partial hH]
  refine ⟨fun i => by simpa only [Complex.real_smul] using hDrift i,
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCurvature i j, ?_⟩
  let D := fun z (i : TorusSite L) => -U z i i + sitePartial i H z • v z i
  have hD (i : TorusSite L) : MemLp (fun z => D z i) 2 (gibbsLaw H) :=
    ((hU i).2.1 i).neg.add (hDrift i)
  have hp (i j : TorusSite L) := weakAdjointPair hH hd (hU i) (hU j) (hw i) (hw j) i j (hP i j)
  simpa only [D, P, sqNorm, Complex.real_smul] using
    assemble S v D U P hv hD (fun i j => (hU i).2.1 j) hCurvature hp

end Phi44.Proofs
