module

public import SigmaModel.Proofs.Prob.MixedJets.Exp
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic mixed jets

ProbMixedLog, P2:L2293–2296. Apply the exponential formula to the logarithm
and invert the partition polynomial using the Paper 1 cumulant identity.
-/

public section

open Finset Filter
open scoped Topology

namespace SigmaModel

private theorem mixedLog_formula {J : Type*} [Fintype J] [LinearOrder J]
    (s : Finset J) (f : (J → ℝ) → ℝ) (x : J → ℝ)
    (hs : s.Nonempty) (hf : ContDiffAt ℝ s.card f x) (hp : 0 < f x) :
    probMixedJet s (Real.log ∘ f) x =
      probLogJet s (fun b => probMixedJet b f x / f x) := by
  let g := Real.log ∘ f
  let M := fun b : Finset J => probMixedJet b f x / f x
  let K := fun b : Finset J => probMixedJet b g x
  have hg : ContDiffAt ℝ s.card g x :=
    (Real.contDiffAt_log.mpr hp.ne').comp x hf
  have hpos : ∀ᶠ y in 𝓝 x, 0 < f y :=
    hf.continuousAt.tendsto.eventually (Ioi_mem_nhds hp)
  have he : (Real.exp ∘ g) =ᶠ[𝓝 x] f := by
    filter_upwards [hpos] with y hy
    exact Real.exp_log hy
  have hM : M ∅ = 1 := by simp [M, ProbMixedJets.mixedJet_empty, hp.ne']
  have hK : ∀ b ⊆ s, (∑ P : Finpartition b, ∏ c ∈ P.parts, K c) = M b := by
    intro b hb
    have h := ProbMixedExp.proof J b g x (hg.of_le (by exact_mod_cast card_le_card hb))
    have hj : probMixedJet b (Real.exp ∘ g) x = probMixedJet b f x := by
      unfold probMixedJet
      rw [(he.iteratedFDeriv ℝ b.card).eq_of_nhds]
    rw [hj, show Real.exp (g x) = f x from Real.exp_log hp] at h
    apply (eq_div_iff hp.ne').mpr
    rw [h]
    exact mul_comm _ _
  exact (Bg.Cumulants.subsetCumulant_unique M K s hs hM hK).symm

theorem ProbMixedLog.proof : ProbMixedLog.Stmt := by
  intro J _ _ s f x hs hf hp
  exact mixedLog_formula s f x hs hf hp

end SigmaModel

