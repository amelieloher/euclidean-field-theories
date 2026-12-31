module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Drift.Finite.PartitionJets
import all SigmaModel.Proofs.Drift.Finite.PartitionJets
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # Graph area phase for DriftFiniteJointLaplace, L2296 and L2217 -/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftFinite
open Filter
open scoped Topology

noncomputable section

@[expose] def scaledArea {X : Type} [Fintype X] {d : ℕ} (u : X → Amb d) (w : ℝ) : ℝ :=
  -(∑ x, areaLog (w * ‖u x‖ ^ 2)) / 2

theorem scaledArea_smooth {X : Type} [Fintype X] {d : ℕ} {k : ℕ∞} :
    ContDiff ℝ k (fun z : (X → Amb d) × ℝ => scaledArea z.1 z.2) := by
  unfold scaledArea
  apply ContDiff.div_const
  apply ContDiff.neg
  apply ContDiff.sum
  intro x _
  exact areaLog_smooth.comp (contDiff_snd.mul
    ((contDiff_norm_sq ℝ).comp (show ContDiff ℝ k
      (fun z : (X → Amb d) × ℝ => z.1 x) by fun_prop)))


private theorem areaLog_path_jets (a : ℝ) :
    areaLog (0 * a) = 0 ∧
      deriv (fun t => areaLog (t * a)) 0 = -a ∧
      iteratedDeriv 2 (fun t => areaLog (t * a)) 0 = -a ^ 2 := by
  let f (t : ℝ) := 1 - t * a
  have hf : ContDiffAt ℝ 2 f 0 := by unfold f; fun_prop
  have h₀ : f 0 = 1 := by simp [f]
  have hd : HasDerivAt f (-a) 0 := by
    simpa [f] using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub 1
  have he : (fun t : ℝ => areaLog (t * a)) =ᶠ[𝓝 0] Real.log ∘ f := by
    have hc : Continuous (fun t : ℝ => t * a) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (by norm_num : (0 : ℝ) * a < 1 / 4)] with t ht
    unfold areaLog clipped f
    simp only [Function.comp_apply]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hg : ContDiffAt ℝ 2 Real.log (f 0) := Real.contDiffAt_log.mpr (by rw [h₀]; norm_num)
  have hdd : iteratedDeriv 2 f 0 = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hder : deriv f = fun _ => -a := by
      funext t
      simp [f]
    simp [hder]
  have hlog : iteratedDeriv 2 Real.log 1 = -1 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_log']
    simp
  refine ⟨by simp [areaLog, clipped], ?_, ?_⟩
  · rw [← iteratedDeriv_one, he.iteratedDeriv_eq 1, iteratedDeriv_one]
    have h := (Real.hasDerivAt_log (x := f 0) (by rw [h₀]; norm_num)).comp 0 hd
    simpa [h₀] using h.deriv
  · rw [he.iteratedDeriv_eq 2, iteratedDeriv_comp_two hg hf, h₀, hlog, hd.deriv, hdd]
    ring

theorem scaledArea_coeff {X : Type} [Fintype X] {d : ℕ} (u : X → Amb d) :
    scaledArea u 0 = 0 ∧
      driftFiniteCoeff 1 (scaledArea u) = (∑ x, ‖u x‖ ^ 2) / 2 ∧
      driftFiniteCoeff 2 (scaledArea u) = (∑ x, ‖u x‖ ^ 4) / 4 := by
  have hs (x : X) (j : ℕ) : ContDiffAt ℝ j (fun t => areaLog (t * ‖u x‖ ^ 2)) 0 :=
    (areaLog_smooth.comp (contDiff_id.mul contDiff_const)).contDiffAt
  have h (j : ℕ) : iteratedDeriv j (scaledArea u) 0 =
      -(∑ x, iteratedDeriv j (fun t => areaLog (t * ‖u x‖ ^ 2)) 0) / 2 := by
    unfold scaledArea
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_neg, iteratedDeriv_fun_sum]
    exact fun x _ => hs x j
  refine ⟨by simp [scaledArea, areaLog, clipped], ?_, ?_⟩
  · unfold driftFiniteCoeff
    rw [h 1]
    simp only [iteratedDeriv_one, (areaLog_path_jets _).2.1,
      Finset.sum_neg_distrib, neg_neg, Nat.factorial_one, Nat.cast_one, div_one]
  · unfold driftFiniteCoeff
    rw [h 2]
    simp only [(areaLog_path_jets _).2.2, Finset.sum_neg_distrib, neg_neg, ← pow_mul]
    norm_num
    ring

end

end SigmaModel.DriftFiniteJoint
