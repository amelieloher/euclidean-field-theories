module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.TwoSided.Law
import Phi44Eps.Proofs.Foundations.TwoSided.Markov

/-!
# Stationary solutions on the whole time axis

`TwoSidedStationary.Stmt` (background for paper `paper/phi44eps.tex`, line 8398). The probability space carries independent fields `ξ_i` with the laws `e^{-U_i}` and an independent Brownian motion on the whole time axis. The process
`k_i` is the limit of the solutions which start at the times `-n` from `ξ_i`: two solutions with the same noise approach each other at an exponential rate, by the bound `0 ≤ D G ≤ Pbar`. The fields `k_i(a)`, `a ≤ s`, are functions of
the `ξ_i` and the increments of the noise before `s`, so they are independent of the increments after `s`. For `t ≥ s` the field `k_i(t)` is the value of the flow at the time `t - s` with the initial value `k_i(s)` and the increments
after `s`; this gives the conditional mean, by `DiffusionSemigroupOfDynamics`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix Topology

namespace Phi44Eps.Proofs

open Reversible Reversible.Wiener TwoSided

/-- **Stationary solutions on the whole time axis, driven by one Brownian motion.** -/
public theorem twoSidedStationary : Phi44Eps.TwoSidedStationary.Stmt := by
  intro X ι _ _ _ B D Pbar G U hD hU
  have hE (i : ι) := (hU i).energy
  have hp (i : ι) : IsProbabilityMeasure (gibbsMeasure (U i)) := (hE i).isProbabilityMeasure
  choose S c hS using fun i => exists_stableFlow hD (hU i)
  -- the initial fields and the noise
  let ν : Measure (ι → X → ℝ) := Measure.pi fun i => gibbsMeasure (U i)
  let P : Measure ((ι → X → ℝ) × WienerPath (X ⊕ X)) := ν.prod (wienerMeasure (X ⊕ X))
  let k : ι → ℝ → (ι → X → ℝ) × WienerPath (X ⊕ X) → X → ℝ := fun i t ω => limit (S i) (ω.1 i) ω.2 t
  have hZ (i : ι) : MeasurePreserving (fun ω : (ι → X → ℝ) × WienerPath (X ⊕ X) => (ω.1 i, ω.2)) P ((gibbsMeasure (U i)).prod (wienerMeasure (X ⊕ X))) :=
    (measurePreserving_eval (fun i => gibbsMeasure (U i)) i).prod (MeasurePreserving.id _)
  have hfacts (i : ι) := limit_facts (Z₁ := fun ω : (ι → X → ℝ) × WienerPath (X ⊕ X) => ω.1 i) (Z₂ := Prod.snd) (hS i) (hE i) (hZ i)
  have hk (i : ι) (t : ℝ) : Measurable (k i t) := (hfacts i).1 t
  have hgood (i : ι) := (hfacts i).2.1
  have hlaw (i : ι) (t : ℝ) : HasLaw (k i t) (gibbsMeasure (U i)) P := (hfacts i).2.2 t
  have hW (s : ℝ) : IsSiteNoise (fun (x : X) (t : ℝ≥0) (ω : (ι → X → ℝ) × WienerPath (X ⊕ X)) => bm ω.2 (s + t) x - bm ω.2 s x) P :=
    isSiteNoise_comp measurePreserving_snd (isSiteNoise_after s) fun x t => (measurable_bm _ _).sub (measurable_bm _ _)
  have hind (s : ℝ) : IndepFun (fun ω (p : ι × Iic s) => k p.1 p.2 ω) (fun ω => after s ω.2) P := indepFun_past hS ν s
  refine ⟨_, inferInstance, P, fun x t ω => bm ω.2 t x, k, inferInstance, hW, hk, fun i => ?_, hlaw, fun s => ?_, fun i s t hst f hf => ?_⟩
  · filter_upwards [hgood i] with ω hω
    exact ⟨continuous_limit (hS i) (hE i).contDiff hω, fun s t hst x => limit_solution (hS i) (hE i).contDiff hω hst x⟩
  · have hT : Measurable fun (γ : WienerPath X) (p : X × ℝ≥0) => γ p.2 p.1 := measurable_pi_iff.2 fun p : X × ℝ≥0 => measurable_eval_coord p.2 p.1
    have e : (fun (ω : (ι → X → ℝ) × WienerPath (X ⊕ X)) (p : X × ℝ≥0) => bm ω.2 (s + p.2) p.1 - bm ω.2 s p.1) = (fun (γ : WienerPath X) (p : X × ℝ≥0) => γ p.2 p.1) ∘ fun ω => after s ω.2 := by
      funext ω p
      exact (after_apply s ω.2 p.2 p.1).symm
    have h := (hind s).comp measurable_id hT
    rw [← e] at h
    exact h
  · have hB : IsUnit B.det := by
      have h1 := (hU i).posDef.det_pos.ne'
      rw [← hD, Matrix.det_mul] at h1
      exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h1)
    have hr : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
    have hc : Measurable[pastSigma k s] fun ω (p : ι × Iic s) => k p.1 p.2 ω := comap_measurable _
    have he : Measurable fun g : ι × Iic s → X → ℝ => g (i, ⟨s, le_rfl⟩) := measurable_pi_apply _
    have hY : Measurable[pastSigma k s] (k i s) := he.comp hc
    have hA : Measurable fun ω : (ι → X → ℝ) × WienerPath (X ⊕ X) => after s ω.2 := (measurable_after s).comp measurable_snd
    have hN : IsSiteNoise (fun (x : X) (t : ℝ≥0) (ω : (ι → X → ℝ) × WienerPath (X ⊕ X)) => after s ω.2 t x) P := by
      simp only [after_apply]
      exact hW s
    have h := condExp_flow hB (hE i) (hS i) (measurable_pi_iff.2 fun p : ι × Iic s => hk p.1 p.2).comap_le hA hN
      ((IndepFun_iff_Indep _ _ _).1 (hind s)) hY (hlaw i s) (hlaw i t) (r := (t - s).toNNReal) (by
        filter_upwards [hgood i] with ω h2
        have h4 := limit_add (hS i) (hE i).contDiff h2 s (t - s).toNNReal
        rwa [hr, add_sub_cancel] at h4) hf
    rwa [hr] at h

end Phi44Eps.Proofs
