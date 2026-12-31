module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets
public import SigmaModel.Proofs.Spin.Output.Readout
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-! A smooth scalar that depends on the clipped chart readout has bounded jets
at every order. Used for the common inverse at L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Bg Filter Finset Classical
open scoped Topology RealInnerProductSpace

noncomputable section

variable {X Y : Type} [Fintype X] {n : ℕ} (C : LiftChart X Y n)
variable (V : Config Y n)

private def tangentMap (x : X) : (X × Fin n → ℝ) →L[ℝ] SpinTangent (V (C.parent x)) :=
  (SpinOutput.project (V (C.parent x))).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (x,j)))

private def maskMap (S : Finset X) : (X × Fin n → ℝ) →L[ℝ] (X × Fin n → ℝ) :=
  open Classical in
  ContinuousLinearMap.pi fun a => if a.1 ∈ S then
    ((EuclideanSpace.proj a.2).comp (SpinTangent (V (C.parent a.1))).subtypeL).comp
      (tangentMap C V a.1)
    else 0

omit [Fintype X] in
private theorem maskMap_apply (S : Finset X) (z : X × Fin n → ℝ) (a : X × Fin n) :
    maskMap C V S z a = if a.1 ∈ S then
      (spinChartProject (V (C.parent a.1)) z a.1 : Amb n) a.2 else 0 := by
  classical
  simp only [maskMap, ContinuousLinearMap.pi_apply]
  split <;> rfl

omit [Fintype X] in
private theorem mask_project (S : Finset X) (z : X × Fin n → ℝ) (x : X) :
    spinChartProject (V (C.parent x)) (maskMap C V S z) x =
      if x ∈ S then spinChartProject (V (C.parent x)) z x else 0 := by
  classical
  let e := V (C.parent x)
  let w := spinChartProject e z x
  have h (u : SpinTangent e) : SpinOutput.project e (u : Amb n) = u := by
    apply Subtype.ext
    change Bg.spinProj (e : Amb n) (u : Amb n) = _
    have he := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
    simp [Bg.spinProj, he]
  change SpinOutput.project e (WithLp.toLp 2 fun j => maskMap C V S z (x,j)) = _
  simp only [maskMap_apply]
  by_cases hx : x ∈ S
  · simp only [hx, ite_true]
    exact h w
  · simp only [hx, ite_false]
    rw [show (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 by rfl, map_zero]

private theorem clip_zero (e : Sph n) {σ : ℝ} (hσ : 0 < σ) (z : SpinTangent e)
    (hz : 2 * σ ^ 20 < ‖z‖) : spinChartClip σ z = 0 := by
  obtain ⟨_, _, hc⟩ := RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hc 1 2 (by norm_num)
  have h : 2 ≤ ‖z‖ / σ ^ 20 := (le_div_iff₀ (pow_pos hσ _)).2 hz.le
  rw [spinChartClip, hzero _ h, zero_smul]

omit [Fintype X] in
private theorem mask_read (hs : 0 < Real.log C.strength) (S : Finset X)
    (z : X × Fin n → ℝ)
    (h : ∀ x ∉ S, 2 * (Real.log C.strength ^ 3) ^ 20 <
      ‖spinChartProject (V (C.parent x)) z x‖) :
    C.read V (maskMap C V S z) = C.read V z := by
  classical
  funext x
  unfold LiftChart.read
  rw [mask_project]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    unfold spinChartPoint
    rw [clip_zero _ (pow_pos hs 3) _ (h x hx)]
    simp [spinChartClip]

/-- A globally smooth test of the clipped readout has polynomial jets of every order.
Only its smoothness and its dependence on the readout are required. -/
theorem clipped_test_jets (hs : 0 < Real.log C.strength)
    (f : (X × Fin n → ℝ) → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f)
    (h : ∀ u v, C.read V u = C.read V v → f u = f v) : HasPolynomialJets f := by
  classical
  let R := 2 * (Real.log C.strength ^ 3) ^ 20
  have hR : 0 ≤ R := by positivity
  refine ⟨hf, fun r => ?_⟩
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : X × Fin n → ℝ) R).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := r) (by simp)).continuousOn
  let B := ∑ S : Finset X, ‖maskMap C V S‖ ^ r
  refine ⟨max 0 A * B, 0, by dsimp [B]; positivity, fun z => ?_⟩
  let S := univ.filter fun x => ‖spinChartProject (V (C.parent x)) z x‖ ≤ R
  let L := maskMap C V S
  have hLz : L z ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro a
    rw [maskMap_apply]
    split_ifs with ha
    · exact (PiLp.norm_apply_le _ a.2).trans (mem_filter.mp ha).2
    · simpa using hR
  have he (x : X) (hx : x ∉ S) : ∀ᶠ u in 𝓝 z,
      R < ‖spinChartProject (V (C.parent x)) u x‖ := by
    have hx' : R < ‖spinChartProject (V (C.parent x)) z x‖ := by
      simpa only [S, mem_filter, mem_univ, true_and, not_le] using hx
    have hc := (SpinOutput.chart_project_smooth (V (C.parent x)) x).continuous.norm
    exact hc.continuousAt.eventually (lt_mem_nhds hx')
  have heq : f =ᶠ[𝓝 z] f ∘ L := by
    have hh : ∀ᶠ u in 𝓝 z, ∀ x ∉ S, R < ‖spinChartProject (V (C.parent x)) u x‖ := by
      apply Filter.eventually_all.mpr
      intro x
      by_cases hx : x ∈ S
      · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hx)
      · exact (he x hx).mono fun _ hu _ => hu
    filter_upwards [hh] with u hu
    exact h _ _ (mask_read C V hs S u hu).symm
  rw [show iteratedFDeriv ℝ r f z = iteratedFDeriv ℝ r (f ∘ L) z from
    (heq.iteratedFDeriv ℝ r).eq_of_nhds, L.iteratedFDeriv_comp_right hf _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_zero, mul_one]
  have hB : ‖L‖ ^ r ≤ B := by
    exact single_le_sum (f := fun S => ‖maskMap C V S‖ ^ r)
      (fun _ _ => by positivity) (mem_univ S)
  exact mul_le_mul ((hA _ hLz).trans (le_max_right _ _)) hB (by positivity) (by positivity)

end

end SigmaModel.PinZeroSums

