module

public import SigmaModel.Statements.JoinCont.Isolation
public import SigmaModel.Statements.JoinCont.PathAssembly
public import SigmaModel.Proofs.Geom.Energy.Round
public import SigmaModel.Proofs.JoinCont.DeleteOne.EnergyIsometry

/-! JoinContDeleteOne: C4, P2:L4152–4154 and L4509. One round disk is replaced by the
north pole. The field is unchanged near the boundary of that disk, and the energy drops by the
energy of the round profile, which is at least 4π by InsertionRoundEnergy. -/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContDeleteOne

private theorem profile_isometry (ψ : ℝ → ℝ) (R t : ℝ) (O : E2 ≃ₗᵢ[ℝ] E2) :
    insertionProfile ψ R t O.toContinuousLinearEquiv =
      fun y => insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) (O y) := by
  funext y
  simp [insertionProfile, O.norm_map]

private theorem profile_north {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {R t : ℝ} (hR : 0 < R)
    (A : E2 ≃L[ℝ] E2) {x : E2} (hx : 2 * R ≤ ‖x‖) :
    insertionProfile ψ R t A x = joinNorth := by
  have hc : ψ (‖x‖ / R) = 0 := hψ.2.2.2 _ ((le_div_iff₀ hR).mpr hx)
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx)
  have hA : ‖A x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr ((map_ne_zero_iff A A.injective).mpr hx0))
  ext i
  fin_cases i <;> simp [insertionProfile, joinNorth, hc, hA]

/-- A round cutoff profile, at any centre and in any orthogonal source frame, carries at
least 4π of energy in the disk of three times its cutoff radius. -/
private theorem four_pi_le_disk {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D t : ℝ} (hD : 1 ≤ D)
    (ht : 0 < t) (O : E2 ≃ₗᵢ[ℝ] E2) (z : E2) :
    4 * Real.pi ≤ ∫ x in Metric.ball z (3 * (D * t)), insertionEnergyDensity
      (fun y => insertionProfile ψ (D * t) t O.toContinuousLinearEquiv (y - z)) x := by
  have hρ : 0 < D * t := mul_pos (zero_lt_one.trans_le hD) ht
  let q := insertionProfile ψ (D * t) t O.toContinuousLinearEquiv
  let q₁ := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
  have hfar (y : E2) (hy : 2 * (D * t) < ‖y‖) : insertionEnergyDensity q y = 0 := by
    refine insertionEnergyDensity_eq_zero_of_eventuallyEq_const (c := joinNorth) ?_
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with x hx
    exact profile_north hψ hρ _ hx.le
  have hq (y : E2) : insertionEnergyDensity q y = insertionEnergyDensity q₁ (O y) := by
    dsimp only [q, q₁]
    rw [profile_isometry]
    exact insertionEnergyDensity_comp_isometry _ O y
  have hI : (∫ x in Metric.ball z (3 * (D * t)),
      insertionEnergyDensity (fun y => q (y - z)) x) = insertionEnergy q₁ := by
    simp_rw [insertionEnergyDensity_comp_sub]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_sub_right_eq_self (insertionEnergyDensity q) z]
    · simp_rw [hq]
      exact O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
        (insertionEnergyDensity q₁)
    · intro x hx
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
      exact hfar _ (by linarith)
  obtain ⟨_, _, h⟩ := InsertionRoundEnergy.proof ψ hψ
  exact (h D t hD ht).2.1.trans_eq hI.symm

end JoinContDeleteOne

open JoinContDeleteOne in
theorem JoinContDeleteOne.proof : JoinContDeleteOne.Stmt := by
  classical
  intro ψ hψ R r Dmin _ hR _ m z t D O v hv hf
  obtain ⟨ht, hD1, hDmin, hsub⟩ := hf.1 0
  have hρ : 0 < D 0 * t 0 := mul_pos (zero_lt_one.trans_le hD1) ht
  have h3 : 3 * D 0 * t 0 = 3 * (D 0 * t 0) := mul_assoc _ _ _
  let B := Metric.closedBall (z 0) (3 * D 0 * t 0)
  let S := Metric.ball (z 0) (3 * (D 0 * t 0))
  have hSB : S ⊆ B := by
    dsimp only [S, B]
    rw [h3]
    exact Metric.ball_subset_closedBall
  let w : JoinContField := fun x => if x ∈ B then joinNorth else v x
  have hin (x : E2) (hx : x ∈ B) : w x = joinNorth := ite_eq_left hx
  have hout (x : E2) (hx : x ∉ B) : w x = v x := ite_eq_right hx
  have hfar (x : E2) (hx : 2 * (D 0 * t 0) ≤ dist x (z 0)) : w x = v x := by
    by_cases h : x ∈ B
    · rw [hin x h, hf.2.2.1 0 x h, profile_north hψ hρ _ (by rwa [← dist_eq_norm])]
    · exact hout x h
  have hw : JoinContRegular R w := by
    let U := joinContRegion R ∩ S
    let V := joinContRegion R \ Metric.closedBall (z 0) (2 * (D 0 * t 0))
    have hU : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hV : IsOpen V := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hUV : joinContRegion R = U ∪ V := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset inter_subset_left sdiff_subset)
      by_cases h : x ∈ Metric.closedBall (z 0) (2 * (D 0 * t 0))
      · exact Or.inl ⟨hx, Metric.closedBall_subset_ball (by linarith) h⟩
      · exact Or.inr ⟨hx, h⟩
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hUV]
      refine ContDiffOn.union_of_isOpen ?_ ?_ hU hV
      · exact contDiffOn_const.congr fun x hx => hin x (hSB hx.2)
      · exact (hv.1.mono sdiff_subset).congr fun x hx => hfar x (not_le.mp hx.2).le
    · by_cases h : x ∈ B
      · rw [hin x h]
        simp [joinNorth]
      · rw [hout x h]
        exact hv.2 x hx
  have hwv : EqOn w v Sᶜ := fun x hx => by
    rw [mem_compl_iff, Metric.mem_ball, not_lt] at hx
    exact hfar x (by linarith)
  have hgain (T : Set E2) (hT : MeasurableSet T) (hST : S ⊆ T)
      (hTR : T ⊆ joinContDisk (R + 1)) :
      joinContEnergy w T + 4 * Real.pi ≤ joinContEnergy v T := by
    have hfr : volume (frontier S) = 0 :=
      measure_mono_null Metric.frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)
    have h := joinCont_energy_split hv hw measurableSet_ball hfr hwv hT hTR
    rw [inter_eq_right.mpr hST] at h
    have hw0 : joinContEnergy w S = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      refine insertionEnergyDensity_eq_zero_of_eventuallyEq_const (c := joinNorth) ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hin y (hSB hy)
    have hvS : 4 * Real.pi ≤ joinContEnergy v S := by
      refine (four_pi_le_disk hψ hD1 ht (O 0) (z 0)).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      exact joinCont_density_congr Metric.isOpen_ball
        (fun y hy => (hf.2.2.1 0 y (hSB hy)).symm) hx
    linarith
  have hSr : S ⊆ joinContDisk r := hSB.trans (hsub.trans Metric.ball_subset_closedBall)
  have hrR : joinContDisk r ⊆ joinContDisk R := Metric.closedBall_subset_closedBall hR.le
  have hR1 : joinContDisk R ⊆ joinContDisk (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith)
  refine ⟨w, hw, ?_, ?_, ?_, ?_⟩
  · refine ⟨z 0, t 0, D 0, O 0, LinearIsometryEquiv.refl ℝ (Amb 3), ht, hDmin, hD1, hsub,
      Metric.ball_subset_ball hR.le, fun x hx => ⟨hin x hx, hf.2.2.1 0 x hx⟩,
      fun x hx => hout x hx, ?_⟩
    exact hgain _ Metric.isClosed_closedBall.measurableSet (hSr.trans hrR) hR1
  · have hdis (i : Fin m) (x : E2)
        (hx : x ∈ Metric.closedBall (z i.succ) (3 * D i.succ * t i.succ)) : x ∉ B :=
      Set.disjoint_left.mp (hf.2.1 i.succ 0 (Fin.succ_ne_zero i)) hx
    refine ⟨fun i => hf.1 i.succ,
      fun i j hij => hf.2.1 _ _ ((Fin.succ_injective m).ne hij),
      fun i x hx => (hout x (hdis i x hx)).trans (hf.2.2.1 i.succ x hx),
      fun x hx hrest => ?_⟩
    by_cases h : x ∈ B
    · exact hin x h
    · exact (hout x h).trans (hf.2.2.2 x hx (Fin.cases h hrest))
  · exact hgain _ Metric.isClosed_closedBall.measurableSet hSr (hrR.trans hR1)
  · funext x
    unfold joinFlattenInterior
    split_ifs with h
    · rfl
    · refine hout x fun hx => h ?_
      simpa only [Metric.mem_ball, dist_zero_right] using hsub hx

end SigmaModel
