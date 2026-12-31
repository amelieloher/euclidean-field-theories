module

public import SigmaModel.Proofs.Loc.ActionDerivative.Flows
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-! Differentiation of the finite-volume observation integral in
`LocActionDerivative` (L2760). -/

public section

namespace SigmaModel.LocDerivative

open MeasureTheory Set Filter

theorem compact_integral {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : E × D → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {g : Ω → D} (hg : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ z, F (x, g z) ∂μ) ∧
    ∀ (j : ℕ) (x : E), iteratedFDeriv ℝ j (fun y => ∫ z, F (y, g z) ∂μ) x =
      ∫ z, iteratedFDeriv ℝ j (fun y => F (y, g z)) x ∂μ := by
  have localJet (r : ℕ) (x : E) :
      ContDiffAt ℝ r (fun y => ∫ z, F (y, g z) ∂μ) x ∧
      iteratedFDeriv ℝ r (fun y => ∫ z, F (y, g z) ∂μ) x =
        ∫ z, iteratedFDeriv ℝ r (fun y => F (y, g z)) x ∂μ := by
    let H (y : E) (z : Ω) := F (y, g z)
    have hc (j : ℕ) : Continuous fun p : E × Ω => iteratedFDeriv ℝ j (H · p.2) p.1 :=
      continuous_section_jet hF hg j
    have hcompact : IsCompact (Metric.closedBall x 1 ×ˢ (univ : Set Ω)) :=
      (isCompact_closedBall x 1).prod isCompact_univ
    choose C hC using fun j : ℕ => hcompact.exists_bound_of_continuousOn (hc j).continuousOn
    let B : ℝ := ∑ j ∈ Finset.range (r + 1), max (C j) 0
    have hb (y : E) (hy : y ∈ Metric.ball x 1) (z : Ω) (j : ℕ) (hj : j ≤ r) :
        ‖iteratedFDeriv ℝ j (H · z) y‖ ≤ B :=
      (hC j (y, z) ⟨Metric.ball_subset_closedBall hy, mem_univ z⟩).trans
        ((le_max_left _ _).trans (Finset.single_le_sum
          (fun i _ => le_max_right (C i) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    have hs (z : Ω) : ContDiffOn ℝ r (H · z) (Metric.ball x 1) :=
      ((hF.of_le (by simp : (r : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        (contDiff_id.prodMk contDiff_const)).contDiffOn
    have hm := Bg.IteratedFDerivMeasurable.proof μ r (Metric.ball x 1) H Metric.isOpen_ball
      (fun y _ => (hF.continuous.comp (continuous_const.prodMk hg)).aestronglyMeasurable)
      (Eventually.of_forall hs)
    have h := Bg.ParametricIntegralJet.proof μ r (Metric.ball x 1) H (fun _ => B)
      Metric.isOpen_ball (integrable_const B) hm
      (Eventually.of_forall fun z => ⟨hs z, fun y hy j hj => hb y hy z j hj⟩)
    exact ⟨h.1.contDiffAt (Metric.ball_mem_nhds x zero_lt_one),
      ((h.2 x (Metric.mem_ball_self zero_lt_one)).1 r le_rfl).2⟩
  exact ⟨contDiff_iff_forall_nat_le.mpr fun r _ =>
    contDiff_iff_contDiffAt.mpr fun x => (localJet r x).1, fun j x => (localJet j x).2⟩

end SigmaModel.LocDerivative
