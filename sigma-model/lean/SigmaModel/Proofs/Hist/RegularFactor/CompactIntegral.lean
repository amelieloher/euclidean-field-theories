module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# Smooth integrals on an open parameter domain

Differentiation over a compact fibre for the regular integral in P2:L1878.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace SigmaModel.HistoryRegularIntegral

variable {E D Ω F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative is the joint derivative precomposed with the inclusion. -/
theorem section_jet_eq {K : E × D → F} {p : E × D} {j : ℕ}
    (hK : ContDiffAt ℝ j K p) :
    iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1 =
      (iteratedFDeriv ℝ j K p).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E D) := by
  let L := ContinuousLinearMap.inl ℝ E D
  let shift : E × D → E × D := fun a => a + (0, p.2)
  have hshift : ContDiff ℝ j shift := contDiff_id.add contDiff_const
  have he : shift (L p.1) = p := by simp [shift, L]
  have hk' : ContDiffAt ℝ j K (shift (L p.1)) := he.symm ▸ hK
  have ht := hk'.comp (L p.1) hshift.contDiffAt
  obtain ⟨N, hN, hKN⟩ := ht.contDiffOn (le_refl (j : WithTop ℕ∞)) (by simp)
  obtain ⟨W, hWN, hW, hp⟩ := mem_nhds_iff.mp hN
  have hKW := hKN.mono hWN
  have hLW := hW.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hKW hW.uniqueDiffOn
    hLW.uniqueDiffOn hp (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hW hp,
    iteratedFDerivWithin_of_isOpen j hLW hp] at h
  simpa only [shift, L, ContinuousLinearMap.inl_apply, Function.comp_def, Prod.mk_add_mk,
    add_zero, zero_add, iteratedFDeriv_comp_add_right', Prod.mk.eta] using h


/-- Partial spin jets vary continuously on the open domain of a smooth kernel. -/
theorem continuousOn_section_jet {K : E × D → F} {W : Set (E × D)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ (⊤ : ℕ∞) K W) (j : ℕ) :
    ContinuousOn (fun p : E × D => iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1) W := by
  have hc := hK.continuousOn_iteratedFDerivWithin (by simp : (j : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
    hW.uniqueDiffOn
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin j => ContinuousLinearMap.inl ℝ E D)
  apply (L.continuous.comp_continuousOn hc).congr
  intro p hp
  change iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1 = L (iteratedFDerivWithin ℝ j K W p)
  rw [iteratedFDerivWithin_of_isOpen j hW hp]
  exact section_jet_eq ((hK.contDiffAt (hW.mem_nhds hp)).of_le (by simp))


/-- Differentiation under a finite compact fibre integral on open ambient domains. -/
theorem compact_integral_on [FiniteDimensional ℝ E] [CompleteSpace F]
    [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {U : Set E} {V : Set D} {K : E × D → F}
    (hU : IsOpen U) (hV : IsOpen V) (hK : ContDiffOn ℝ (⊤ : ℕ∞) K (U ×ˢ V))
    {g : Ω → D} (hg : Continuous g) (hgV : ∀ z, g z ∈ V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ z, K (x, g z) ∂μ) U ∧
    ∀ (j : ℕ) (x : E), x ∈ U →
      iteratedFDeriv ℝ j (fun y => ∫ z, K (y, g z) ∂μ) x =
        ∫ z, iteratedFDeriv ℝ j (fun y => K (y, g z)) x ∂μ := by
  have localJet (r : ℕ) (x : E) (hx : x ∈ U) :
      ContDiffAt ℝ r (fun y => ∫ z, K (y, g z) ∂μ) x ∧
      iteratedFDeriv ℝ r (fun y => ∫ z, K (y, g z) ∂μ) x =
        ∫ z, iteratedFDeriv ℝ r (fun y => K (y, g z)) x ∂μ := by
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let ε := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hεU : Metric.closedBall x ε ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδU
    let H (y : E) (z : Ω) := K (y, g z)
    have hc (j : ℕ) : ContinuousOn
        (fun p : E × Ω => iteratedFDeriv ℝ j (H · p.2) p.1) (U ×ˢ univ) :=
      (continuousOn_section_jet (hU.prod hV) hK j).comp
        (continuous_fst.prodMk (hg.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, hgV p.2⟩)
    have hcompact : IsCompact (Metric.closedBall x ε ×ˢ (univ : Set Ω)) :=
      (isCompact_closedBall x ε).prod isCompact_univ
    choose C hC using fun j : ℕ => hcompact.exists_bound_of_continuousOn
      ((hc j).mono (Set.prod_mono hεU Subset.rfl))
    let B : ℝ := ∑ j ∈ Finset.range (r + 1), max (C j) 0
    have hb (y : E) (hy : y ∈ Metric.ball x ε) (z : Ω) (j : ℕ) (hj : j ≤ r) :
        ‖iteratedFDeriv ℝ j (H · z) y‖ ≤ B :=
      (hC j (y, z) ⟨Metric.ball_subset_closedBall hy, mem_univ z⟩).trans
        ((le_max_left _ _).trans (Finset.single_le_sum
          (fun i _ => le_max_right (C i) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    have hs (z : Ω) : ContDiffOn ℝ r (H · z) (Metric.ball x ε) :=
      (hK.of_le (by simp : (r : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun y hy => ⟨hεU (Metric.ball_subset_closedBall hy), hgV z⟩)
    have hm (y : E) (hy : y ∈ Metric.ball x ε) (j : ℕ) :
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (H · z) y) μ :=
      (continuousOn_univ.mp ((hc j).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ => ⟨hεU (Metric.ball_subset_closedBall hy), mem_univ z⟩))).aestronglyMeasurable
    have hi := Bg.ParametricIntegralJet.proof μ r (Metric.ball x ε) H (fun _ => B)
      Metric.isOpen_ball (integrable_const B) (fun y hy j _ => hm y hy j)
      (ae_of_all _ fun z => ⟨hs z, fun y hy j hj => hb y hy z j hj⟩)
    exact ⟨hi.1.contDiffAt (Metric.ball_mem_nhds x hε),
      ((hi.2 x (Metric.mem_ball_self hε)).1 r le_rfl).2⟩
  refine ⟨fun x hx => ?_, fun j x hx => (localJet j x hx).2⟩
  exact contDiffWithinAt_iff_forall_nat_le.mpr fun r _ =>
    (localJet r x hx).1.contDiffWithinAt

end SigmaModel.HistoryRegularIntegral
