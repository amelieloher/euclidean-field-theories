module

public import SigmaModel.Proofs.Stiff.Inverse.CouplingFinish
public import SigmaModel.Proofs.Stiff.Inverse.Range

/-!
# ConditionalInverse: use the conditional range in the Euclidean coupling
P2:L2566–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff
open scoped NNReal

noncomputable section

/-- The lattice sum controlling Green-kernel convolution against the field envelope. -/
@[expose] def fieldKernelMass (L : ℕ) (c B r : ℝ) : ℝ :=
  let q := euclidRate c c B
  (2/(c/(L : ℝ)^2)) * Real.exp (8*q) *
    (((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (q-r))

/-- The conditional range and legal grid supply all four row bounds in the coupling. -/
theorem coupling_from_range {g : Grid} {d m L : ℕ}
    {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    {c B γ s r : ℝ} {C : MomentConstants} (F : RegularWallFreeEnergy.Families D V E m γ)
    (hd : C.d = d) (hg : g.Legal) (hL : g.L = L) (hc : 0 < c) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrs : r < s/2) (hrq : r < euclidRate c c B)
    (h₀ : C.S₀ = (2/(c/(L : ℝ)^2)) * DriftHighPrediction.latticeExpSum (euclidRate c c B/L))
    (hS : C.S = ((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (s/2))
    (hT : C.T = ((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (s/2-r))
    (h₁ : 0 ≤ fieldKernelMass L c B r)
    (h : FieldTables D V E m C s) (hE : Stiff.IsFrame (D.pred V) E) (hb : 0 < D.b)
    (hW : EuclidPotential (D.W V E) (c/(L : ℝ)^2))
    (hM : EuclidPotential (D.WM V E m) (c/(L : ℝ)^2))
    (hRW : ConditionalRange c B (D.W V E)) (hRM : ConditionalRange c B (D.WM V E m))
    (hvariation : ∀ v : Variation g d, v.Valid D V E C.CE r →
      ∃ A : g.X → Amb d →L[ℝ] Amb d, (∀ x, ‖A x‖ ≤ C.CE * D.H r v.w x) ∧
      ∀ n z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
        gaugeVariation (framePotential D n E V) A z)
    (K G : ℝ≥0)
    (hread : ∀ v : Variation g d, v.Valid D V E C.CE r → ∀ x,
      ∃ R : VelocityChart (Amb d) (Amb (d+1)) K (G * (D.H r v.w x).toNNReal),
        ∀ u z, D.velocity V E v u z x =
          R.direct (euclidSite z x) - R.diff (euclidSite z x)
            (euclidSite (fun a => u z (fun _ => a)) x)) :
    ConditionalCoupling D V E m r C.CE
      (C.couplingPrefactor (fieldKernelMass L c B r) K G)
      (fun p => min (C.decay p) (C.decay (2*p))) := by
  let _ := CompactMinimumTools.siteMetric g.fine
  have hLg : 0 < g.L := (by decide : 0 < 2).trans_le hg.2.1
  obtain ⟨H, hH⟩ := range_graph hc hLg hB hRW
  obtain ⟨J, hJ⟩ := range_graph hc hLg hB hRM
  have hW' : EuclidPotential (D.W V E) (c/(g.L : ℝ)^2) := by simpa only [hL] using hW
  have hM' : EuclidPotential (D.WM V E m) (c/(g.L : ℝ)^2) := by simpa only [hL] using hM
  refine coupling_from_tables F hd hr hrs.le h hE hb hW' hM' hH hJ ?_ h₁ ?_ ?_ ?_
    hvariation K G hread
  · intro x
    simpa only [h₀, hL] using kernel_exp_sum hg hc hc hB x
  · intro w x
    simpa only [fieldKernelMass, hL] using kernel_field_sum D hg hc hr hrq w x
  · intro Y
    simpa only [hS, hL] using block_exp_sum hg (s/2) (hr.trans_lt hrs) Y
  · intro w x
    have hh := convolve_field_weight D hr (sub_pos.mpr hrs) hg w x
    rw [show r+(s/2-r) = s/2 by ring] at hh
    simpa only [hT, hL] using hh

end

end SigmaModel.ConditionalInverse
