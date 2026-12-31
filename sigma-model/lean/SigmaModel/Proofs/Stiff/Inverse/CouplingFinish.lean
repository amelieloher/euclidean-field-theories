module

public import SigmaModel.Proofs.Stiff.Inverse.FieldTables

/-!
# ConditionalInverse: fixed-field coupling with uniform constants
P2:L2510–2515 and P2:L2570–2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff
open scoped NNReal

noncomputable section

namespace MomentConstants

/-- The prefactor after applying the Green kernel and the spin readout. -/
@[expose] def couplingPrefactor (C : MomentConstants) (S₁ : ℝ) (L G : ℝ≥0) (p : ℝ≥0) : ℝ :=
  1 + C.difference 0 p + G + L*C.regularSource p*S₁ + G*C.difference 0 p +
    L*(S₁+C.regularSource (2*p)*S₁^2*C.T)*(C.difference 0 p+C.difference 0 (2*p)) +
    L*C.difference 0 (2*p)*C.regularSource (2*p)*S₁

theorem couplingPrefactor_pos (C : MomentConstants) {S₁ : ℝ} (hS₁ : 0 ≤ S₁)
    (L G : ℝ≥0) (p : ℝ≥0) : 0 < C.couplingPrefactor S₁ L G p := by
  have := C.difference_nonneg 0 p
  have := C.difference_nonneg 0 (2*p)
  have := C.regularSource_nonneg p
  have := C.regularSource_nonneg (2*p)
  have := C.hT
  unfold couplingPrefactor
  positivity

end MomentConstants

/-- The local tables, row sums and chart readout imply the coupling with one joint law. -/
theorem coupling_from_tables {g : Grid} {d : ℕ} [PseudoMetricSpace g.X]
    {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ}
    {γ a₀ B₀ γ' : ℝ} {H J : g.X → g.X → ℝ}
    (F : RegularWallFreeEnergy.Families D V E m γ') {C : MomentConstants} (hd : C.d = d)
    {s r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s/2) (h : FieldTables D V E m C s)
    (hE : Stiff.IsFrame (D.pred V) E) (hb : 0 < D.b)
    (hW : EuclidPotential (D.W V E) γ) (hM : EuclidPotential (D.WM V E m) γ)
    (hH : EuclidRange (D.W V E) H a₀ B₀) (hJ : EuclidRange (D.WM V E m) J a₀ B₀)
    (hK₀ : ∀ x : g.X, ∑ y, euclidKernel γ a₀ B₀ x y ≤ C.S₀)
    {S₁ : ℝ} (hS₁ : 0 ≤ S₁)
    (hK : ∀ w x, ∑ y, euclidKernel γ a₀ B₀ x y * D.H r w y ≤ S₁ * D.H r w x)
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-(s/2)*siteDist Y (g.index x)) ≤ C.S)
    (hrow : ∀ w x, ∑ y, Real.exp (-(s/2)*siteDist (g.index x) (g.index y)) * D.H r w y ≤
      C.T * D.H r w x)
    (hvariation : ∀ v : Variation g d, v.Valid D V E C.CE r →
      ∃ A : g.X → Amb d →L[ℝ] Amb d, (∀ x, ‖A x‖ ≤ C.CE * D.H r v.w x) ∧
      ∀ n z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
        gaugeVariation (framePotential D n E V) A z)
    (L G : ℝ≥0)
    (hread : ∀ v : Variation g d, v.Valid D V E C.CE r → ∀ x,
      ∃ R : VelocityChart (Amb d) (Amb (d+1)) L (G * (D.H r v.w x).toNNReal),
        ∀ u z, D.velocity V E v u z x =
          R.direct (euclidSite z x) - R.diff (euclidSite z x)
            (euclidSite (fun c => u z (fun _ => c)) x)) :
    ConditionalCoupling D V E m r C.CE
      (C.couplingPrefactor S₁ L G) (fun p => min (C.decay p) (C.decay (2*p))) := by
  have hest := field_coupling_estimates F hd hr hrs h hE hW.2.1 hM.2.1 hmass hrow hvariation
  exact coupling_of_estimates hest hb hW hM hH hJ C.hS₀ hK₀ C.regularSource_nonneg
    (C.coordinate_nonneg D.b) (C.coordinate_le_difference D.b) hS₁ C.hT
    (fun _ _ => Real.exp_nonneg _) hK hrow L G hread (C.difference 0) C.decay
    (C.difference_nonneg 0) (fun p _ => C.difference_decay hb.le p)

end

end SigmaModel.ConditionalInverse
