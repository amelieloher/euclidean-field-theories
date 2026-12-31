module

public import SigmaModel.Proofs.Stiff.Inverse.TransportDerivative
public import SigmaModel.Proofs.Stiff.Convexity.RegularJets

/-!
# ConditionalInverse: derivatives of the skew term in the response source
P2:L2577–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff

noncomputable section

/-- The gauge term differentiates the potential in a linear field on the fine coordinates. -/
@[expose] def gaugeVariation {g : Grid} {d : ℕ}
    (W : EuclidCoords g.X d → ℝ) (A : g.X → Amb d →L[ℝ] Amb d)
    (z : EuclidCoords g.X d) : ℝ :=
  fderiv ℝ W z (gaugeField A z)

/-- The product rule has one Hessian term and one gradient term. -/
theorem gaugeVariation_fderiv {g : Grid} {d : ℕ} (W : EuclidCoords g.X d → ℝ)
    (A : g.X → Amb d →L[ℝ] Amb d) (z u : EuclidCoords g.X d) (hW : ContDiffAt ℝ 2 W z) :
    fderiv ℝ (gaugeVariation W A) z u =
      fderiv ℝ (fderiv ℝ W) z u (gaugeField A z) + fderiv ℝ W z (gaugeField A u) := by
  have h := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold gaugeVariation
  rw [fderiv_clm_apply h (gaugeField A).differentiableAt]
  simp [add_comm]

/-- The gauge correction and its coordinate derivatives have polynomial jets. -/
theorem gaugeVariation_jets {g : Grid} {d : ℕ} {W : EuclidCoords g.X d → ℝ}
    (hW : Bg.HasPolynomialJets W) (A : g.X → Amb d →L[ℝ] Amb d) :
    Bg.HasPolynomialJets (gaugeVariation W A) := by
  have he : gaugeVariation W A = ∑ c : EuclidCoord g.X d,
      (fun z => Bg.coordDeriv c W z * gaugeField A z c) := by
    funext z
    have hd : ∑ c : EuclidCoord g.X d, (gaugeField A z c) • Pi.single c (1 : ℝ) =
        gaugeField A z := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    unfold gaugeVariation
    rw [← hd, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [he]
  refine Bg.Homotopy.jets_sum _ fun c _ => Bg.Homotopy.jets_mul
    (Bg.Homotopy.jets_coordDeriv hW c) ?_
  let L : EuclidCoords g.X d →L[ℝ] ℝ := (ContinuousLinearMap.proj c).comp (gaugeField A)
  exact ConditionalConvexity.polynomialJets_of_temperate L.hasTemperateGrowth

end

end SigmaModel.ConditionalInverse
