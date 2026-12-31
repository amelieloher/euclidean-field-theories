module

public import SigmaModel.Proofs.Stiff.Inverse.GaugeFieldJets
public import SigmaModel.Proofs.Stiff.Inverse.CoordinateJets

/-!
# ConditionalInverse: site coefficients of the gauge correction
P2:L2574–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

private theorem map_coordinate_sum (L : EuclidCoords g.X d →L[ℝ] ℝ)
    (z : EuclidCoords g.X d) :
    L z = ∑ c, z c * L (Pi.single c 1) := by
  have he : ∑ c : EuclidCoord g.X d, z c • Pi.single c (1 : ℝ) = z := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  conv_lhs => rw [← he, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The Hessian entries read the derivative of the Fréchet gradient. -/
theorem hess_apply_single {W : EuclidCoords g.X d → ℝ} {z : EuclidCoords g.X d}
    (hW : ContDiffAt ℝ 2 W z) (a c : EuclidCoord g.X d) :
    euclidHess W z a c = fderiv ℝ (fderiv ℝ W) z (Pi.single c 1) (Pi.single a 1) := by
  have h := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold euclidHess Bg.coordDeriv
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

private theorem gauge_single (A : g.X → Amb d →L[ℝ] Amb d) (x : g.X) (i : Fin d) :
    gaugeField A (Pi.single (x,i) 1) =
      fun c => if c.1 = x then A x (WithLp.toLp 2 (Pi.single i 1)) c.2 else 0 := by
  funext c
  rw [gaugeField_apply]
  by_cases hx : c.1 = x
  · rw [ite_eq_left hx]
    have he : euclidSite (Pi.single (x,i) 1 : EuclidCoords g.X d) x =
        WithLp.toLp 2 (Pi.single i 1) := by
      ext k
      change (Pi.single (x,i) 1 : EuclidCoords g.X d) (x,k) =
        (Pi.single i 1 : Fin d → ℝ) k
      by_cases hk : k = i
      · subst k
        simp
      · have hk' : (x,k) ≠ (x,i) := fun h => hk (congrArg Prod.snd h)
        rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hk]
    rw [hx, he]
  · rw [ite_eq_right hx]
    have he : euclidSite (Pi.single (x,i) 1 : EuclidCoords g.X d) c.1 = 0 := by
      ext k
      exact Pi.single_eq_of_ne (fun h => hx (congrArg Prod.fst h)) _
    rw [he, map_zero]
    rfl

/-- One response component from the skew term has a Hessian sum and a local force term. -/
theorem gauge_source_component {W : EuclidCoords g.X d → ℝ} (z : EuclidCoords g.X d)
    (A : g.X → Amb d →L[ℝ] Amb d) (x : g.X) (i : Fin d) (hW : ContDiffAt ℝ 2 W z) :
    euclidGrad (gaugeVariation W A) z (x,i) =
      (∑ y, ∑ j : Fin d, A y (euclidSite z y) j * euclidHess W z (y,j) (x,i)) +
        ∑ j : Fin d, A x (WithLp.toLp 2 (Pi.single i 1)) j * euclidGrad W z (x,j) := by
  unfold euclidGrad Bg.coordDeriv
  rw [gaugeVariation_fderiv W A z _ hW]
  conv_lhs =>
    congr
    · rw [map_coordinate_sum, Fintype.sum_prod_type]
    · rw [map_coordinate_sum, Fintype.sum_prod_type]
  congr 1
  · simp only [gaugeField_apply, ← hess_apply_single hW]
  · simp only [gauge_single, ite_mul, zero_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp

end

end SigmaModel.ConditionalInverse
