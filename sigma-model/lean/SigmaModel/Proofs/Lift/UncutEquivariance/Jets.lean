module

public import SigmaModel.Proofs.Lift.UncutEquivariance.Score
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets

/-! Polynomial jets of the clipped fields in the scalar inverse (L3906–L3913, L4014). -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftUncut

open Bg LiftFlatScore

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

theorem score_jets (hg : 0 ≤ spinNoise D.strength)
    (hs : 1 ≤ Real.log D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (f : (X → Amb n) × (Y → Amb n) → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.action q + D.cost q V)
    (P : X → Y → ℝ) (B : LiftLabel Y n → ℝ) :
    HasPolynomialJets (fun z => liftJointDiv (fun q V => D.action q + D.cost q V)
      (fun _ _ => liftPlaneKernel P) B (D.read V z) V) := by
  let F (u : X → Amb n) :=
    fderiv ℝ f (u, ambientConfig V)
      (fun x => liftGenerator (liftPlaneKernel P *ᵥ B) x (u x),
       fun y => liftGenerator B y (V y))
  have hF : ContDiff ℝ (⊤ : ENat) F := by
    have hd : ContDiff ℝ (⊤ : ENat) (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h1 : ContDiff ℝ (⊤ : ENat) (fun u : X → Amb n => (u, ambientConfig V)) :=
      contDiff_id.prodMk contDiff_const
    exact (hd.comp h1).clm_apply ((contDiff_pi.mpr fun _ => by fun_prop).prodMk contDiff_const)
  have he : (fun z => liftJointDiv (fun q V => D.action q + D.cost q V)
      (fun _ _ => liftPlaneKernel P) B (D.read V z) V) =
      fun z => F (ambientConfig (D.read V z)) := by
    funext z
    exact jointDiv_derivative _ f P B _ V hf htrace
  rw [he]
  exact read_comp_jets D V hg hs hsmall F hF

end SigmaModel.LiftUncut

