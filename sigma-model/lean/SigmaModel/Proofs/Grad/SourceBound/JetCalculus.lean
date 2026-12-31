module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Stiff.Interpolation.Chart
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# GradSourceBound, differentiating the two first variations
P2:L3148–3156. The product rule for a derivative applied to a linear vector
field gives the Hessian term and the transpose of the generator applied to
the gradient. Site insertions express the two terms as conditional jets.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff ConditionalInterpolation

noncomputable section

section Product

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mixed_deriv_linear_slice {f : F × G → ℝ} {a : F} {z : G}
    (hf : ContDiffAt ℝ 2 f (a,z)) (v : F) (A : G →L[ℝ] G) (t : G) :
    fderiv ℝ (fun w => fderiv ℝ f (a,w) (v,A w)) z t =
      fderiv ℝ (fderiv ℝ f) (a,z) (0,t) (v,A z) + fderiv ℝ f (a,z) (0,A t) := by
  let J := ContinuousLinearMap.inr ℝ F G
  let inj (w : G) := (a,w)
  have hJ : HasFDerivAt inj J z := by
    simpa only [inj, J, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      J.hasFDerivAt.const_add (a, (0 : G))
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 := hD.hasFDerivAt.comp z hJ
  have h2 : HasFDerivAt (fun w => (v,A w)) (J.comp A) z := by
    simpa only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add] using (J.comp A).hasFDerivAt.const_add (v, (0 : G))
  have h3 := h1.clm_apply h2
  have hh : fderiv ℝ (fun w => fderiv ℝ f (a,w) (v,A w)) z = _ := h3.fderiv
  rw [hh]
  simp only [J, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply]
  exact add_comm _ _

theorem deriv_slice {f : F × G → ℝ} {a : F} {z : G} (hf : DifferentiableAt ℝ f (a,z)) (t : G) :
    fderiv ℝ (fun w => f (a,w)) z t = fderiv ℝ f (a,z) (0,t) := by
  let J := ContinuousLinearMap.inr ℝ F G
  have hJ : HasFDerivAt (fun w => (a,w)) J z := by
    simpa only [J, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      J.hasFDerivAt.const_add (a, (0 : G))
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp z hJ).fderiv t

end Product

variable {g : Grid} {d : ℕ}
variable (R : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
variable (V : Config g.Y (d+1)) (z : EuclidCoords g.X d)

@[expose] def jetAmbient
    (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) : ℝ :=
  normalizedExtension (fun V' => R V' p.2) p.1

private theorem ins_eq (x : g.X) (u : Amb d) :
    (ins x u : EuclidCoords g.X d) = fun c => if c.1 = x then u c.2 else 0 :=
  funext (ins_apply x u)

theorem jet_z (x : g.X) (u : Amb d) :
    fderiv ℝ (jetAmbient R) (fun Y => (V Y : Amb (d+1)),z) (0,ins x u) =
      conditionalJet R V z ![Sum.inl x] ![(u,0)] := by
  rw [conditionalJet, iteratedFDeriv_one_apply, ins_eq]
  rfl

theorem jet_zz (x y : g.X) (u v : Amb d) :
    fderiv ℝ (fderiv ℝ (jetAmbient R)) (fun Y => (V Y : Amb (d+1)),z)
      (0,ins x u) (0,ins y v) =
      conditionalJet R V z ![Sum.inl x,Sum.inl y] ![(u,0),(v,0)] := by
  rw [conditionalJet, iteratedFDeriv_two_apply, ins_eq, ins_eq]
  rfl

theorem jet_zV (x : g.X) (Y : g.Y) (u : Amb d) (v : Amb (d+1)) :
    fderiv ℝ (fderiv ℝ (jetAmbient R)) (fun Y => (V Y : Amb (d+1)),z)
      (0,ins x u) (Pi.single Y v,0) =
      conditionalJet R V z ![Sum.inl x,Sum.inr Y] ![(u,0),(0,v)] := by
  rw [conditionalJet, iteratedFDeriv_two_apply, ins_eq]
  rfl

omit R V z in
theorem coarse_sum (v : g.Y → Amb (d+1)) : ∑ Y, Pi.single Y (v Y) = v := by
  funext Y
  simp [Finset.sum_apply]

end

end SigmaModel.GradSourceBound

