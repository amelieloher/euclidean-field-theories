module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Potential

/-!
# GradResponseMean: the Hessian of the potential as jets
P2:L3171. A coordinate derivative of the pure fine one-jet of the remainder is its pure fine
two-jet, so the Hessian of the potential is that two-jet plus the compressed precision.
-/

public section

namespace SigmaModel.GradResponseMean

open Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.GradCoordinateMoments

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

/-- The pure fine one-jet of the remainder in the coordinate `c`. -/
@[expose] noncomputable def jetOne (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (c : EuclidCoord g.X d) (z : EuclidCoords g.X d) : ℝ :=
  conditionalJet (conditionalRemainder D V E) V z ![Sum.inl c.1]
    ![(EuclideanSpace.single c.2 1, 0)]

/-- The pure fine two-jet of the remainder, first in `e` and then in `c`. -/
@[expose] noncomputable def jetTwo (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (e c : EuclidCoord g.X d) (z : EuclidCoords g.X d) : ℝ :=
  conditionalJet (conditionalRemainder D V E) V z ![Sum.inl e.1, Sum.inl c.1]
    ![(EuclideanSpace.single e.2 1, 0), (EuclideanSpace.single c.2 1, 0)]

private theorem direction (c : EuclidCoord g.X d) :
    (fun a : EuclidCoord g.X d =>
      if a.1 = c.1 then (EuclideanSpace.single c.2 (1 : ℝ) : Amb d) a.2 else 0) =
      Pi.single c 1 := by
  funext a
  rcases a with ⟨y, j⟩
  rcases c with ⟨x, k⟩
  by_cases hy : y = x <;> by_cases hj : j = k <;> simp [hy, hj]

/-- A coordinate derivative of the one-jet is the two-jet. -/
theorem coordDeriv_jetOne (h : Field D V E) (z : EuclidCoords g.X d) (e c : EuclidCoord g.X d) :
    DifferentiableAt ℝ (jetOne D V E c) z ∧
      Bg.coordDeriv e (jetOne D V E c) z = jetTwo D V E e c z := by
  set f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
    normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1 with hf
  set p0 : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z) with hp0
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) f p0 := remainder_smoothAt h z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p0 :=
    (hs.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have hline : HasFDerivAt
      (fun z' : EuclidCoords g.X d => ((fun Y => (V Y : Amb (d+1))), z'))
      (ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)) z :=
    (hasFDerivAt_const _ z).prodMk (hasFDerivAt_id z)
  have hone : jetOne D V E c = fun z' =>
      fderiv ℝ f (fun Y => (V Y : Amb (d+1)), z') (0, Pi.single c 1) := by
    funext z'
    unfold jetOne conditionalJet
    rw [iteratedFDeriv_one_apply]
    exact congrArg _ (Prod.ext rfl (direction c))
  have hder := (ContinuousLinearMap.apply ℝ ℝ
    ((0 : g.Y → Amb (d+1)), (Pi.single c 1 : EuclidCoords g.X d))).hasFDerivAt.comp z
      (hd.hasFDerivAt.comp z hline)
  have hder' : HasFDerivAt (jetOne D V E c)
      ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : g.Y → Amb (d+1)), (Pi.single c 1 : EuclidCoords g.X d))).comp
          ((fderiv ℝ (fderiv ℝ f) p0).comp
            (ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)))) z := by
    rw [hone]
    exact hder
  refine ⟨hder'.differentiableAt, ?_⟩
  rw [Bg.coordDeriv, hder'.fderiv]
  unfold jetTwo conditionalJet
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) p0 (0, Pi.single e 1) (0, Pi.single c 1) =
    fderiv ℝ (fderiv ℝ f) p0 (0, _) (0, _)
  exact congrArg₂ (fun a b => fderiv ℝ (fderiv ℝ f) p0 a b)
    (Prod.ext rfl (direction e).symm) (Prod.ext rfl (direction c).symm)

/-- The Hessian of the potential is the two-jet of the remainder plus the compressed
precision. -/
theorem hess_W (h : Field D V E)
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (hW : Differentiable ℝ (D.W V E)) (z : EuclidCoords g.X d) (e c : EuclidCoord g.X d) :
    Bg.coordDeriv e (Bg.coordDeriv c (D.W V E)) z = jetTwo D V E e c z + compressed D E c e := by
  have h1 : Bg.coordDeriv c (D.W V E) =
      fun z => jetOne D V E c z + ∑ c', compressed D E c c' * z c' :=
    funext fun z => grad_W h hA hW z c
  obtain ⟨hd, he⟩ := coordDeriv_jetOne h z e c
  have h2 : HasFDerivAt (fun z : EuclidCoords g.X d => ∑ c', compressed D E c c' * z c')
      (∑ c', compressed D E c c' •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord g.X d => ℝ) c') z :=
    HasFDerivAt.fun_sum fun c' _ => (hasFDerivAt_apply c' z).const_mul _
  rw [← he, h1]
  unfold Bg.coordDeriv
  rw [fderiv_fun_add hd h2.differentiableAt, h2.fderiv]
  simp [Pi.single_apply]

end SigmaModel.GradResponseMean
