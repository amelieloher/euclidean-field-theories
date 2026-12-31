module

public import SigmaModel.Proofs.Stiff.Inverse.TransportDerivative
public import SigmaModel.Proofs.Stiff.Inverse.MixedDerivative
public import SigmaModel.Proofs.Stiff.Inverse.Readout

/-!
# ConditionalInverse: the source in an arbitrary moving frame
P2:L2472–2480 and P2:L2577–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff Filter ContinuousLinearMap
open scoped Topology RealInnerProductSpace

noncomputable section

variable {g : Grid} {d : ℕ}

abbrev LinearFrame (g : Grid) (d : ℕ) := g.X → Amb d →L[ℝ] Amb (d+1)

abbrev FieldAndFrame (g : Grid) (d : ℕ) := (g.Y → Amb (d+1)) × LinearFrame g d

/-- Both potentials admit the same affine frame coordinates. -/
@[expose] def framePotential (D : ConditionalData g d) (N : Option ℕ)
    (E : Frame d g.X) (V : Config g.Y (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  match N with
  | none => D.W V E z
  | some m => D.WM V E m z

/-- Free the frame coordinates in the ambient extension. -/
@[expose] def ambientFramePotential (D : ConditionalData g d) (N : Option ℕ)
    (z : EuclidCoords g.X d) (p : FieldAndFrame g d) : ℝ :=
  normalizedExtension (fun V' => framePotential D N (fun x => p.2 x) V' z) p.1

private theorem field_derivative (V : Config g.Y (d+1)) (v : Variation g d) :
    HasDerivAt (v.field V) v.w 0 := by
  apply hasDerivAt_pi.mpr
  intro Y
  simpa only [Variation.field, id_eq, one_smul] using
    (((hasDerivAt_id (0 : ℝ)).smul_const (v.w Y)).const_add (V Y : Amb (d+1)))

private theorem field_zero (V : Config g.Y (d+1)) (v : Variation g d) :
    v.field V 0 = fun Y => (V Y : Amb (d+1)) := by
  ext Y
  simp [Variation.field]

private theorem moving_frame_derivative (v : Variation g d) (e : LinearFrame g d) :
    HasDerivAt (fun t : ℝ => e + t • v.frameDot) v.frameDot 0 := by
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const v.frameDot).const_add e

private theorem spinPred_zero (D : ConditionalData g d) (V : Config g.Y (d+1))
    (v : Variation g d) (x : g.X) :
    normalizedExtension (fun Q => D.pred Q x) (v.field V 0) = D.pred V x := by
  rw [field_zero]
  exact CompactMinimumTools.normalizedExtension_coe _ V

private theorem gauge_frame_deriv (e : LinearFrame g d) (A : g.X → Amb d →L[ℝ] Amb d) :
    HasDerivAt (fun t : ℝ => fun x => (e x).comp (NormedSpace.exp (t • A x)))
      (fun x => (e x).comp (A x)) 0 := by
  apply hasDerivAt_pi.mpr
  intro x
  have hh := hasDerivAt_exp_smul_const' (A x) (0 : ℝ)
  rw [Bg.rotationExp_zero, mul_one] at hh
  exact (ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb (d+1)) (e x)).hasFDerivAt
    |>.comp_hasDerivAt 0 hh

private theorem time_path_identity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (e : LinearFrame g d) (he : ∀ x, E x = e x)
    (v : Variation g d) (N : Option ℕ) (z : EuclidCoords g.X d) (t : ℝ) :
    ambientFramePotential D N z
      (v.field V t, fun x => transportFrame (D.pred V x)
        (normalizedExtension (fun Q => D.pred Q x) (v.field V t)) (e x)) =
      normalizedExtension (fun V' => D.family V E N V' z) (v.field V t) := by
  unfold ambientFramePotential normalizedExtension
  split_ifs with h
  · set V' : Config g.Y (d+1) := fun Y => unitSpin (v.field V t Y) (h Y)
    have hE : (fun x u => transportFrame (D.pred V x) (D.pred V' x) (e x) u) =
        D.localFrame V E V' := by
      funext x u
      rw [transportFrame_apply, ← he]
      rfl
    change framePotential D N _ V' z = _
    rw [hE]
    cases N <;> rfl
  · rfl

private theorem fixed_rotation_identity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : LinearFrame g d) (A : g.X → Amb d →L[ℝ] Amb d) (hA : ∀ x, Bg.SpinSkew (A x))
    (N : Option ℕ) (z : EuclidCoords g.X d) (t : ℝ) :
    ambientFramePotential D N z
      ((fun Y => (V Y : Amb (d+1))), fun x => (e x).comp (NormedSpace.exp (t • A x))) =
      framePotential D N (fun x => e x) V
        (frameCoords (fun x => Bg.rotationExpIso (A x) (hA x) t) z) := by
  unfold ambientFramePotential
  rw [CompactMinimumTools.normalizedExtension_coe]
  let R := fun x => Bg.rotationExpIso (A x) (hA x) t
  change framePotential D N (fun x a => e x (R x a)) V z =
    framePotential D N (fun x => e x) V (frameCoords R z)
  cases N with
  | none => exact (potentials_frameCoords D V e R z 0).1
  | some m =>
    exact congrArg₂ (· + ·) (potentials_frameCoords D V e R z m).1
      (potentials_frameCoords D V e R z m).2

/-- The affine frame derivative is the canonical coarse variation plus the skew site field
applied to the potential. The same generators work for both potentials and all wall indices. -/
theorem moving_gauge_variation (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (v : Variation g d) {CE r a B : ℝ} (hv : v.Valid D V E CE r)
    (hE : Stiff.IsFrame (D.pred V) E)
    (hra : r ≤ a) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hpred : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖)
    (e : LinearFrame g d) (he : ∀ x, E x = e x) :
    ∃ A : g.X → Amb d →L[ℝ] Amb d, (∀ x, Bg.SpinSkew (A x)) ∧
      (∀ x, ‖A x‖ ≤ ‖v.frameDot x‖) ∧
      ∀ (N : Option ℕ) (z : EuclidCoords g.X d),
      DifferentiableAt ℝ (ambientFramePotential D N z)
        ((fun Y => (V Y : Amb (d+1))), e) →
      DifferentiableAt ℝ (framePotential D N E V) z →
      D.variationW V E N v z = coarseVariation (D.family V E N) V v.w z +
        fderiv ℝ (framePotential D N E V) z (gaugeField A z) := by
  choose A hA hAn hsplit using fun x => moving_frame_split D V E v hE hv x
  choose T' _ hT' using fun x => derivative_pred D V v x hra hP (hpred x) hv.1
  let Td : LinearFrame g d := fun x => -(((innerSL ℝ (T' x)).comp (e x)).smulRight (D.pred V x))
  let C : ℝ → LinearFrame g d := fun t x => transportFrame (D.pred V x)
    (normalizedExtension (fun Q => D.pred Q x) (v.field V t)) (e x)
  let F : LinearFrame g d := fun x => (e x).comp (A x)
  have hC₀ : C 0 = e := by
    funext x
    ext u
    dsimp only [C]
    rw [spinPred_zero, transportFrame_apply, ← he]
    simp [transport, (hE x).2.2 u]
  have hCd : HasDerivAt C Td 0 := hasDerivAt_pi.mpr fun x =>
    transportFrame_derivative (hT' x) (spinPred_zero D V v x) (hE x).1
      (e x) fun u => he x ▸ (hE x).2.2 u
  have hsplit' : v.frameDot = Td+F := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    have h := hsplit x u
    rw [(hT' x).deriv, he x] at h
    simpa only [Pi.add_apply, Td, F, add_apply, neg_apply, comp_apply, smulRight_apply,
      innerSL_apply_apply, neg_smul] using h
  have hcoarse := field_derivative V v
  refine ⟨A, hA, hAn, fun N z hp hz => ?_⟩
  let G := ambientFramePotential D N z
  let p : FieldAndFrame g d := ((fun Y => (V Y : Amb (d+1))), e)
  have had := hcoarse.prodMk (moving_frame_derivative v e)
  have ha₀ : (v.field V 0, e + (0 : ℝ) • v.frameDot) = p := by
    apply Prod.ext
    · exact field_zero V v
    · change e + (0 : ℝ) • v.frameDot = e
      exact (congrArg (fun F => e + F) (zero_smul ℝ v.frameDot)).trans (add_zero e)
  have hp' : HasFDerivAt G (fderiv ℝ G p) p := hp.hasFDerivAt
  have hactual := (ha₀.symm ▸ hp').comp_hasDerivAt 0 had
  have hL : G ∘ (fun t : ℝ => (v.field V t, e + t • v.frameDot)) =
      (fun t : ℝ => normalizedExtension (fun V' => framePotential D N (v.frames E t) V' z)
        (v.field V t)) := by
    funext t
    have hF : (fun x u => (e + t • v.frameDot) x u) = v.frames E t := by
      funext x u
      rw [Variation.frames, he x]
      rfl
    change normalizedExtension (fun V' => framePotential D N _ V' z) _ = _
    rw [hF]
  have hactual' : D.variationW V E N v z = fderiv ℝ G p (v.w, v.frameDot) := by
    rw [hL] at hactual
    have ha := hactual.deriv
    rw [ha₀] at ha
    cases N <;> exact ha
  have hc₀ : (v.field V 0, C 0) = p := by rw [field_zero, hC₀]
  have hcanonical := (hc₀.symm ▸ hp').comp_hasDerivAt 0 (hcoarse.prodMk hCd)
  have hGC : (G ∘ (fun t => (v.field V t, C t))) =
      fun t => normalizedExtension (fun V' => D.family V E N V' z) (v.field V t) :=
    funext (time_path_identity D V E e he v N z)
  rw [hGC] at hcanonical
  have hc : coarseVariation (D.family V E N) V v.w z = fderiv ℝ G p (v.w,Td) := by
    have hc := hcanonical.deriv
    rw [hc₀] at hc
    exact hc
  let eR : ℝ → LinearFrame g d := fun t x => (e x).comp (NormedSpace.exp (t • A x))
  have heR : eR 0 = e := by
    funext x
    dsimp only [eR]
    rw [Bg.rotationExp_zero]
    rfl
  have heR₀ : ((fun Y => (V Y : Amb (d+1))), eR 0) = p := by rw [heR]
  have hrotpath := (hasDerivAt_const (0 : ℝ) (fun Y => (V Y : Amb (d+1)))).prodMk
    (gauge_frame_deriv e A)
  have hrot := (heR₀.symm ▸ hp').comp_hasDerivAt 0 hrotpath
  let R := fun t : ℝ => frameCoords (fun x => Bg.rotationExpIso (A x) (hA x) t) z
  have hR₀ : R 0 = z := by
    funext c
    simp [R, frameCoords, Bg.rotationExpIso_apply, Bg.rotationExp_zero, euclidSite]
  have hhel : (fun x u => e x u) = E := funext fun x => (he x).symm
  have hGR : (G ∘ (fun t => ((fun Y => (V Y : Amb (d+1))), eR t))) =
      framePotential D N E V ∘ R := by
    funext t
    exact (fixed_rotation_identity D V e A hA N z t).trans (by rw [hhel]; rfl)
  rw [hGR] at hrot
  have hrot' := (hR₀.symm ▸ hz.hasFDerivAt).comp_hasDerivAt 0
    (orthogonal_coordinate_derivative A hA z)
  have heq := hrot.deriv.symm.trans hrot'.deriv
  rw [heR₀, hR₀] at heq
  rw [hactual', hc, ← heq, hsplit']
  have hsum : (v.w, Td+F) = (v.w,Td) + (0,F) := by simp
  rw [hsum, map_add]

end

end SigmaModel.ConditionalInverse
