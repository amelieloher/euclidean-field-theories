module

public import SigmaModel.Proofs.Spin.Divergence.LiftGeometry
public import SigmaModel.Proofs.Spin.Divergence.ObservationScore

/-!
# Full-block agreement of the lifted readout

L3358–L3367. The auxiliary block's lifted input and output sites form
a full actual block with its original offsets.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg

noncomputable section

theorem siteOf_project {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (g : StepGrid) (T : Periods G) (U : Periods H)
    (hc : T.IsCoarse g U) (Y k : Lattice) :
    T.siteOf g U (U.proj Y) k = T.proj (g.mat *ᵥ Y + k) := by
  have hY : U.proj (U.lift (U.proj Y) - Y) = 0 := by rw [map_sub,U.proj_lift,sub_self]
  have h : T.proj (g.mat *ᵥ (U.lift (U.proj Y) - Y)) = 0 :=
    (hc _).mpr ⟨_,hY,rfl⟩
  unfold Periods.siteOf
  rw [Matrix.mulVec_sub,map_sub,sub_eq_zero] at h
  rw [map_add,map_add,h]

theorem inputLift_siteOf {L r : ℕ} [NeZero L] (g : StepGrid) (hg : g.IsLawful)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1)) (O : Lattice)
    (Y : (spinAux L r).Grp 1) (k : g.block) :
    SpinAuxiliary.inputLift g O (((spinAux L r).per 0).siteOf g ((spinAux L r).per 1) Y k) =
      g.mat *ᵥ (O + ((spinAux L r).per 1).lift Y) + k.1 := by
  let X := spinAux L r
  let T := X.per 0
  let U := X.per 1
  let x := T.siteOf g U Y k
  let v := T.lift x
  have hv : T.proj (v - (g.mat *ᵥ U.lift Y + k.1)) = 0 := by
    rw [map_sub,T.proj_lift, ← Periods.siteOf, sub_self]
  obtain ⟨z,hz,hv⟩ := (hc _).mp hv
  have he : v = k.1 + g.mat *ᵥ (U.lift Y + z) := by
    rw [Matrix.mulVec_add, ← hv]
    abel
  have hi : g.index v = U.lift Y + z := by
    rw [he,hg.index_add,(ObsFold.mem_block hg k.1).mp k.2, zero_add]
  have hY : U.proj (g.index v) = Y := by rw [hi,map_add,U.proj_lift,hz,add_zero]
  change g.mat *ᵥ (O + U.lift (U.proj (g.index v))) + (v - g.mat *ᵥ g.index v) = _
  rw [hY, hi, he, add_sub_cancel_right]

theorem label_siteOf {L r : ℕ} [NeZero L] {G H : Type}
    [AddCommGroup G] [AddCommGroup H] (g : StepGrid) (hg : g.IsLawful)
    (T : Periods G) (U : Periods H) (hTU : T.IsCoarse g U)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1)) (O : Lattice)
    (Y : (spinAux L r).Grp 1) (k : g.block) :
    T.proj (SpinAuxiliary.inputLift g O
      (((spinAux L r).per 0).siteOf g ((spinAux L r).per 1) Y k)) =
      T.siteOf g U (U.proj (O+((spinAux L r).per 1).lift Y)) k := by
  rw [inputLift_siteOf g hg hc, siteOf_project g T U hTU]

/-- The actual and auxiliary observation score coincide at every lifted
input site, without a boundary strip. -/
theorem observation_scores_agree {L r n : ℕ} [NeZero L] {G H : Type}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G]
    (g : StepGrid) (A : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular A) (b : ℝ) (hb : 0 < b)
    (T : Periods G) (U : Periods H) (hTU : T.IsCoarse g U)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1)) (O : Lattice)
    (q : Config G n) (V : Config H n) (x : (spinAux L r).Grp 0) (R : Amb n →L[ℝ] Amb n) :
    let S := (spinAux L r).per 0
    let S' := (spinAux L r).per 1
    let label := fun y => T.proj (SpinAuxiliary.inputLift g O y)
    let v := SpinAuxiliary.pullOutput (L := L) (r := r) U O V
    rotDeriv (label x) R (observationAction g b T U hg.lawful hTU V) (ambientConfig q) =
      rotDeriv x R (observationAction g b S S' hg.lawful hc v)
        (ambientConfig (fun y => q (label y))) := by
  intro S S' label v
  obtain ⟨⟨Y,k⟩,hx⟩ := (ObsEnergy.blockSiteEquiv hg.lawful hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at hx
  rw [← hx, show label (S.siteOf g S' Y k) =
    T.siteOf g U (U.proj (O+S'.lift Y)) k from label_siteOf g hg.lawful T U hTU hc O Y k]
  rw [observation_score_at g b T U A hn hg hb hTU,
    observation_score_at g b S S' A hn hg hb hc]
  congr 1
  funext l
  exact congrArg (fun y => (q y : Amb n))
    (label_siteOf g hg.lawful T U hTU hc O Y l).symm

end

end SigmaModel.SpinDivergence
