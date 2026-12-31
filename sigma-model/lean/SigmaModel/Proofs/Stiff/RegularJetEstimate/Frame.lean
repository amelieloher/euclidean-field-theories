module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Potential

/-!
# `RegularJetEstimate`: the potential in the frame which follows the prediction

P2:L2710–2713. The potential of the regular integral is written in the frame at the predicted
field. Near zero it is the pole chart potential read through a smooth odd change of the fine
variables, whose derivative adds the predicted tangent field.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred Filter Set
open scoped Topology Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The coarse field which the pole chart gives. -/
@[expose] noncomputable def spinV (v : g.Y → Amb d) : Config g.Y (d+1) :=
  fun Y => unitSpin (driftChart (v Y)) (driftChart_ne_zero _)

theorem spinV_coe {v : g.Y → Amb d} {Y : g.Y} (h : ‖v Y‖ ≤ 1) :
    (spinV v Y : Amb (d+1)) = driftChart (v Y) := by
  change hat (driftChart (v Y)) = _
  rw [hat, norm_driftChart h, inv_one, one_smul]

/-- The predicted unit field at a fine site. -/
@[expose] noncomputable def frameT (D : ConditionalData g d) (v : g.Y → Amb d) (x : g.X) :
    Amb (d+1) :=
  hat (∑ Y, g.P D.φ D.incoming.K x Y • driftChart (v Y))

/-- The fine spin in the frame which follows the prediction. -/
@[expose] noncomputable def mSpin (D : ConditionalData g d)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) (x : g.X) : Amb (d+1) :=
  Real.sqrt (1 - ‖fieldEquiv g.X d p.2 x‖^2) • frameT D p.1 x +
    transport (pole d) (frameT D p.1 x) (poleEmbed d (fieldEquiv g.X d p.2 x))

/-- The change of the fine variables from the moving frame to the pole chart. -/
@[expose] noncomputable def frameMap (D : ConditionalData g d)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) : (g.Y → Amb d) × (g.X × Fin d → ℝ) :=
  (p.1, (fieldEquiv g.X d).symm (fun x => polePart d (mSpin D p x)))

/-- The potential of the regular integral in the moving frame. -/
@[expose] noncomputable def framePot (D : ConditionalData g d)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) : ℝ := D.poleCore p.1 p.2

theorem polePart_pole : polePart d (pole d) = 0 := by
  ext k
  simp [pole, poleSpin]

theorem polePart_embed (a : Amb d) : polePart d (poleEmbed d a) = a := by
  ext k
  simp

theorem polePart_flip (w : Amb (d+1)) : polePart d (flip d w) = -polePart d w := by
  have h : flip d w = (2 * inner ℝ (pole d) w) • pole d - w := by
    change (ℝ ∙ pole d).reflection w = _
    rw [Submodule.reflection_singleton_apply, norm_pole]
    simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one]
    module
  rw [h, map_sub, map_smul, polePart_pole, smul_zero, zero_sub]

theorem frameT_neg (D : ConditionalData g d) (v : g.Y → Amb d) (x : g.X) :
    frameT D (-v) x = flip d (frameT D v x) := by
  unfold frameT
  rw [← hat_flip, map_sum]
  refine congrArg hat (Finset.sum_congr rfl fun Y _ => ?_)
  rw [map_smul, flip_driftChart]
  rfl

theorem frameMap_neg (D : ConditionalData g d)
    (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) : frameMap D (-p) = -frameMap D p := by
  have h (x : g.X) : mSpin D (-p) x = flip d (mSpin D p x) := by
    have h1 : fieldEquiv g.X d (-p).2 x = -fieldEquiv g.X d p.2 x := by
      rw [Prod.snd_neg, map_neg]
      rfl
    unfold mSpin
    rw [h1, Prod.fst_neg, frameT_neg, norm_neg, map_neg (poleEmbed d), ← flip_embed,
      transport_flip, map_add, map_smul]
  have h2 : (fun x => polePart d (mSpin D (-p) x)) = -fun x => polePart d (mSpin D p x) := by
    funext x
    rw [h, polePart_flip]
    rfl
  unfold frameMap
  rw [h2, map_neg]
  rfl

variable (D : ConditionalData g d) (hP : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
include hP

theorem frameT_zero (x : g.X) : frameT D (0 : g.Y → Amb d) x = pole d := by
  unfold frameT
  simp only [Pi.zero_apply, driftChart_zero]
  change hat (∑ Y, g.P D.φ D.incoming.K x Y • pole d) = pole d
  rw [← Finset.sum_smul, hP, one_smul, hat, norm_pole, inv_one, one_smul]

theorem mSpin_zero (x : g.X) : mSpin D 0 x = pole d := by
  have h1 : fieldEquiv g.X d (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)).2 x = 0 := by
    rw [Prod.snd_zero, map_zero]
    rfl
  unfold mSpin
  rw [h1, Prod.fst_zero, frameT_zero D hP]
  simp [transport]

theorem frameMap_zero : frameMap D 0 = 0 := by
  have h : (fun x => polePart d (mSpin D 0 x)) = 0 := by
    funext x
    rw [mSpin_zero D hP, polePart_pole]
    rfl
  unfold frameMap
  rw [h, map_zero]
  rfl

theorem contDiffAt_frameT (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => frameT D p.1 x) 0 :=
  contDiffAt_hat_average (fun Y => g.P D.φ D.incoming.K x Y) (hP x) fun Y =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb d) Y).comp
      (ContinuousLinearMap.fst ℝ (g.Y → Amb d) (g.X × Fin d → ℝ))

theorem contDiffAt_mSpin (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => mSpin D p x) 0 := by
  set L : (g.Y → Amb d) × (g.X × Fin d → ℝ) →L[ℝ] Amb d :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X => Amb d) x).comp
      ((fieldEquiv g.X d : (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d)).comp
        (ContinuousLinearMap.snd ℝ (g.Y → Amb d) (g.X × Fin d → ℝ))) with hL
  have hz : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => fieldEquiv g.X d p.2 x) 0 :=
    L.contDiff.contDiffAt
  have hz0 : fieldEquiv g.X d (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)).2 x = 0 := by
    rw [Prod.snd_zero, map_zero]
    rfl
  have hT := contDiffAt_frameT D hP x
  have hE : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) =>
        poleEmbed d (fieldEquiv g.X d p.2 x)) 0 :=
    ((poleEmbed d).toContinuousLinearMap.comp L).contDiff.contDiffAt
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) =>
        Real.sqrt (1 - ‖fieldEquiv g.X d p.2 x‖^2)) 0 :=
    (contDiffAt_const.sub (hz.norm_sq ℝ)).sqrt (by simp)
  have hden : 1 + inner ℝ (pole d) (frameT D (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)).1 x)
      ≠ 0 := by
    rw [Prod.fst_zero, frameT_zero D hP, real_inner_self_eq_norm_sq, norm_pole]
    norm_num
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => pole d + frameT D p.1 x) 0 :=
    contDiffAt_const.add hT
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => 1 + inner ℝ (pole d) (frameT D p.1 x)) 0 :=
    contDiffAt_const.add (contDiffAt_const.inner ℝ hT)
  have hq := (hT.inner ℝ hE).div hd hden
  exact (hs.smul hT).add (hE.sub (hq.smul h3))

theorem contDiffAt_frameMap : ContDiffAt ℝ (⊤ : ℕ∞) (frameMap D) 0 := by
  refine contDiffAt_fst.prodMk ?_
  refine (fieldEquiv g.X d).symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr fun x => ?_)
  exact (polePart d).contDiff.contDiffAt.comp 0 (contDiffAt_mSpin D hP x)

/-- Along a line the moving spin moves by the predicted field plus the fluctuation. -/
theorem hasDerivAt_mSpin (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) (x : g.X) :
    HasDerivAt (fun r : ℝ => mSpin D (r • p) x)
      (poleEmbed d ((∑ Y, g.P D.φ D.incoming.K x Y • p.1 Y) + fieldEquiv g.X d p.2 x)) 0 := by
  set z := fieldEquiv g.X d p.2 x with hz
  set T := fun r : ℝ => frameT D (r • p.1) x with hTdef
  have hT : HasDerivAt T (poleEmbed d (∑ Y, g.P D.φ D.incoming.K x Y • p.1 Y)) 0 :=
    hasDerivAt_hat_average (fun Y => g.P D.φ D.incoming.K x Y) (hP x) p.1
  have hT0 : T 0 = pole d := by
    change frameT D ((0:ℝ) • p.1) x = pole d
    rw [zero_smul, frameT_zero D hP]
  have hw : HasDerivAt (fun r : ℝ => r • poleEmbed d z) (poleEmbed d z) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const (poleEmbed d z)
  have hs : HasDerivAt (fun r : ℝ => Real.sqrt (1 - ‖r • z‖^2)) 0 0 := by
    have h1 : HasDerivAt (fun r : ℝ => 1 - ‖r • z‖^2) 0 0 := by
      have h2 : HasDerivAt (fun r : ℝ => r • z) z 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).smul_const z
      simpa using (h2.norm_sq).const_sub 1
    simpa using h1.sqrt (by simp)
  have hden : HasDerivAt (fun r : ℝ => 1 + inner ℝ (pole d) (T r)) 0 0 := by
    have h := ((hasDerivAt_const (0:ℝ) (pole d)).inner ℝ hT).const_add 1
    rwa [inner_pole_embed, inner_zero_left, add_zero] at h
  have hden0 : 1 + inner ℝ (pole d) (T 0) ≠ 0 := by
    rw [hT0, real_inner_self_eq_norm_sq, norm_pole]
    norm_num
  have hnum : HasDerivAt (fun r : ℝ => inner ℝ (T r) (r • poleEmbed d z)) 0 0 := by
    have h := hT.inner ℝ hw
    rwa [zero_smul, inner_zero_right, add_zero, hT0, inner_pole_embed] at h
  have hq : HasDerivAt
      (fun r : ℝ => inner ℝ (T r) (r • poleEmbed d z) / (1 + inner ℝ (pole d) (T r))) 0 0 := by
    have h := hnum.fun_div hden hden0
    simpa using h
  have hsum := (hasDerivAt_const (0:ℝ) (pole d)).add hT
  have h := (hs.smul hT).add (hw.sub (hq.smul hsum))
  simp only [zero_smul, norm_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Real.sqrt_one, one_smul] at h
  rw [inner_zero_right, zero_div, zero_smul, sub_zero, ← map_add] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  have h2 : fieldEquiv g.X d (r • p).2 x = r • z := by
    rw [Prod.smul_snd, map_smul]
    rfl
  unfold mSpin
  simp only [h2, Prod.smul_fst, map_smul]
  rfl

/-- The predicted tangent field in real coordinates. -/
@[expose] noncomputable def shiftW (D : ConditionalData g d) (v : g.Y → Amb d) :
    g.X × Fin d → ℝ :=
  (fieldEquiv g.X d).symm (fun x => ∑ Y, g.P D.φ D.incoming.K x Y • v Y)

theorem hasDerivAt_frameMap (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :
    HasDerivAt (fun r : ℝ => frameMap D (r • p)) (p.1, shiftW D p.1 + p.2) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => r • p.1) p.1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const p.1
  have h2 : HasDerivAt (fun r : ℝ => fun x => polePart d (mSpin D (r • p) x))
      (fun x => (∑ Y, g.P D.φ D.incoming.K x Y • p.1 Y) + fieldEquiv g.X d p.2 x) 0 := by
    refine hasDerivAt_pi.mpr fun x => ?_
    have h := (polePart d).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_mSpin D hP p x)
    rwa [polePart_embed] at h
  have h3 := (fieldEquiv g.X d).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) h2
  have h4 : (fieldEquiv g.X d).symm.toContinuousLinearMap
      (fun x => (∑ Y, g.P D.φ D.incoming.K x Y • p.1 Y) + fieldEquiv g.X d p.2 x) =
      shiftW D p.1 + p.2 := by
    change (fieldEquiv g.X d).symm
      ((fun x => ∑ Y, g.P D.φ D.incoming.K x Y • p.1 Y) + fieldEquiv g.X d p.2) = _
    rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [h4] at h3
  exact h1.prodMk h3

end SigmaModel.RegularJetEstimate
