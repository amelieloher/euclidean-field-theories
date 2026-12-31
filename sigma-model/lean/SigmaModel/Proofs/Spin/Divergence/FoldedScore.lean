module

public import SigmaModel.Proofs.Spin.Smoothing.FoldScores
public import SigmaModel.Proofs.Spin.Smoothing.Geometry
public import SigmaModel.Proofs.Lift.UncutEquivariance.ActionTrace

/-!
# Action scores in translated lattice windows

L3364–L3367. A local torus score can be read from the patches anchored
at each negative offset from its site.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg SpinSmoothing

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

def foldedPatchAction (T : Periods G) (r : ℕ) (hT : T.Long (4*(r : ℝ)+1))
    (F : (spinWindow 0 r → Amb n) → ℝ) (v : G → Amb n) : ℝ :=
  ∑ a : G, F (patchRestriction (windowEmbedding T r hT a) v)

omit [DecidableEq G] in
theorem folded_patch_smooth (T : Periods G) (r : ℕ) (hT : T.Long (4*(r : ℝ)+1))
    (F : (spinWindow 0 r → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F) :
    ContDiff ℝ (⊤ : ENat) (foldedPatchAction T r hT F) :=
  ContDiff.sum fun a _ => hF.comp (patchRestriction (windowEmbedding T r hT a)).contDiff

theorem folded_patch_score (T : Periods G) (r : ℕ) (hT : T.Long (4*(r : ℝ)+1))
    (F : (spinWindow 0 r → Amb n) → ℝ) (hF : Differentiable ℝ F)
    (v : G → Amb n) (x : G) (R : Amb n →L[ℝ] Amb n) :
    rotDeriv x R (foldedPatchAction T r hT F) v =
      ∑ j : spinWindow 0 r, rotDeriv j R F (fun k => v (x + T.proj (k.1-j.1))) := by
  let J := spinWindow 0 r
  let e := fun a : G => windowEmbedding T r hT a
  let b : J ↪ G := ⟨fun j => x - T.proj j.1, by
    intro j k h
    apply (e x).injective
    have he := sub_right_inj.mp h
    change x + T.proj j.1 = x + T.proj k.1
    rw [he]⟩
  let D := fun a : G => rotDeriv x R (F ∘ patchRestriction (e a)) v
  unfold foldedPatchAction
  change rotDeriv x R (fun v => ∑ a, (F ∘ patchRestriction (e a)) v) v = _
  rw [rotDeriv, fderiv_fun_sum (fun a _ =>
    (hF.comp (patchRestriction (e a)).differentiable).differentiableAt), _root_.sum_apply]
  change (∑ a, D a) = _
  have hout (a : G) (ha : a ∉ Finset.univ.map b) : D a = 0 := by
    apply rotDeriv_restrict_miss _ _ _ _ _ hF.differentiableAt
    rintro ⟨j,hj⟩
    apply ha
    apply Finset.mem_map.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    change a + T.proj j.1 = x at hj
    change x - T.proj j.1 = a
    rw [← hj]
    abel
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map b)) (fun a _ => hout a),
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  have hx : e (b j) j = x := by
    change x - T.proj j.1 + T.proj j.1 = x
    abel
  dsimp only [D]
  rw [← hx, rotDeriv_restrict_hit _ _ _ _ _ hF.differentiableAt]
  congr 1
  funext k
  rw [hx]
  change v (x - T.proj j.1 + T.proj k.1) = v (x + T.proj (k.1-j.1))
  rw [map_sub]
  congr 1
  abel

omit [DecidableEq G] in
theorem folded_action_trace (T : Periods G) (K : StepRules) (i : ℕ)
    {σ : ℝ} (hσ : 3 ≤ σ) (b : ℝ) {Fc : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm Fc κ) (hT : T.Long (4*(⌈σ^6⌉₊ : ℝ)+1))
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (q : Config G n) :
    foldedPatchAction T ⌈σ^6⌉₊ hT (ambientMainPatch K i σ b κ + R) (ambientConfig q) =
      spinActionFold T (fun x q => spinActionMain K i σ b κ x q + spinActionTranslate R x q) q := by
  unfold foldedPatchAction spinActionFold
  apply Finset.sum_congr rfl
  intro a _
  have he : patchRestriction (windowEmbedding T ⌈σ^6⌉₊ hT a) (ambientConfig q) =
      fun z : spinActionPatch σ 0 => (q (T.proj (T.lift a + z.1)) : Amb n) := by
    funext z
    change (q (a + T.proj z.1) : Amb n) = q (T.proj (T.lift a + z.1))
    rw [map_add, T.proj_lift]
  rw [he]
  change ambientMainPatch K i σ b κ _ + R _ = _
  rw [LiftUncut.main_patch_at T K i hσ b hκ]
  rfl

/-- Scores of the same folded patch agree at sites with identical patch data. -/
theorem folded_score_agrees {G' : Type} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (T : Periods G) (T' : Periods G') (r : ℕ)
    (hT : T.Long (4*(r : ℝ)+1)) (hT' : T'.Long (4*(r : ℝ)+1))
    (F : (spinWindow 0 r → Amb n) → ℝ) (hF : Differentiable ℝ F)
    (v : G → Amb n) (w : G' → Amb n) (x : G) (y : G')
    (R : Amb n →L[ℝ] Amb n)
    (h : ∀ j k : spinWindow 0 r, v (x + T.proj (k.1-j.1)) =
      w (y + T'.proj (k.1-j.1))) :
    rotDeriv x R (foldedPatchAction T r hT F) v =
      rotDeriv y R (foldedPatchAction T' r hT' F) w := by
  rw [folded_patch_score T r hT F hF, folded_patch_score T' r hT' F hF]
  exact Finset.sum_congr rfl fun j _ => congrArg (rotDeriv j R F) (funext (h j))

omit [AddCommGroup G] in
/-- An ambient rotation score of a unit spin is bounded by the ordinary
first derivative of its smooth extension. -/
theorem rotDeriv_le_fderiv (F : (G → Amb n) → ℝ) (q : Config G n)
    (x : G) (R : Amb n →L[ℝ] Amb n) (hR : ‖R‖ ≤ 1) :
    |rotDeriv x R F (ambientConfig q)| ≤ ‖fderiv ℝ F (ambientConfig q)‖ := by
  rw [← Real.norm_eq_abs,rotDeriv]
  have h : ‖siteGenerator x R (ambientConfig q)‖ ≤ 1 := by
    rw [siteGenerator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,ContinuousLinearMap.single_apply,Pi.norm_single]
    exact ((R.le_opNorm (q x)).trans (by simpa using hR))
  exact ((fderiv ℝ F (ambientConfig q)).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) h)

theorem folded_score_bound (T : Periods G) (r : ℕ)
    (hT : T.Long (4*(r : ℝ)+1)) (F : (spinWindow 0 r → Amb n) → ℝ)
    (hF : Differentiable ℝ F) (B : ℝ)
    (hB : ∀ q : Config (spinWindow 0 r) n, ∀ x R, SpinSkew R → ‖R‖ ≤ 1 →
      |rotDeriv x R F (ambientConfig q)| ≤ B)
    (q : Config G n) (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) (hRn : ‖R‖ ≤ 1) :
    |rotDeriv x R (foldedPatchAction T r hT F) (ambientConfig q)| ≤
      (2*(r : ℝ)+1)^2*B := by
  rw [folded_patch_score T r hT F hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : spinWindow 0 r, B := Finset.sum_le_sum fun j _ =>
      hB (fun k => q (x+T.proj (k.1-j.1))) j R hR hRn
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,window_card]
      push_cast
      ring

end

end SigmaModel.SpinDivergence
