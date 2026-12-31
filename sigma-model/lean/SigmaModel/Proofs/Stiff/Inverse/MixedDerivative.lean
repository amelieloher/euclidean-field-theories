module

public import SigmaModel.Proofs.Stiff.Convexity.Derivatives
public import SigmaModel.Proofs.Stiff.Inverse.CoordinateJets

/-!
# ConditionalInverse: differentiate a coarse variation in the fine coordinates
P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff Filter
open scoped Topology

noncomputable section

section Calculus

variable {P Z F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem fderiv_eval_const {f : P → Z →L[ℝ] F} {p : P}
    (hf : DifferentiableAt ℝ f p) (u : P) (w : Z) :
    fderiv ℝ (fun q => f q w) p u = fderiv ℝ f p u w := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

private theorem fderiv2_eval_const {f : P → Z →L[ℝ] F} {p : P}
    (hf : ContDiffAt ℝ 2 f p) (u v : P) (w : Z) :
    fderiv ℝ (fderiv ℝ (fun q => f q w)) p v u = fderiv ℝ (fderiv ℝ f) p v u w := by
  let L := ContinuousLinearMap.apply ℝ F w
  let E := ContinuousLinearMap.compL ℝ P (Z →L[ℝ] F) F L
  have he : fderiv ℝ (fun q => f q w) =ᶠ[𝓝 p] fun q => E (fderiv ℝ f q) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    ext a
    exact fderiv_eval_const (hq.differentiableAt (by simp)) a w
  rw [he.fderiv_eq]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh := (E.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  change fderiv ℝ (E ∘ fderiv ℝ f) p v u = _
  rw [hh]
  rfl

/-- A fixed direction in the derivative can be put in the last jet slot. -/
theorem affine_variation_first {f : P → F} (L : Z →L[ℝ] P) (a w : P) (z u : Z)
    (hf : ContDiffAt ℝ 2 f (a + L z)) :
    fderiv ℝ (fun z => fderiv ℝ f (a + L z) w) z u =
      iteratedFDeriv ℝ 2 f (a + L z) ![L u, w] := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv := hd.clm_apply (differentiableAt_const w)
  rw [ConditionalConvexity.fderiv_comp_affine L a hv]
  rw [fderiv_eval_const hd, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

/-- The second derivative of the affine variation keeps the coarse direction in the last slot. -/
theorem affine_variation_second {f : P → F} (L : Z →L[ℝ] P) (a w : P) (z u v : Z)
    (hf : ContDiffAt ℝ 3 f (a + L z)) :
    fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ f (a + L z) w)) z v u =
      iteratedFDeriv ℝ 3 f (a + L z) ![L v, L u, w] := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) (a + L z) := hf.fderiv_right (by norm_num)
  have hv := hd.clm_apply (g := fun _ => w) contDiffAt_const
  rw [ConditionalConvexity.fderiv2_comp_affine L a hv]
  rw [fderiv2_eval_const hd, iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_one_apply]
  rfl

end Calculus

variable {g : Grid} {d : ℕ}

/-- The canonical variation of a spin family, with external velocity in ambient coordinates. -/
@[expose] def coarseVariation (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  deriv (fun t => normalizedExtension (fun V' => F V' z)
    (fun Y => (V Y : Amb (d+1)) + t • w Y)) (0 : ℝ)

abbrev VariationDomain (g : Grid) (d : ℕ) := (g.Y → Amb (d+1)) × EuclidCoords g.X d

private theorem coarseVariation_eq
    (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (hf : DifferentiableAt ℝ
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    coarseVariation F V w z =
      fderiv ℝ (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
        ((fun Y => (V Y : Amb (d+1))), z) (w,0) := by
  let V₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1))
  let q : ℝ → VariationDomain g d := fun t => (V₀ + t • w,z)
  let G : VariationDomain g d → ℝ := fun p =>
    normalizedExtension (fun V' => F V' p.2) p.1
  have hd : HasDerivAt q (w,0) 0 := by
    simpa only [q, one_smul, id_eq] using
      ((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add V₀).prodMk
        (hasDerivAt_const (0 : ℝ) z))
  have he : q 0 = (V₀,z) := by simp [q]
  have hh := (he.symm ▸ hf.hasFDerivAt).comp_hasDerivAt 0 hd
  have hq : G ∘ q = fun t : ℝ => normalizedExtension (fun V' => F V' z)
      (fun Y => (V Y : Amb (d+1)) + t • w Y) := by
    funext t
    change normalizedExtension (fun V' => F V' z) (V₀ + t • w) = _
    congr 1
  unfold coarseVariation
  rw [← hq]
  exact hh.deriv.trans (by rw [he])

/-- Smoothness of the canonical source follows from smoothness of the joint family. -/
theorem coarseVariation_smooth
    {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} (w : g.Y → Amb (d+1))
    (hf : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    ContDiff ℝ (⊤ : ℕ∞) (coarseVariation F V w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have h := coarseVariation_eq F V w
  have he := funext fun z => h z ((hf z).differentiableAt (by simp))
  rw [he]
  have hd := (hf z).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hq : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : EuclidCoords g.X d => ((fun Y => (V Y : Amb (d+1))), z)) z := by fun_prop
  exact (hd.comp z hq).clm_apply contDiffAt_const

/-- The response gradient contracts the joint two-jet with the coarse velocity. -/
theorem coarseVariation_first {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (u : EuclidCoords g.X d)
    (hf : ∀ z, ContDiffAt ℝ 2
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    fderiv ℝ (coarseVariation F V w) z u =
      iteratedFDeriv ℝ 2
        (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
        ((fun Y => (V Y : Amb (d+1))), z) ![(0,u), (w,0)] := by
  let L : EuclidCoords g.X d →L[ℝ] VariationDomain g d :=
    ContinuousLinearMap.inr ℝ _ _
  let a : VariationDomain g d := ((fun Y => (V Y : Amb (d+1))), 0)
  have he (z : EuclidCoords g.X d) : a + L z = ((fun Y => (V Y : Amb (d+1))), z) := by
    change ((fun Y => (V Y : Amb (d+1))) + 0, 0+z) = _
    simp
  have hs := funext fun z => coarseVariation_eq F V w z ((hf z).differentiableAt (by simp))
  rw [hs]
  have hh := affine_variation_first L a (w,0) z u ((he z).symm ▸ hf z)
  simp only [he] at hh
  simpa only [L, ContinuousLinearMap.inr_apply] using hh

/-- The Hessian of the response source contracts the joint three-jet with the coarse velocity. -/
theorem coarseVariation_second {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (u v : EuclidCoords g.X d)
    (hf : ∀ z, ContDiffAt ℝ 3
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    fderiv ℝ (fderiv ℝ (coarseVariation F V w)) z v u =
      iteratedFDeriv ℝ 3
        (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
        ((fun Y => (V Y : Amb (d+1))), z) ![(0,v), (0,u), (w,0)] := by
  let L : EuclidCoords g.X d →L[ℝ] VariationDomain g d :=
    ContinuousLinearMap.inr ℝ _ _
  let a : VariationDomain g d := ((fun Y => (V Y : Amb (d+1))), 0)
  have he (z : EuclidCoords g.X d) : a + L z = ((fun Y => (V Y : Amb (d+1))), z) := by
    change ((fun Y => (V Y : Amb (d+1))) + 0, 0+z) = _
    simp
  have hs := funext fun z => coarseVariation_eq F V w z ((hf z).differentiableAt (by simp))
  rw [hs]
  have hh := affine_variation_second L a (w,0) z u v ((he z).symm ▸ hf z)
  simp only [he] at hh
  simpa only [L, ContinuousLinearMap.inr_apply] using hh

end

end SigmaModel.ConditionalInverse
