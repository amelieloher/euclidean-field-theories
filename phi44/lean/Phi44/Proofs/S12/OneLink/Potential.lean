module

public import Phi44.Proofs.S12.OneLink.Joint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The potential of the conditional law as a function of the pair (coarse field, fine field)

`oneLinkPot V T (s, φ) = V(φ) + ½ |Tφ - s|²` (paper line 1235). Its directional derivatives of order two and three in the
fine directions are `V'' + T*T` and `V'''`, and in a coarse direction `e_{y'}` the derivative of `∂_z` is `-T(y', z)`
(paper lines 3906–3912).
-/

open Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

section Quad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [Fintype Y]

public theorem oneLinkDir_quad (ℓ : Y → E →L[ℝ] ℝ) (v : E) :
    oneLinkDir (fun q => 1 / 2 * ∑ y, (ℓ y q) ^ 2) v = fun p => ∑ y, ℓ y p * ℓ y v := by
  funext p
  have h1 (y : Y) : HasFDerivAt (fun q => ℓ y q) (ℓ y) p := (ℓ y).hasFDerivAt
  have hd (y : Y) := (h1 y).pow 2
  have hs := (HasFDerivAt.sum (u := (univ : Finset Y)) (fun y _ => hd y)).const_mul (1 / 2 : ℝ)
  have hsum : (fun q : E => (1 / 2 : ℝ) * (∑ y, fun q => (ℓ y q) ^ 2) q) = fun q => 1 / 2 * ∑ y, (ℓ y q) ^ 2 := by
    funext q
    simp only [Finset.sum_apply]
  unfold oneLinkDir
  rw [← hsum, hs.fderiv]
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul, Nat.reduceSubDiff, pow_one]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

public theorem oneLinkDir_lin (ℓ : Y → E →L[ℝ] ℝ) (c : Y → ℝ) (v : E) :
    oneLinkDir (fun q => ∑ y, ℓ y q * c y) v = fun _ => ∑ y, ℓ y v * c y := by
  funext p
  have h1 (y : Y) : HasFDerivAt (fun q => ℓ y q) (ℓ y) p := (ℓ y).hasFDerivAt
  have hs := HasFDerivAt.sum (u := (univ : Finset Y)) (fun y _ => (h1 y).mul_const (c y))
  have hsum : (fun q : E => (∑ y, fun q => ℓ y q * c y) q) = fun q => ∑ y, ℓ y q * c y := by
    funext q
    simp only [Finset.sum_apply]
  unfold oneLinkDir
  rw [← hsum, hs.fderiv]
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

end Quad

section Potential

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The coordinate `p ↦ (T φ)(y) - s(y)` of the pair `p = (s, φ)`, as a continuous linear map. -/
noncomputable def oneLinkCoord (T : Matrix Y X ℝ) (y : Y) : ((Y → ℝ) × (X → ℝ)) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => ℝ) y).comp T.mulVecLin.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ (Y → ℝ) (X → ℝ))
    - (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => ℝ) y).comp (ContinuousLinearMap.fst ℝ (Y → ℝ) (X → ℝ))

omit [Fintype Y] in
theorem oneLinkCoord_apply (T : Matrix Y X ℝ) (y : Y) (p : (Y → ℝ) × (X → ℝ)) :
    oneLinkCoord T y p = (T *ᵥ p.2) y - p.1 y := by
  simp [oneLinkCoord]

/-- `V(φ) + ½ |Tφ - s|²` as a function of `p = (s, φ)`. -/
@[expose] public noncomputable def oneLinkPot (V : (X → ℝ) → ℝ) (T : Matrix Y X ℝ) (p : (Y → ℝ) × (X → ℝ)) : ℝ :=
  V p.2 + 1 / 2 * ∑ y, ((T *ᵥ p.2) y - p.1 y) ^ 2

theorem oneLinkPot_eq (V : (X → ℝ) → ℝ) (T : Matrix Y X ℝ) :
    oneLinkPot V T = fun p => (fun q : (Y → ℝ) × (X → ℝ) => V q.2) p +
      (fun q : (Y → ℝ) × (X → ℝ) => 1 / 2 * ∑ y, (oneLinkCoord T y q) ^ 2) p := by
  funext p
  simp [oneLinkPot, oneLinkCoord_apply]

public theorem oneLinkPot_contDiff {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) (T : Matrix Y X ℝ) :
    ContDiff ℝ ∞ (oneLinkPot V T) := by
  rw [oneLinkPot_eq]
  refine (hV.comp contDiff_snd).add ?_
  exact contDiff_const.mul (ContDiff.sum fun y _ => ((oneLinkCoord T y).contDiff).pow 2)

theorem oneLinkDir_comp_snd {f : (X → ℝ) → ℝ} (hf : Differentiable ℝ f) (v : (Y → ℝ) × (X → ℝ)) :
    oneLinkDir (fun q : (Y → ℝ) × (X → ℝ) => f q.2) v = fun p => oneLinkDir f v.2 p.2 := by
  funext p
  have h : HasFDerivAt (fun q : (Y → ℝ) × (X → ℝ) => f q.2)
      ((fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ (Y → ℝ) (X → ℝ))) p :=
    (hf p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  unfold oneLinkDir
  rw [h.fderiv]
  simp

public theorem oneLinkPot_dir {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) (T : Matrix Y X ℝ)
    (v : (Y → ℝ) × (X → ℝ)) :
    oneLinkDir (oneLinkPot V T) v = fun p => oneLinkDir V v.2 p.2 + ∑ y, ((T *ᵥ p.2) y - p.1 y) * ((T *ᵥ v.2) y - v.1 y) := by
  have hq0 : ContDiff ℝ ∞ (fun q : (Y → ℝ) × (X → ℝ) => 1 / 2 * ∑ y, (oneLinkCoord T y q) ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun y _ => ((oneLinkCoord T y).contDiff).pow 2)
  have hq : Differentiable ℝ (fun q : (Y → ℝ) × (X → ℝ) => 1 / 2 * ∑ y, (oneLinkCoord T y q) ^ 2) :=
    hq0.differentiable (by simp)
  have hVs : Differentiable ℝ (fun q : (Y → ℝ) × (X → ℝ) => V q.2) :=
    (hV.comp contDiff_snd).differentiable (by simp)
  funext p
  rw [oneLinkPot_eq, oneLinkDir_add hVs hq, oneLinkDir_comp_snd (hV.differentiable (by simp)),
    oneLinkDir_quad]
  simp [oneLinkCoord_apply]

/-- The second derivative of the pair potential: `∂_v ∂_w` is `V''(v, w)` plus the constant form of `½ |Tφ - s|²`. -/
public theorem oneLinkPot_dir2 {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) (T : Matrix Y X ℝ)
    (w v : (Y → ℝ) × (X → ℝ)) :
    oneLinkDir (oneLinkDir (oneLinkPot V T) w) v = fun p =>
      oneLinkDir (oneLinkDir V w.2) v.2 p.2 + ∑ y, ((T *ᵥ v.2) y - v.1 y) * ((T *ᵥ w.2) y - w.1 y) := by
  have hVw : ContDiff ℝ ∞ (oneLinkDir V w.2) := oneLinkDir_contDiff hV _
  have hd1 : Differentiable ℝ (fun q : (Y → ℝ) × (X → ℝ) => oneLinkDir V w.2 q.2) :=
    (hVw.comp contDiff_snd).differentiable (by simp)
  have hd2' : ContDiff ℝ ∞ (fun q : (Y → ℝ) × (X → ℝ) =>
      ∑ y, oneLinkCoord T y q * ((T *ᵥ w.2) y - w.1 y)) :=
    ContDiff.sum fun y _ => (oneLinkCoord T y).contDiff.mul contDiff_const
  have hd2 : Differentiable ℝ (fun q : (Y → ℝ) × (X → ℝ) =>
      ∑ y, oneLinkCoord T y q * ((T *ᵥ w.2) y - w.1 y)) := hd2'.differentiable (by simp)
  have e : oneLinkDir (oneLinkPot V T) w = fun p => oneLinkDir V w.2 p.2 +
      ∑ y, oneLinkCoord T y p * ((T *ᵥ w.2) y - w.1 y) := by
    rw [oneLinkPot_dir hV]; funext p; simp [oneLinkCoord_apply]
  funext p
  rw [e, oneLinkDir_add hd1 hd2, oneLinkDir_comp_snd (hVw.differentiable (by simp)),
    oneLinkDir_lin (fun y => oneLinkCoord T y)]
  simp [oneLinkCoord_apply]

/-- The third derivative of the pair potential is that of `V`. -/
public theorem oneLinkPot_dir3 {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) (T : Matrix Y X ℝ)
    (u w v : (Y → ℝ) × (X → ℝ)) :
    oneLinkDir (oneLinkDir (oneLinkDir (oneLinkPot V T) u) w) v = fun p =>
      oneLinkDir (oneLinkDir (oneLinkDir V u.2) w.2) v.2 p.2 := by
  have hVw : ContDiff ℝ ∞ (oneLinkDir (oneLinkDir V u.2) w.2) :=
    oneLinkDir_contDiff (oneLinkDir_contDiff hV _) _
  have hd1 : Differentiable ℝ (fun q : (Y → ℝ) × (X → ℝ) => oneLinkDir (oneLinkDir V u.2) w.2 q.2) :=
    (hVw.comp contDiff_snd).differentiable (by simp)
  have hd2 : Differentiable ℝ (fun _ : (Y → ℝ) × (X → ℝ) =>
      ∑ y, ((T *ᵥ w.2) y - w.1 y) * ((T *ᵥ u.2) y - u.1 y)) := differentiable_const _
  rw [oneLinkPot_dir2 hV]
  funext p
  rw [oneLinkDir_add hd1 hd2, oneLinkDir_comp_snd (hVw.differentiable (by simp)), oneLinkDir_const]
  simp

end Potential

section Entries

variable {X : Type*} [Fintype X]

public theorem oneLinkDir_two_eq {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (v w p : X → ℝ) :
    iteratedFDeriv ℝ 2 f p ![w, v] = oneLinkDir (oneLinkDir f v) w p := by
  rw [iteratedFDeriv_two_apply, oneLinkDir_dir hf]
  rfl

public theorem oneLinkDir_three_eq {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (u v w p : X → ℝ) :
    iteratedFDeriv ℝ 3 f p ![w, v, u] = oneLinkDir (oneLinkDir (oneLinkDir f u) v) w p := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) p :=
    (hf.differentiable_iteratedFDeriv (m := 2) (by decide)) p
  rw [hd.iteratedFDeriv_succ_apply_left']
  have : (fun y => iteratedFDeriv ℝ 2 f y (Fin.tail ![w, v, u])) = oneLinkDir (oneLinkDir f u) v := by
    funext y
    have h : Fin.tail ![w, v, u] = ![v, u] := by
      funext i; fin_cases i <;> rfl
    rw [h, oneLinkDir_two_eq hf]
  rw [this]
  rfl

end Entries

end Phi44.Proofs
