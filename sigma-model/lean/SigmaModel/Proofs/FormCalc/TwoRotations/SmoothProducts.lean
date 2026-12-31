module

public import SigmaModel.Proofs.FormCalc.TwoRotations.Arrays
import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Smooth separate products
Pullbacks and wedges for TwoRotations and RotationScore (L4836–L4840, L5928).
-/

@[expose] public section

open ContinuousAlternatingMap

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

/-- Restriction of ambient configurations along any map of sites. -/
noncomputable def restrictCLM (s : κ → ι) : (ι → Amb n) →L[ℝ] (κ → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (s x)

omit [Fintype ι] [Fintype κ] in
theorem restrictCLM_apply (s : κ → ι) (u : ι → Amb n) :
    restrictCLM s u = u ∘ s := rfl

omit [Fintype ι] [Fintype κ] in
private theorem restrict_frame_in {s : κ → ι} (hs : Function.Injective s)
    (u : ι → Amb n) (b : κ × Fin n) :
    restrictCLM s (ambFrame u (s b.1, b.2)) = ambFrame (u ∘ s) b := by
  classical
  ext x
  by_cases hx : x = b.1
  · subst x
    simp [restrictCLM, ambFrame]
  · have hx' : s x ≠ s b.1 := fun h => hx (hs h)
    simp [restrictCLM, ambFrame, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx']

omit [Fintype ι] [Fintype κ] in
private theorem restrict_frame_out (s : κ → ι) (u : ι → Amb n) (b : ι × Fin n)
    (hb : b.1 ∉ Set.range s) : restrictCLM s (ambFrame u b) = 0 := by
  classical
  ext x
  have hx : s x ≠ b.1 := fun h => hb ⟨x, h⟩
  simp [restrictCLM, ambFrame, Pi.single_eq_of_ne hx]

/-- Smooth pullback under restriction of spins. -/
noncomputable def pull (s : κ → ι) (a : Smooth 𝕜 κ n p) : Smooth 𝕜 ι n p where
  toFun u := compContinuousLinearMapCLM (restrictCLM s) (a.toFun (restrictCLM s u))
  smooth := (compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p)
    (restrictCLM s)).contDiff.comp (a.smooth.comp (restrictCLM s).contDiff)

theorem pull_coeff (s : κ → ι) (hs : Function.Injective s) (a : Smooth 𝕜 κ n p)
    (I : Idx ι n p) (u : ι → Amb n) :
    (pull s a).coeff I u = extendSlots s (fun J => a.coeff J (u ∘ s)) I := by
  classical
  by_cases h : ∃ J, slotMap s J = I
  · obtain ⟨J, rfl⟩ := h
    rw [extendSlots_apply hs]
    simp only [Smooth.coeff, pull, compContinuousLinearMapCLM_apply,
      compContinuousLinearMap_apply, slotMap]
    congr 1
    funext k
    exact restrict_frame_in hs u (J k)
  · have hx : ∃ k, (I k).1 ∉ Set.range s := by
      by_contra! hx
      choose f hf using hx
      exact h ⟨fun k => (f k, (I k).2), funext fun k => Prod.ext (hf k) rfl⟩
    rw [extendSlots_zero _ hx]
    obtain ⟨k, hk⟩ := hx
    simp only [Smooth.coeff, pull, compContinuousLinearMapCLM_apply,
      compContinuousLinearMap_apply]
    apply map_coord_zero _ k
    exact restrict_frame_out s u (I k) hk

noncomputable def oneCLM (b : Smooth 𝕜 ι n 1) (u : ι → Amb n) :
    (ι → Amb n) →L[ℝ] 𝕜 :=
  continuousMultilinearCurryFin1 ℝ (ι → Amb n) 𝕜 (b.toFun u).toContinuousMultilinearMap

private theorem oneCLM_smooth (b : Smooth 𝕜 ι n 1) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (oneCLM b) :=
  (continuousMultilinearCurryFin1 ℝ (ι → Amb n) 𝕜).toLinearIsometry.toContinuousLinearMap
    |>.contDiff.comp ((toContinuousMultilinearMapCLM (𝕜 := ℝ)
      (E := ι → Amb n) (F := 𝕜) (ι := Fin 1) ℝ).contDiff.comp b.smooth)

private theorem oneCLM_eval (b : Smooth 𝕜 ι n 1) (u d : ι → Amb n) :
    oneCLM b u d = b.toFun u (fun _ => d) := by
  rw [oneCLM, continuousMultilinearCurryFin1_apply]
  rfl

/-- Wedge a smooth one-form on the left of another smooth form. -/
noncomputable def wedgeLeft (b : Smooth 𝕜 ι n 1) (a : Smooth 𝕜 ι n p) :
    Smooth 𝕜 ι n (p + 1) where
  toFun u := alternatizeUncurryFinCLM ℝ (ι → Amb n) 𝕜
    (((RCLike.reCLM.comp (oneCLM b u)).smulRight (a.toFun u)) +
      ((RCLike.imCLM.comp (oneCLM b u)).smulRight ((RCLike.I : 𝕜) • a.toFun u)))
  smooth := by
    have h₁ := (ContDiff.clm_comp (contDiff_const :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ι → Amb n => (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)))
      (oneCLM_smooth b)).smulRight a.smooth
    have h₂ := (ContDiff.clm_comp (contDiff_const :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ι → Amb n => (RCLike.imCLM : 𝕜 →L[ℝ] ℝ)))
      (oneCLM_smooth b)).smulRight (a.smooth.const_smul (RCLike.I : 𝕜))
    exact (alternatizeUncurryFinCLM ℝ (ι → Amb n) 𝕜 (n := p)).contDiff.comp
      (h₁.add h₂)

theorem wedgeLeft_coeff (b : Smooth 𝕜 ι n 1) (a : Smooth 𝕜 ι n p)
    (I : Idx ι n (p + 1)) (u : ι → Amb n) :
    (wedgeLeft b a).coeff I u = ∑ k : Fin (p + 1),
      (-1 : 𝕜) ^ (k : ℕ) * b.coeff (fun _ => I k) u * a.coeff (I ∘ k.succAbove) u := by
  simp only [Smooth.coeff, wedgeLeft, alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply, oneCLM_eval,
    coe_add, Pi.add_apply, coe_smul, Pi.smul_apply,
    RCLike.real_smul_eq_coe_mul,
    smul_eq_mul, Function.comp_def]
  rw [zsmul_eq_mul]
  push_cast
  let z := b.toFun u (fun _ => ambFrame u (I k))
  let y := a.toFun u (fun l => ambFrame u (I (k.succAbove l)))
  change (-1 : 𝕜) ^ (k : ℕ) *
    ((RCLike.re z : 𝕜) * y + (RCLike.im z : 𝕜) * (RCLike.I * y)) =
      (-1 : 𝕜) ^ (k : ℕ) * z * y
  calc
    _ = (-1 : 𝕜) ^ (k : ℕ) * ((RCLike.re z : 𝕜) + RCLike.im z * RCLike.I) * y :=
      by ring
    _ = _ := by rw [RCLike.re_add_im]
 
/-- Multiplication of a smooth form by a smooth zero-form. -/
noncomputable def scalarProduct (a : Smooth 𝕜 ι n p) (g : Smooth 𝕜 ι n 0) :
    Smooth 𝕜 ι n p where
  toFun u := (g.toFun u 0) • a.toFun u
  smooth := by
    have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => g.toFun u 0) :=
      (constOfIsEmptyLIE ℝ (ι → Amb n) 𝕜 (Fin 0)).symm.toLinearIsometry
        |>.toContinuousLinearMap.contDiff.comp g.smooth
    exact hg.smul a.smooth

theorem scalarProduct_coeff (a : Smooth 𝕜 ι n p) (g : Smooth 𝕜 ι n 0)
    (I : Idx ι n p) (u : ι → Amb n) :
    (scalarProduct a g).coeff I u = g.coeff default u * a.coeff I u := by
  simp only [scalarProduct, Smooth.coeff, coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 2
  funext k
  exact Fin.elim0 k

theorem pull_zero_coeff (s : κ → ι) (hs : Function.Injective s) (g : Smooth 𝕜 κ n 0)
    (u : ι → Amb n) :
    (pull s g).coeff default u = g.coeff default (u ∘ s) := by
  rw [pull_coeff s hs, Subsingleton.elim (default : Idx ι n 0) (slotMap s default),
    extendSlots_apply hs]

end SigmaModel.FormCalc.TwoRotations
