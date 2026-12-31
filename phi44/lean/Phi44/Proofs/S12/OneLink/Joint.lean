module

public import Phi44.Proofs.S12.OneLink.Dir
public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The operator `ℋ` on a family of functions of the pair (coarse field, fine field)

The link `𝒥_j(φ', φ)` is a function of both fields. A direction of the product space is either a unit field `e_z` of the fine
field or a unit field of the coarse field. The Helffer–Sjöstrand operator at the coarse field `s` acts on the slice
`ψ ↦ F(s, ψ)`; this file rewrites it with the directional derivatives of `F` on the product space, which is what the
differentiated equation (`oneLink_diff_equation`) is about.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

section Joint

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-- The unit field `e_z` of the fine field, as a direction of the pair. -/
@[expose] public def oneLinkFieldDir (z : X) : (Y → ℝ) × (X → ℝ) := (0, Pi.single z 1)

/-- The unit field `e_y` of the coarse field, as a direction of the pair. -/
@[expose] public def oneLinkCoarseDir [DecidableEq Y] (y : Y) : (Y → ℝ) × (X → ℝ) := (Pi.single y 1, 0)

public theorem sitePartial_slice {F : (Y → ℝ) × (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (s : Y → ℝ) (z : X)
    (φ : X → ℝ) :
    sitePartial z (fun ψ => F (s, ψ)) φ = oneLinkDir F (oneLinkFieldDir z) (s, φ) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) s φ).prodMk (hasFDerivAt_id (𝕜 := ℝ) φ)
  have h2 := (hF (s, φ)).hasFDerivAt.comp φ h
  unfold sitePartial oneLinkDir
  have h3 : fderiv ℝ (fun ψ : X → ℝ => F (s, ψ)) φ = _ := h2.fderiv
  rw [h3]
  simp [oneLinkFieldDir]

omit [DecidableEq X] in
public theorem sitePartial_slice_coarse [DecidableEq Y] {F : (Y → ℝ) × (X → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (φ : X → ℝ) (y : Y) (s : Y → ℝ) :
    sitePartial y (fun ψ' => F (ψ', φ)) s = oneLinkDir F (oneLinkCoarseDir y) (s, φ) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) φ s)
  have h2 := (hF (s, φ)).hasFDerivAt.comp s h
  unfold sitePartial oneLinkDir
  have h3 : fderiv ℝ (fun ψ' : Y → ℝ => F (ψ', φ)) s = _ := h2.fderiv
  rw [h3]
  simp [oneLinkCoarseDir]

public theorem sitePartial_slice_fun {F : (Y → ℝ) × (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (s : Y → ℝ) (z : X) :
    sitePartial z (fun ψ => F (s, ψ)) = fun ψ => oneLinkDir F (oneLinkFieldDir z) (s, ψ) :=
  funext fun φ => sitePartial_slice hF s z φ


public theorem hsOperator_one_slice {𝒲 : (Y → ℝ) × (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ 𝒲)
    {G : X → (Y → ℝ) × (X → ℝ) → ℝ} (hG : ∀ u, ContDiff ℝ ∞ (G u)) (s : Y → ℝ) (φ : X → ℝ) (I : Fin 1 → X) :
    hsOperator (fun ψ => 𝒲 (s, ψ)) (fun ψ J => G (J 0) (s, ψ)) φ I =
      ∑ z, (oneLinkDir 𝒲 (oneLinkFieldDir z) (s, φ) * oneLinkDir (G (I 0)) (oneLinkFieldDir z) (s, φ)
        - oneLinkDir (oneLinkDir (G (I 0)) (oneLinkFieldDir z)) (oneLinkFieldDir z) (s, φ))
      + ∑ z, oneLinkDir (oneLinkDir 𝒲 (oneLinkFieldDir z)) (oneLinkFieldDir (I 0)) (s, φ) * G z (s, φ) := by
  have dW : Differentiable ℝ 𝒲 := hW.differentiable (by simp)
  have dA (z : X) : Differentiable ℝ (oneLinkDir 𝒲 (oneLinkFieldDir z)) :=
    (oneLinkDir_contDiff hW _).differentiable (by simp)
  have dB (u z : X) : Differentiable ℝ (oneLinkDir (G u) (oneLinkFieldDir z)) :=
    (oneLinkDir_contDiff (hG u) _).differentiable (by simp)
  have dG (u : X) : Differentiable ℝ (G u) := (hG u).differentiable (by simp)
  unfold hsOperator
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [sitePartial_slice dW, sitePartial_slice (dG _), sitePartial_slice_fun (dG _),
      sitePartial_slice (dB _ _)]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sitePartial_slice_fun dW, sitePartial_slice (dA _)]
    simp

public theorem hsOperator_two_slice {𝒲 : (Y → ℝ) × (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ 𝒲)
    {G : X → X → (Y → ℝ) × (X → ℝ) → ℝ} (hG : ∀ u v, ContDiff ℝ ∞ (G u v)) (s : Y → ℝ) (φ : X → ℝ)
    (I : Fin 2 → X) :
    hsOperator (fun ψ => 𝒲 (s, ψ)) (fun ψ J => G (J 0) (J 1) (s, ψ)) φ I =
      ∑ z, (oneLinkDir 𝒲 (oneLinkFieldDir z) (s, φ) * oneLinkDir (G (I 0) (I 1)) (oneLinkFieldDir z) (s, φ)
        - oneLinkDir (oneLinkDir (G (I 0) (I 1)) (oneLinkFieldDir z)) (oneLinkFieldDir z) (s, φ))
      + ∑ z, oneLinkDir (oneLinkDir 𝒲 (oneLinkFieldDir z)) (oneLinkFieldDir (I 0)) (s, φ) * G z (I 1) (s, φ)
      + ∑ z, oneLinkDir (oneLinkDir 𝒲 (oneLinkFieldDir z)) (oneLinkFieldDir (I 1)) (s, φ) * G (I 0) z (s, φ) := by
  have dW : Differentiable ℝ 𝒲 := hW.differentiable (by simp)
  have dA (z : X) : Differentiable ℝ (oneLinkDir 𝒲 (oneLinkFieldDir z)) :=
    (oneLinkDir_contDiff hW _).differentiable (by simp)
  have dB (u v z : X) : Differentiable ℝ (oneLinkDir (G u v) (oneLinkFieldDir z)) :=
    (oneLinkDir_contDiff (hG u v) _).differentiable (by simp)
  have dG (u v : X) : Differentiable ℝ (G u v) := (hG u v).differentiable (by simp)
  have h1 : ∑ z, (sitePartial z (fun ψ => 𝒲 (s, ψ)) φ * sitePartial z (fun ψ => G (I 0) (I 1) (s, ψ)) φ
      - sitePartial z (sitePartial z fun ψ => G (I 0) (I 1) (s, ψ)) φ) =
      ∑ z, (oneLinkDir 𝒲 (oneLinkFieldDir z) (s, φ) * oneLinkDir (G (I 0) (I 1)) (oneLinkFieldDir z) (s, φ)
        - oneLinkDir (oneLinkDir (G (I 0) (I 1)) (oneLinkFieldDir z)) (oneLinkFieldDir z) (s, φ)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sitePartial_slice dW, sitePartial_slice (dG _ _), sitePartial_slice_fun (dG _ _),
      sitePartial_slice (dB _ _ _)]
  have h2 : ∑ j : Fin 2, ∑ x, sitePartial (I j) (sitePartial x fun ψ => 𝒲 (s, ψ)) φ *
        (fun ψ (J : Fin 2 → X) => G (J 0) (J 1) (s, ψ)) φ (Function.update I j x) =
      ∑ z, oneLinkDir (oneLinkDir 𝒲 (oneLinkFieldDir z)) (oneLinkFieldDir (I 0)) (s, φ) * G z (I 1) (s, φ)
      + ∑ z, oneLinkDir (oneLinkDir 𝒲 (oneLinkFieldDir z)) (oneLinkFieldDir (I 1)) (s, φ) * G (I 0) z (s, φ) := by
    rw [Fin.sum_univ_two]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [sitePartial_slice_fun dW, sitePartial_slice (dA _)]
      simp
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [sitePartial_slice_fun dW, sitePartial_slice (dA _)]
      simp
  unfold hsOperator
  rw [h1, h2]
  ring

end Joint

end Phi44.Proofs
