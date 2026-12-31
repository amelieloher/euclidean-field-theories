module

public import Phi44.Proofs.S12.OneLink.Conditional
public import Phi44.Proofs.S12.OneLink.Param
public import Phi44.Defs.S12.Links

/-!
# The equations of a link and of its derivatives (paper lines 3903–3912)

The columns `𝒥(·, y) = ℋ⁻¹T*e_y` of the link satisfy, at every field,
`ℋ𝒥 = T*e_y` (`oneLink_column_eq`, the definition of `IsLink`);
differentiating in a fine direction `x` gives `ℋ ∂_x𝒥 = -∂³H[x, ·, 𝒥]` (`oneLink_phi_eq`), and in a coarse direction `y'` gives
`ℋ ∂_{φ'(y')}𝒥 = ∑_{x'} T*(x', y') ∂_{φ(x')}𝒥` (`oneLink_coarse_eq`).
-/

open Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

section Column

variable {b N' : ℕ} [NeZero b] [NeZero N']
variable {V : TorusField (b * N') → ℝ}
  {Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ}

/-- The column `y` of the link, as a function of the pair `(φ', φ)` and of the row `u`. -/
@[expose] public def oneLinkCol (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
    (y : TorusSite N') (u : TorusSite (b * N')) : TorusField N' × TorusField (b * N') → ℝ :=
  fun q => Jl q.1 q.2 u y

public theorem oneLink_column_eq (hV : ContDiff ℝ ∞ V) (hG : ∀ u y, ContDiff ℝ ∞ (oneLinkCol Jl y u))
    (hJ : IsLink b V Jl) (y : TorusSite N') (p : TorusField N' × TorusField (b * N')) (u : TorusSite (b * N')) :
    ∑ z, (oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir z) p * oneLinkDir (oneLinkCol Jl y u) (oneLinkFieldDir z) p
        - oneLinkDir (oneLinkDir (oneLinkCol Jl y u) (oneLinkFieldDir z)) (oneLinkFieldDir z) p)
      + ∑ z, oneLinkDir (oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir z)) (oneLinkFieldDir u) p *
        oneLinkCol Jl y z p = (blockAvg b N')ᵀ u y := by
  obtain ⟨s, φ⟩ := p
  have h := hsOperator_one_slice (oneLinkPot_contDiff hV (blockAvg b N')) (G := fun u => oneLinkCol Jl y u)
    (fun u => hG u y) s φ (fun _ => u)
  have e := (hJ s).equation y φ (fun _ => u)
  exact h.symm.trans e


theorem oneLink_derivEntry_three {V : TorusField (b * N') → ℝ} (hV : ContDiff ℝ ∞ V) (x u z : TorusSite (b * N'))
    (φ : TorusField (b * N')) :
    oneLinkDir (oneLinkDir (oneLinkDir V (Pi.single z 1)) (Pi.single u 1)) (Pi.single x 1) φ =
      derivEntry 3 V φ ![x, u, z] := by
  rw [← oneLinkDir_three_eq hV]
  simp only [derivEntry]
  congr 1
  funext i; fin_cases i <;> rfl

/-- **The equation of `∂_x𝒥`** (paper lines 3908–3910): `ℋ ∂_x𝒥(·, y) = -∂³H[x, ·, 𝒥(·, y)]`, with `ℋ` on tensors with two
indices (the first is the derivative). -/
public theorem oneLink_phi_eq (hV : ContDiff ℝ ∞ V) (hG : ∀ u y, ContDiff ℝ ∞ (oneLinkCol Jl y u))
    (hJ : IsLink b V Jl) (y : TorusSite N') (φ' : TorusField N') (φ : TorusField (b * N'))
    (I : Fin 2 → TorusSite (b * N')) :
    hsOperator (conditionalPotential b V φ')
      (fun ψ (J : Fin 2 → TorusSite (b * N')) => sitePartial (J 0) (fun χ => Jl φ' χ (J 1) y) ψ) φ I =
      -∑ z, derivEntry 3 V φ ![I 0, I 1, z] * Jl φ' φ z y := by
  have hW := oneLinkPot_contDiff hV (blockAvg b N')
  have hG'' (x u : TorusSite (b * N')) :
      ContDiff ℝ ∞ (oneLinkDir (oneLinkCol Jl y u) (oneLinkFieldDir x)) := oneLinkDir_contDiff (hG u y) _
  have hU : (fun ψ (J : Fin 2 → TorusSite (b * N')) => sitePartial (J 0) (fun χ => Jl φ' χ (J 1) y) ψ) =
      fun ψ J => oneLinkDir (oneLinkCol Jl y (J 1)) (oneLinkFieldDir (J 0)) (φ', ψ) := by
    funext ψ J
    exact sitePartial_slice (F := oneLinkCol Jl y (J 1)) ((hG _ y).differentiable (by simp)) φ' (J 0) ψ
  rw [hU, oneLink_cond_eq_pot]
  have h2 := hsOperator_two_slice hW (G := fun x u => oneLinkDir (oneLinkCol Jl y u) (oneLinkFieldDir x)) hG'' φ' φ I
  have h3 := oneLink_diff_equation (oneLinkFieldDir (X := TorusSite (b * N')) (Y := TorusSite N'))
    (oneLinkPot V (blockAvg b N')) (fun z => oneLinkCol Jl y z) (fun u => (blockAvg b N')ᵀ u y) hW
    (fun z => hG z y) (fun p u => oneLink_column_eq hV hG hJ y p u) (oneLinkFieldDir (I 0)) (φ', φ) (I 1)
  have e3 (z : TorusSite (b * N')) :
      oneLinkDir (oneLinkDir (oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir z)) (oneLinkFieldDir (I 1)))
        (oneLinkFieldDir (I 0)) (φ', φ) = derivEntry 3 V φ ![I 0, I 1, z] := by
    rw [oneLinkPot_dir3 hV]
    exact oneLink_derivEntry_three hV _ _ _ _
  change _ = _ at h2
  have hc (z : TorusSite (b * N')) : oneLinkCol Jl y z (φ', φ) = Jl φ' φ z y := rfl
  simp only [e3, hc] at h3
  linarith


/-- **The equation of `∂_{φ'(y')}𝒥`** (paper line 3912): `ℋ ∂_{φ'(y')}𝒥(·, y) = ∑_{x'} T*(x', y') ∂_{φ(x')}𝒥(·, y)`. -/
public theorem oneLink_coarse_eq (hV : ContDiff ℝ ∞ V) (hG : ∀ u y, ContDiff ℝ ∞ (oneLinkCol Jl y u))
    (hJ : IsLink b V Jl) (y y' : TorusSite N') (φ' : TorusField N') (φ : TorusField (b * N'))
    (I : Fin 1 → TorusSite (b * N')) :
    hsOperator (conditionalPotential b V φ')
      (fun ψ (J : Fin 1 → TorusSite (b * N')) => sitePartial y' (fun ψ' => Jl ψ' ψ (J 0) y) φ') φ I =
      ∑ z, blockAvg b N' y' z * sitePartial z (fun χ => Jl φ' χ (I 0) y) φ := by
  classical
  have hW := oneLinkPot_contDiff hV (blockAvg b N')
  have hG' (u : TorusSite (b * N')) :
      ContDiff ℝ ∞ (oneLinkDir (oneLinkCol Jl y u) (oneLinkCoarseDir y')) := oneLinkDir_contDiff (hG u y) _
  have hU : (fun ψ (J : Fin 1 → TorusSite (b * N')) => sitePartial y' (fun ψ' => Jl ψ' ψ (J 0) y) φ') =
      fun ψ J => oneLinkDir (oneLinkCol Jl y (J 0)) (oneLinkCoarseDir y') (φ', ψ) := by
    funext ψ J
    exact sitePartial_slice_coarse (F := oneLinkCol Jl y (J 0)) ((hG _ y).differentiable (by simp)) ψ y' φ'
  rw [hU, oneLink_cond_eq_pot]
  have h2 := hsOperator_one_slice hW (G := fun u => oneLinkDir (oneLinkCol Jl y u) (oneLinkCoarseDir y')) hG' φ' φ I
  have h3 := oneLink_diff_equation (oneLinkFieldDir (X := TorusSite (b * N')) (Y := TorusSite N'))
    (oneLinkPot V (blockAvg b N')) (fun z => oneLinkCol Jl y z) (fun u => (blockAvg b N')ᵀ u y) hW
    (fun z => hG z y) (fun p u => oneLink_column_eq hV hG hJ y p u) (oneLinkCoarseDir y') (φ', φ) (I 0)
  have e2 (z : TorusSite (b * N')) :
      oneLinkDir (oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir z)) (oneLinkCoarseDir y') (φ', φ) =
        -blockAvg b N' y' z := by
    rw [oneLinkPot_dir2 hV]
    simp only [oneLinkFieldDir, oneLinkCoarseDir, Matrix.mulVec_zero, Pi.zero_apply, zero_sub, sub_zero,
      Matrix.mulVec_single_one]
    have h0 : oneLinkDir (oneLinkDir V (Pi.single z 1)) 0 φ = 0 := by simp [oneLinkDir]
    rw [h0, zero_add]
    simp [Pi.single_apply]
  have e3 (z : TorusSite (b * N')) :
      oneLinkDir (oneLinkDir (oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir z)) (oneLinkFieldDir (I 0)))
        (oneLinkCoarseDir y') (φ', φ) = 0 := by
    rw [oneLinkPot_dir3 hV]
    simp [oneLinkCoarseDir, oneLinkDir]
  have hc (z : TorusSite (b * N')) : oneLinkCol Jl y z (φ', φ) = Jl φ' φ z y := rfl
  have hs (z : TorusSite (b * N')) :
      oneLinkDir (oneLinkCol Jl y (I 0)) (oneLinkFieldDir z) (φ', φ) =
        sitePartial z (fun χ => Jl φ' χ (I 0) y) φ :=
    (sitePartial_slice (F := oneLinkCol Jl y (I 0)) ((hG _ y).differentiable (by simp)) φ' z φ).symm
  simp only [e2, e3, hc, hs, zero_mul, Finset.sum_const_zero, sub_zero, neg_mul, Finset.sum_neg_distrib, neg_neg] at h3
  change _ = _ at h2
  rw [h2]
  linarith


/-- **The equation of the error `𝒥 - 𝒥_ref`** (paper lines 3898–3902): if `(C⁻¹ + T*T) 𝒥_ref = T*`, then
`ℋ(𝒥(·, y) - 𝒥_ref(·, y)) = -(H'' - C⁻¹) 𝒥_ref(·, y)`. -/
public theorem oneLink_error_eq (hV : ContDiff ℝ ∞ V) (hJ : IsLink b V Jl)
    (Cinv : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
    (Jr : Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
    (href : ∀ u y, ∑ z, (Cinv u z + ((blockAvg b N')ᵀ * blockAvg b N') u z) * Jr z y = (blockAvg b N')ᵀ u y)
    (y : TorusSite N') (φ' : TorusField N') (φ : TorusField (b * N')) (I : Fin 1 → TorusSite (b * N')) :
    hsOperator (conditionalPotential b V φ') (fun ψ (J : Fin 1 → TorusSite (b * N')) => Jl φ' ψ (J 0) y - Jr (J 0) y) φ I =
      ∑ x, (Cinv (I 0) x - hessian V φ (I 0) x) * Jr x y := by
  have e := (hJ φ').equation y φ I
  simp only [hsOperator, Fin.sum_univ_one, Function.update_self, oneLink_sitePartial_sub_const,
    oneLink_hessian_cond hV] at e ⊢
  have h := href (I 0) y
  have k : ∑ x, (hessian V φ (I 0) x + ((blockAvg b N')ᵀ * blockAvg b N') (I 0) x) * (Jl φ' φ x y - Jr x y) =
      ∑ x, (hessian V φ (I 0) x + ((blockAvg b N')ᵀ * blockAvg b N') (I 0) x) * Jl φ' φ x y -
      ∑ x, (hessian V φ (I 0) x + ((blockAvg b N')ᵀ * blockAvg b N') (I 0) x) * Jr x y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have k2 : ∑ x, (Cinv (I 0) x - hessian V φ (I 0) x) * Jr x y =
      ∑ x, (Cinv (I 0) x + ((blockAvg b N')ᵀ * blockAvg b N') (I 0) x) * Jr x y -
      ∑ x, (hessian V φ (I 0) x + ((blockAvg b N')ᵀ * blockAvg b N') (I 0) x) * Jr x y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [k, k2]
  linarith

end Column

end Phi44.Proofs
