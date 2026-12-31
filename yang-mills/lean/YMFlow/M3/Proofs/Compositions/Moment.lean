module

public import YMFlow.M3.Proofs.Compositions.Lead0
public import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.SUChart.SUChart05
import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08

/-!
# l.compositions, helper: the moments of `J` at `t = 0`

From `MapsAtZero` (the action on the constant or affine fields at `t = 0`), the identities of the colour components:
`Σ_{s'} Σ_γ J⁰(s,s')_{δγ} |s'| (φ_{i'γ} + Σ_l x'_l ψ_{l,i'γ}) = ρ |s| (φ_{iδ} + Σ_l x_l ψ_{l,iδ})` (`i`, `i'` the
directions, `x`, `x'` the positions; `ρ = 0` if `J` annihilates the affine fields, `ρ = 1` if it reproduces them).
Also `Ĵ_0 = J⁰`, `A_0 = 1`, and the derivative bounds of `|s'|g` and `ℓ_{e_l} g`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ} {S S' : Type}

/-- The vector with the components `φ`. -/
def vecOf (φ : LieIdx N → ℝ) : Lie N := ∑ γ, φ γ • lieBasis N γ

theorem inner_vecOf (φ : LieIdx N → ℝ) (δ : LieIdx N) : inner ℝ (lieBasis N δ) (vecOf φ) = φ δ :=
  (lieBasis N).orthonormal.inner_right_fintype φ δ

/-- **The moment identity** from `MapsAtZero`. -/
theorem moment (J : TKer N S S') {f : S' → Lie N} {g : S → Lie N} (hM : J.MapsAtZero f g) (s : S)
    (δ : LieIdx N) :
    Summable (fun p => ∑ γ, J 0 s p δ γ * inner ℝ (lieBasis N γ) (f p)) ∧
      ∑' p, ∑ γ, J 0 s p δ γ * inner ℝ (lieBasis N γ) (f p) = inner ℝ (lieBasis N δ) (g s) := by
  have hs : Summable (fun p => matAct (J 0 s p) (f p)) := (hM s).1.of_norm
  have e : (fun p => ∑ γ, J 0 s p δ γ * inner ℝ (lieBasis N γ) (f p)) =
      fun p => innerSL ℝ (lieBasis N δ) (matAct (J 0 s p) (f p)) := by
    funext p
    rw [innerSL_apply_apply, Lib.Misc.inner_matAct]
  rw [e]
  refine ⟨hs.mapL _, ?_⟩
  rw [← ContinuousLinearMap.map_tsum _ hs, innerSL_apply_apply]
  have h2 := (hM s).2
  simp only [TKer.apply] at h2
  rw [h2]

variable {b : ℕ} {κ κ₀ : JSpace}

theorem inner_jAffine (φ : Option Dir → LieIdx N → ℝ) (ψ : Dir → Option Dir → LieIdx N → ℝ) (p : κ₀.Ty)
    (γ : LieIdx N) :
    inner ℝ (lieBasis N γ) (Compositions.jAffine b κ₀ (fun o => vecOf (φ o)) (fun l o => vecOf (ψ l o)) p) =
      κ₀.len b p * (φ (κ₀.dir p) γ + ∑ l, (κ₀.sites b).pos p l * ψ l (κ₀.dir p) γ) := by
  simp only [Compositions.jAffine, real_inner_smul_right, inner_add_right, inner_sum, inner_vecOf]

/-- `J` annihilates the constants: the moments of order `0`. -/
def ConstMom (b : ℕ) (J : TKer N κ.Ty κ₀.Ty) : Prop :=
  ∀ (φ : Option Dir → LieIdx N → ℝ) (s : κ.Ty) (δ : LieIdx N),
    Summable (fun p => ∑ γ, J 0 s p δ γ * (κ₀.len b p * φ (κ₀.dir p) γ)) ∧
      ∑' p, ∑ γ, J 0 s p δ γ * (κ₀.len b p * φ (κ₀.dir p) γ) = 0

/-- `J` maps the affine fields to `ρ` times themselves. -/
def AffMom (b : ℕ) (J : TKer N κ.Ty κ₀.Ty) (ρ : ℝ) : Prop :=
  ∀ (φ : Option Dir → LieIdx N → ℝ) (ψ : Dir → Option Dir → LieIdx N → ℝ) (s : κ.Ty) (δ : LieIdx N),
    Summable (fun p => ∑ γ, J 0 s p δ γ *
      (κ₀.len b p * (φ (κ₀.dir p) γ + ∑ l, (κ₀.sites b).pos p l * ψ l (κ₀.dir p) γ))) ∧
    ∑' p, ∑ γ, J 0 s p δ γ * (κ₀.len b p * (φ (κ₀.dir p) γ + ∑ l, (κ₀.sites b).pos p l * ψ l (κ₀.dir p) γ)) =
      ρ * (κ.len b s * (φ (κ.dir s) δ + ∑ l, (κ.sites b).pos s l * ψ l (κ.dir s) δ))

theorem constMom_of (J : TKer N κ.Ty κ₀.Ty)
    (h : ∀ c, J.MapsAtZero (Compositions.jAffine b κ₀ c 0) 0) : ConstMom b J := by
  intro φ s δ
  have e : Compositions.jAffine b κ₀ (fun o => vecOf (φ o)) 0 =
      Compositions.jAffine b κ₀ (fun o => vecOf (φ o)) (fun l o => vecOf ((0 : Dir → Option Dir → LieIdx N → ℝ) l o)) := by
    funext p
    simp [Compositions.jAffine, vecOf]
  have hm := moment J (h (fun o => vecOf (φ o))) s δ
  rw [e] at hm
  simp only [inner_jAffine, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, inner_zero_right] at hm
  exact hm

theorem affMom_zero (J : TKer N κ.Ty κ₀.Ty)
    (h : ∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) 0) : AffMom b J 0 := by
  intro φ ψ s δ
  have hm := moment J (h (fun o => vecOf (φ o)) (fun l o => vecOf (ψ l o))) s δ
  simp only [inner_jAffine, Pi.zero_apply, inner_zero_right] at hm
  rw [zero_mul]
  exact hm

theorem affMom_one (J : TKer N κ.Ty κ₀.Ty)
    (h : ∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) (Compositions.jAffine b κ c d)) : AffMom b J 1 := by
  intro φ ψ s δ
  have hm := moment J (h (fun o => vecOf (φ o)) (fun l o => vecOf (ψ l o))) s δ
  simp only [inner_jAffine] at hm
  rw [one_mul]
  exact hm

/-! ## `Ĵ_0 = J⁰` and `A_0 = 1` -/

theorem fc_zero (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S') :
    Lib.Taylor.fc X dS dS' K 0 s s' = K 0 s s' := by
  simp only [Lib.Taylor.fc]
  rw [Lib.Taylor.tcM_zero]
  simp only [TKer.frame]
  rw [Lib.SUChart.Upsilon_eq, mul_zero, Lib.SUChart.ex_zero, Matrix.one_mul]
  simp [TKer.eval, Fin.sum_univ_three]

theorem Am_zero (X : Lie N) : Lib.Misc.Am X 0 = 1 := by
  simp only [Lib.Misc.Am]
  rw [Lib.Taylor.tcM_zero, Lib.SUChart.ex_zero]

end YMFlow.M3.Proofs.Compositions
