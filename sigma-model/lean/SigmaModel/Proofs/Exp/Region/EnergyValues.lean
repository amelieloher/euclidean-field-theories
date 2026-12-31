module

public import SigmaModel.Proofs.Exp.Region.EnergyMore

/-!
# Local energy values for RegionFree (L1437, L1450, L1501)

The six energy contributions retain exactly the same values on both regions.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')
  (clip : Bool) (A : G' → Option Lattice)

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "D₁" => X.energyIn B clip q V (X.chosen A q)
local notation "D₂" => X.energyIn S clip q' V (X.chosen A q')

/-- Two energy data with the same values at a fine edge have the same `F` there. -/
private theorem F_of_values {𝔅 𝔅' 𝔜 ℌ 𝔅₁ 𝔅₁' 𝔜₁ ℌ₁ : Type} [Fintype 𝔅] [Fintype 𝔅'] [Fintype 𝔜]
    [Fintype 𝔅₁] [Fintype 𝔅₁'] [Fintype 𝔜₁]
    (D : EnergyData 𝔅 𝔅' 𝔜 ℌ n) (E : EnergyData 𝔅₁ 𝔅₁' 𝔜₁ ℌ₁ n) (e : 𝔅) (f : 𝔅₁)
    (hc : D.c₀ = E.c₀) (hd : D.d = E.d) (hu : D.u = E.u) (hg : D.grad e = E.grad f)
    (hm : D.mask e = E.mask f) (hx : ∀ i, D.X (i,e) = E.X (i,f))
    (hz : ∀ i, D.zw (.inl (i,e)) = E.zw (.inl (i,f))) : D.F e = E.F f := by
  simp only [EnergyData.F,hc,hd,hu,hg,hm,hx,hz]

/-- Two energy data with the same values at a coarse edge have the same `C` there. -/
private theorem C_of_values {𝔅 𝔅' 𝔜 ℌ 𝔅₁ 𝔅₁' 𝔜₁ ℌ₁ : Type}
    (D : EnergyData 𝔅 𝔅' 𝔜 ℌ n) (E : EnergyData 𝔅₁ 𝔅₁' 𝔜₁ ℌ₁ n) (e : 𝔅') (f : 𝔅₁')
    (hc : D.c₀ = E.c₀) (hd : D.d = E.d) (hu : D.u' = E.u') (hl : D.clip = E.clip)
    (hg : D.grad' e = E.grad' f) : D.C e = E.C f := by
  unfold EnergyData.C EnergyData.Long
  rw [hc,hd,hu,hl,hg]

/-! The fields of the energy data, each read on one side only: the kernel then never compares the
data of the two regions. -/

private theorem c₀_val (R : Finset G') (p : Config G n) (m : G' → Amb n) :
    (X.energyIn R clip p V m).c₀ = X.S.c₀ := rfl
private theorem d_val (R : Finset G') (p : Config G n) (m : G' → Amb n) :
    (X.energyIn R clip p V m).d = X.S.dStar := rfl
private theorem u_val (R : Finset G') (p : Config G n) (m : G' → Amb n) :
    (X.energyIn R clip p V m).u = X.u := rfl
private theorem u'_val (R : Finset G') (p : Config G n) (m : G' → Amb n) :
    (X.energyIn R clip p V m).u' = X.u' := rfl
private theorem clip_val (R : Finset G') (p : Config G n) (m : G' → Amb n) :
    (X.energyIn R clip p V m).clip = clip := rfl
private theorem grad'_val (R : Finset G') (p : Config G n) (m : G' → Amb n) (f : X.T'.bondsIn R) :
    (X.energyIn R clip p V m).grad' f = X.T'.diff V f := rfl

include h

theorem F_eq {a : Lattice} (ha : Core X C a) {e : EdgeOf G}
    (he : Close X.T a (X.T.bondPlace e) (X.M / 16 : ℝ))
    (hb : e ∈ X.edges B) (hs : e ∈ X.edges S)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    (D₁).F ⟨e,hb⟩ = (D₂).F ⟨e,hs⟩ := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hd : (D₁).grad ⟨e,hb⟩ = (D₂).grad ⟨e,hs⟩ :=
    h.diff_eq (h.edge_read ha (he.mono (by linarith)))
  have hm : (D₁).mask ⟨e,hb⟩ = (D₂).mask ⟨e,hs⟩ :=
    h.mask_eq ha (he.mono (by linarith)) hu hR hradius
  have hx (i : Fin 2) : (D₁).X (i,⟨e,hb⟩) = (D₂).X (i,⟨e,hs⟩) :=
    h.fine_energy_row clip A ha (he.mono (by linarith)) i hb hs
  have hz (i : Fin 2) : (D₁).zw (.inl (i,⟨e,hb⟩)) = (D₂).zw (.inl (i,⟨e,hs⟩)) :=
    h.zw_eq clip A ha (r := .inl (i,e)) he _ _ rfl rfl
  exact F_of_values _ _ _ _ ((c₀_val ..).trans (c₀_val ..).symm) ((d_val ..).trans (d_val ..).symm)
    ((u_val ..).trans (u_val ..).symm) hd hm hx hz

theorem B_eq {a : Lattice} (ha : Core X C a) {Y : G'}
    (hY : Close X.T a (X.g.blockPlace (X.T'.lift Y)) (X.M / 16 : ℝ))
    (hb : Y ∈ B) (hs : Y ∈ S) (hA : ∀ k, A Y = some k → k ∈ X.g.block) :
    (D₁).B ⟨Y,hb⟩ = (D₂).B ⟨Y,hs⟩ := by
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  unfold EnergyData.B
  rw [h.obs_eq clip A (h.block_near ha (hY.mono (by linarith))) hA hb hs,
    h.zw_eq clip A ha (r := .inr Y) hY (.inr ⟨Y,hb⟩) (.inr ⟨Y,hs⟩) rfl rfl]

omit h in
theorem C_eq {e : EdgeOf G'} (hb : e ∈ X.T'.bondsIn B) (hs : e ∈ X.T'.bondsIn S) :
    (D₁).C ⟨e,hb⟩ = (D₂).C ⟨e,hs⟩ := by
  exact C_of_values _ _ _ _ ((c₀_val ..).trans (c₀_val ..).symm) ((d_val ..).trans (d_val ..).symm)
    ((u'_val ..).trans (u'_val ..).symm) ((clip_val ..).trans (clip_val ..).symm)
    (by rw [grad'_val,grad'_val])

theorem N_eq {a : Lattice} (ha : Core X C a) {r : RowOf G' ⊕ G'}
    (hr : Close X.T a (nPos X r) (X.M / 16 : ℝ))
    (rB : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B)
    (rS : (Fin 2 × X.T'.bondsIn S) ⊕ X.T'.plaquettesIn S)
    (hB : Sum.map (Prod.map id Subtype.val) Subtype.val rB = r)
    (hS : Sum.map (Prod.map id Subtype.val) Subtype.val rS = r) :
    (D₁).N rB = (D₂).N rS := by
  unfold EnergyData.N
  rw [h.nzeta_eq clip A ha hr rB rS hB hS]

theorem U_eq {a : Lattice} (ha : Core X C a) {e : EdgeOf G'}
    (he : Close X.T a (coarsePos X e) (X.M / 32 : ℝ))
    (hb : e ∈ X.T'.bondsIn B) (hs : e ∈ X.T'.bondsIn S)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) :
    (D₁).U ⟨e,hb⟩ = (D₂).U ⟨e,hs⟩ := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro i _
  rw [h.zeta_eq clip A ha (he.mono (by linarith)) i hb hs,
    h.coarse_energy_row clip A ha (he.mono (by linarith)) i hb hs]
  have h₁ : (∑ ρ : Fin 2 × X.edges B, X.ker.isoM (.inl (ρ.1,ρ.2.val)) (i,e) • (D₁).X ρ) =
      ∑ ρ : Fin 2 × X.edges S, X.ker.isoM (.inl (ρ.1,ρ.2.val)) (i,e) • (D₂).X ρ := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    exact h.adjM_fine_eq ha he i j (fun f => (D₁).X (j,f)) (fun f => (D₂).X (j,f))
      (fun f hf => h.fine_energy_row clip A ha (hf.mono (by linarith)) j _ _)
  have h₂ := h.adjM_block_eq ha he i (D₁).obs (D₂).obs
    (fun Y hY => h.obs_eq clip A (h.block_near ha (hY.mono (by linarith))) (hA Y) _ _)
  exact congrArg (fun z : Amb n => inner ℝ ((D₂).ζ (i,⟨e,hs⟩)) (z - (D₂).X' (i,⟨e,hs⟩)))
    (congrArg₂ (· + ·) h₁ h₂)

private theorem adjM_zw_eq {a : Lattice} (ha : Core X C a) {e : EdgeOf G'}
    (he : Close X.T a (coarsePos X e) (X.M / 32 : ℝ)) (i : Fin 2) :
    (∑ ρ : (Fin 2 × X.edges B) ⊕ B, X.ker.isoM
        (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (i,e) • (D₁).zw ρ) =
      ∑ ρ : (Fin 2 × X.edges S) ⊕ S, X.ker.isoM
        (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (i,e) • (D₂).zw ρ := by
  classical
  have h₁ : (∑ ρ : Fin 2 × X.edges B, X.ker.isoM (.inl (ρ.1,ρ.2.val)) (i,e) • (D₁).zw (.inl ρ)) =
      ∑ ρ : Fin 2 × X.edges S, X.ker.isoM (.inl (ρ.1,ρ.2.val)) (i,e) • (D₂).zw (.inl ρ) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    exact h.adjM_fine_eq ha he i j (fun f => (D₁).zw (.inl (j,f))) (fun f => (D₂).zw (.inl (j,f)))
      (fun f hf => h.zw_eq clip A ha (r := .inl (j,f.val)) hf
        (.inl (j,⟨f.val,edges_mono X h.region f.property⟩)) (.inl (j,f)) rfl rfl)
  have h₂ := h.adjM_block_eq ha he i (fun Y => (D₁).zw (.inr Y)) (fun Y => (D₂).zw (.inr Y))
    (fun Y hY => h.zw_eq clip A ha (r := .inr Y.val) hY
      (.inr ⟨Y.val,h.region Y.property⟩) (.inr Y) rfl rfl)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) h₁ h₂

theorem Z_eq {a : Lattice} (ha : Core X C a) {e : EdgeOf G'}
    (he : Close X.T a (coarsePos X e) (X.M / 32 : ℝ))
    (hb : e ∈ X.T'.bondsIn B) (hs : e ∈ X.T'.bondsIn S) :
    (D₁).Z ⟨e,hb⟩ = (D₂).Z ⟨e,hs⟩ := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  unfold EnergyData.Z
  apply congrArg (· / (2 : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  rw [h.zeta_eq clip A ha (he.mono (by linarith)) i hb hs]
  have h₁ := h.adjM_zw_eq clip A ha he i
  have h₂ := h.adjN_eq ha he i clip A
  exact congrArg₂ (fun (z w : Amb n) => inner ℝ ((D₂).ζ (i,⟨e,hs⟩))
    ((D₂).ζ (i,⟨e,hs⟩) - z - w)) h₁ h₂

end SigmaModel.ExpRegion.ReadContext
