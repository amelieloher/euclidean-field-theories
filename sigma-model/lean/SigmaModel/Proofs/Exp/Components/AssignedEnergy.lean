module

public import SigmaModel.Proofs.Exp.Components.OutputData

/-! Locality of the clipped energy under changes of the output (L1471, L1501). -/

public section

namespace SigmaModel.ExpComponents.OutputContext

open Bg.Polymer ExpMarginals ExpRegion Classical
open scoped Matrix

section MaskUpdate

variable {I J Y H : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype H] {n : ℕ}
    (D E : EnergyData I J Y H n) (μ : J → ℝ)
    (hu : D = {E with mask' := μ})

include hu

omit [Fintype I] [Fintype J] [Fintype Y] [Fintype H] in
private theorem grad'_of_update : D.grad' = E.grad' := by
  subst D
  rfl

omit [Fintype J] [Fintype Y] [Fintype H] in
private theorem inputRow_of_update : D.X = E.X := by
  subst D
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] in
private theorem outputRow_of_update : D.X' = E.X' := by
  subst D
  rfl

omit [Fintype I] [Fintype J] [Fintype Y] [Fintype H] in
private theorem obs_of_update : D.obs = E.obs := by
  subst D
  rfl

omit [Fintype I] [Fintype J] [Fintype Y] [Fintype H] in
private theorem long_of_update : D.Long = E.Long := by
  subst D
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] in
private theorem zeta_of_update (r : Fin 2 × J) (hm : D.mask' r.2 = E.mask' r.2) :
    D.ζ r = E.ζ r := by
  subst D
  change μ r.2 = E.mask' r.2 at hm
  simp only [EnergyData.ζ, EnergyData.Long, EnergyData.X', hm]
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] in
private theorem zw_of_update (r : (Fin 2 × I) ⊕ Y)
    (hz : ∀ f, E.isoM r f ≠ 0 → D.ζ f = E.ζ f) : D.zw r = E.zw r := by
  subst D
  unfold EnergyData.zw
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : E.isoM r f = 0
  · simp [hf]
  · rw [hz f hf]

omit [Fintype I] [Fintype Y] [Fintype H] in
private theorem nzeta_of_update (r : H)
    (hz : ∀ f, E.isoN r f ≠ 0 → D.ζ f = E.ζ f) : D.Nζ r = E.Nζ r := by
  subst D
  unfold EnergyData.Nζ
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : E.isoN r f = 0
  · simp [hf]
  · rw [hz f hf]

omit [Fintype Y] [Fintype H] in
private theorem F_of_update (e : I)
    (hw : ∀ i, D.zw (.inl (i,e)) = E.zw (.inl (i,e))) : D.F e = E.F e := by
  subst D
  simp only [EnergyData.F, hw, EnergyData.X]

omit [Fintype I] [Fintype Y] [Fintype H] in
private theorem B_of_update (y : Y) (hw : D.zw (.inr y) = E.zw (.inr y)) :
    D.B y = E.B y := by
  subst D
  simp only [EnergyData.B, hw]

omit [Fintype I] [Fintype J] [Fintype Y] [Fintype H] in
private theorem C_of_update (f : J) : D.C f = E.C f := by
  subst D
  rfl

omit hu [Fintype I] [Fintype Y] [Fintype H] in
private theorem N_congr (r : H) (hz : D.Nζ r = E.Nζ r) : D.N r = E.N r := by
  simp only [EnergyData.N, hz]

omit [Fintype H] in
private theorem U_of_update (f : J) (hz : ∀ i, D.ζ (i,f) = E.ζ (i,f)) :
    D.U f = E.U f := by
  subst D
  simp only [EnergyData.U, hz, EnergyData.X, EnergyData.X']

omit [Fintype H] in
private theorem adjM_of_update (f : J) (i : Fin 2)
    (hw : ∀ r, E.isoM r (i,f) ≠ 0 → D.zw r = E.zw r) :
    (∑ r, D.isoM r (i,f) • D.zw r) = ∑ r, E.isoM r (i,f) • E.zw r := by
  subst D
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : E.isoM r (i,f) = 0
  · simp [hr]
  · rw [hw r hr]

omit [Fintype I] [Fintype Y] in
private theorem adjN_of_update (f : J) (i : Fin 2)
    (hz : ∀ r, E.isoN r (i,f) ≠ 0 → D.Nζ r = E.Nζ r) :
    (∑ r, D.isoN r (i,f) • D.Nζ r) = ∑ r, E.isoN r (i,f) • E.Nζ r := by
  subst D
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : E.isoN r (i,f) = 0
  · simp [hr]
  · rw [hz r hr]

omit hu in
private theorem Z_congr (f : J) (hz : ∀ i, D.ζ (i,f) = E.ζ (i,f))
    (hM : ∀ i : Fin 2,
      (∑ r, D.isoM r (i,f) • D.zw r) = ∑ r, E.isoM r (i,f) • E.zw r)
    (hN : ∀ i : Fin 2,
      (∑ r, D.isoN r (i,f) • D.Nζ r) = ∑ r, E.isoN r (i,f) • E.Nζ r) :
    D.Z f = E.Z f := by
  simp only [EnergyData.Z, hz, hM, hN]

end MaskUpdate

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {C : Finset (StepLabel G G')}
    {V W : Config G' n} (h : OutputContext X C V W) (q : Config G n)
    (clip : Bool) (A : G' → Option Lattice)

local notation "B" => supportUnion X.supp C
local notation "m" => StepOn.patternOf C
local notation "D₁" => X.energyIn B clip q V (X.chosen A q)
local notation "D₂" => X.energyIn B clip q W (X.chosen A q)

local notation "rowVal" => (Sum.map (Prod.map id Subtype.val) Subtype.val)

private theorem energy_mask'_apply (v : Config G' n) (f : X.T'.bondsIn B) :
    (X.energyIn B clip q v (X.chosen A q)).mask' f =
      (if clip then X.T'.mask X.S.rStar X.u' v f else 1) := rfl

private theorem energy_isoM_apply (v : Config G' n) (r : (Fin 2 × X.edges B) ⊕ B)
    (f : Fin 2 × X.T'.bondsIn B) :
    (X.energyIn B clip q v (X.chosen A q)).isoM r f =
      X.ker.isoM (rowVal r) (f.1,f.2.val) := rfl

private theorem energy_isoN_apply (v : Config G' n)
    (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) (f : Fin 2 × X.T'.bondsIn B) :
    (X.energyIn B clip q v (X.chosen A q)).isoN r f =
      X.ker.isoN (rowVal r) (f.1,f.2.val) := rfl

include h

theorem grad'_eq : (D₁).grad' = (D₂).grad' := by
  exact grad'_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q))

theorem inputRow_eq : (D₁).X = (D₂).X := by
  exact inputRow_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q))

theorem outputRow_eq : (D₁).X' = (D₂).X' := by
  exact outputRow_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q))

theorem obs_eq : (D₁).obs = (D₂).obs := by
  exact obs_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q))

theorem long_eq : (D₁).Long = (D₂).Long := by
  exact long_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q))

theorem zeta_eq {a : Lattice} (ha : Core X C a) (r : Fin 2 × X.T'.bondsIn B)
    (hr : Close X.T a (coarsePos X r.2) (X.M / 2 : ℝ)) :
    (D₁).ζ r = (D₂).ζ r := by
  have hm : (D₁).mask' r.2 = (D₂).mask' r.2 := by
    exact (energy_mask'_apply q clip A V r.2).trans
      ((congrArg (fun z : ℝ => if clip then z else 1) (h.mask_eq ha hr)).trans
        (energy_mask'_apply q clip A W r.2).symm)
  exact zeta_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) r hm

theorem zw_eq {a : Lattice} (ha : Core X C a) (r : (Fin 2 × X.edges B) ⊕ B)
    (hr : Close X.T a (rowPos X (rowVal r)) (X.M / 4 : ℝ)) :
    (D₁).zw r = (D₂).zw r := by
  apply zw_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) r
  intro f hz
  rw [energy_isoM_apply] at hz
  exact h.zeta_eq q clip A ha f ((hr.trans (isoM_close X h.coarse hz)).mono
    (by linarith [cut_le X,range_le X]))

theorem nzeta_eq {a : Lattice} (ha : Core X C a)
    (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B)
    (hr : Close X.T a (nPos X (rowVal r)) (X.M / 4 : ℝ)) :
    (D₁).Nζ r = (D₂).Nζ r := by
  apply nzeta_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) r
  intro f hz
  rw [energy_isoN_apply] at hz
  exact h.zeta_eq q clip A ha f ((hr.trans (isoN_close X h.coarse hz)).mono
    (by linarith [cut_le X,range_le X]))

theorem F_eq {a : Lattice} (ha : Core X C a) (e : X.edges B)
    (he : Close X.T a (X.T.bondPlace e) (X.M / 8 : ℝ)) :
    (D₁).F e = (D₂).F e := by
  have hz (i : Fin 2) : (D₁).zw (.inl (i,e)) = (D₂).zw (.inl (i,e)) :=
    h.zw_eq q clip A ha _ (he.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
  exact F_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) e hz

theorem B_eq {a : Lattice} (ha : Core X C a) (Y : B)
    (hY : Close X.T a (X.g.blockPlace (X.T'.lift Y)) (X.M / 8 : ℝ)) :
    (D₁).B Y = (D₂).B Y := by
  exact B_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) Y
    (h.zw_eq q clip A ha (.inr Y)
      (hY.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M])))

theorem C_eq (f : X.T'.bondsIn B) : (D₁).C f = (D₂).C f := by
  exact C_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) f

theorem N_eq {a : Lattice} (ha : Core X C a)
    (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B)
    (hr : Close X.T a (nPos X (rowVal r)) (X.M / 4 : ℝ)) :
    (D₁).N r = (D₂).N r := by
  exact N_congr D₁ D₂ r (h.nzeta_eq q clip A ha r hr)

theorem U_eq {a : Lattice} (ha : Core X C a) (f : X.T'.bondsIn B)
    (hf : Close X.T a (coarsePos X f) (X.M / 8 : ℝ)) :
    (D₁).U f = (D₂).U f := by
  have hz (i : Fin 2) := h.zeta_eq q clip A ha (i,f)
    (hf.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
  exact U_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) f hz

private theorem adjM_eq {a : Lattice} (ha : Core X C a) (f : X.T'.bondsIn B)
    (hf : Close X.T a (coarsePos X f) (X.M / 8 : ℝ)) (i : Fin 2) :
    (∑ r, (D₁).isoM r (i,f) • (D₁).zw r) = ∑ r, (D₂).isoM r (i,f) • (D₂).zw r := by
  apply adjM_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) f i
  intro r hz
  rw [energy_isoM_apply] at hz
  exact h.zw_eq q clip A ha r ((hf.trans (isoM_close X h.coarse hz).symm).mono
    (by linarith [cut_le X,range_le X]))

private theorem adjN_eq {a : Lattice} (ha : Core X C a) (f : X.T'.bondsIn B)
    (hf : Close X.T a (coarsePos X f) (X.M / 8 : ℝ)) (i : Fin 2) :
    (∑ r, (D₁).isoN r (i,f) • (D₁).Nζ r) = ∑ r, (D₂).isoN r (i,f) • (D₂).Nζ r := by
  apply adjN_of_update D₁ D₂ _ (h.energy_update q clip (X.chosen A q)) f i
  intro r hz
  rw [energy_isoN_apply] at hz
  exact h.nzeta_eq q clip A ha r ((hf.trans (isoN_close X h.coarse hz).symm).mono
    (by linarith [cut_le X,range_le X]))

theorem Z_eq {a : Lattice} (ha : Core X C a) (f : X.T'.bondsIn B)
    (hf : Close X.T a (coarsePos X f) (X.M / 8 : ℝ)) :
    (D₁).Z f = (D₂).Z f := by
  have hz (i : Fin 2) := h.zeta_eq q clip A ha (i,f)
    (hf.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
  exact Z_congr D₁ D₂ f hz (h.adjM_eq q clip A ha f hf) (h.adjN_eq q clip A ha f hf)

end SigmaModel.ExpComponents.OutputContext


