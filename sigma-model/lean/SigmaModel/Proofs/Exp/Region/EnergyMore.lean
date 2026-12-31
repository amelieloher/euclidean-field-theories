module

public import SigmaModel.Proofs.Exp.Region.Energy
public import SigmaModel.Proofs.Exp.Region.Plaquettes
public import SigmaModel.Proofs.Exp.Region.Mask

/-!
# Energy summands for RegionFree (L1437, L1450, L1501)

The energy at one retained row or bond is unchanged by removal of the remote
part of the region.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')
local notation "D₁" => X.energyIn B
local notation "D₂" => X.energyIn S

include h

theorem obs_eq (clip : Bool) (A : G' → Option Lattice) {Y : G'}
    (hY : Y ∈ U) (hA : ∀ k, A Y = some k → k ∈ X.g.block)
    (hb : Y ∈ B) (hs : Y ∈ S) :
    (D₁ clip q V (X.chosen A q)).obs ⟨Y,hb⟩ =
      (D₂ clip q' V (X.chosen A q')).obs ⟨Y,hs⟩ := by
  change (V Y : Amb n) - X.chosen A q Y = (V Y : Amb n) - X.chosen A q' Y
  rw [h.chosen_eq A hY hA]

theorem nzeta_eq (clip : Bool) (A : G' → Option Lattice) {a : Lattice}
    (ha : Core X C a) {r : RowOf G' ⊕ G'} (hr : Close X.T a (nPos X r) (X.M / 16 : ℝ))
    (rB : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B)
    (rS : (Fin 2 × X.T'.bondsIn S) ⊕ X.T'.plaquettesIn S)
    (hB : Sum.map (Prod.map id Subtype.val) Subtype.val rB = r)
    (hS : Sum.map (Prod.map id Subtype.val) Subtype.val rS = r) :
    (D₁ clip q V (X.chosen A q)).Nζ rB = (D₂ clip q' V (X.chosen A q')).Nζ rS := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hread (f : RowOf G') (hf : X.ker.isoN r f ≠ 0) :
      Close X.T a (coarsePos X f.2) (X.M / 8 : ℝ) :=
    (hr.trans (isoN_close X h.coarse hf)).mono (by linarith [cut_le X,range_le X])
  unfold EnergyData.Nζ
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ f : X.T'.bondsIn B, X.ker.isoN _ (i,f.val) •
    (D₁ clip q V (X.chosen A q)).ζ (i,f)) =
    ∑ f : X.T'.bondsIn S, X.ker.isoN _ (i,f.val) •
    (D₂ clip q' V (X.chosen A q')).ζ (i,f)
  rw [hB,hS]
  apply sum_subtype_eq _ _ (coarse_edges_mono X h.region)
  · intro f hf
    have hz : X.ker.isoN r (i,f) = 0 := by
      by_contra hn
      exact hf (coarse_edges_mono X h.read_subset
        (h.coarse_edge_read ha ((hread (i,f) hn).mono (by linarith))))
    simp [hz]
  · intro f
    by_cases hz : X.ker.isoN r (i,f) = 0
    · simp [hz]
    · rw [h.zeta_eq clip A ha (hread (i,f) hz)]

theorem adjM_fine_eq {a : Lattice} (ha : Core X C a) {f : EdgeOf G'}
    (hf : Close X.T a (coarsePos X f) (X.M / 32 : ℝ)) (i j : Fin 2)
    (z₁ : X.edges B → Amb n) (z₂ : X.edges S → Amb n)
    (hval : ∀ e : X.edges S, Close X.T a (X.T.bondPlace e.val) (X.M / 16 : ℝ) →
      z₁ ⟨e.val,edges_mono X h.region e.property⟩ = z₂ e) :
    (∑ e : X.edges B, X.ker.isoM (.inl (j,e.val)) (i,f) • z₁ e) =
      ∑ e : X.edges S, X.ker.isoM (.inl (j,e.val)) (i,f) • z₂ e := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hnear (e : EdgeOf G) (hn : X.ker.isoM (.inl (j,e)) (i,f) ≠ 0) :
      Close X.T a (X.T.bondPlace e) (X.M / 16 : ℝ) :=
    (hf.trans (isoM_close X h.coarse hn).symm).mono (by linarith [cut_le X,range_le X])
  apply sum_subtype_eq _ _ (edges_mono X h.region)
  · intro e he
    have hz : X.ker.isoM (.inl (j,e.val)) (i,f) = 0 := by
      by_contra hn
      exact he (edges_mono X h.read_subset
        (h.edge_read ha ((hnear e hn).mono (by linarith))))
    simp [hz]
  · intro e
    by_cases hz : X.ker.isoM (.inl (j,e.val)) (i,f) = 0
    · simp [hz]
    · exact congrArg (fun z : Amb n => X.ker.isoM (.inl (j,e.val)) (i,f) • z)
        (hval e (hnear e hz))

theorem adjM_block_eq {a : Lattice} (ha : Core X C a) {f : EdgeOf G'}
    (hf : Close X.T a (coarsePos X f) (X.M / 32 : ℝ)) (i : Fin 2)
    (z₁ : B → Amb n) (z₂ : S → Amb n)
    (hval : ∀ Y : S,
      Close X.T a (X.g.blockPlace (X.T'.lift Y.val)) (X.M / 16 : ℝ) →
      z₁ ⟨Y.val,h.region Y.property⟩ = z₂ Y) :
    (∑ Y : B, X.ker.isoM (.inr Y.val) (i,f) • z₁ Y) =
      ∑ Y : S, X.ker.isoM (.inr Y.val) (i,f) • z₂ Y := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hnear (Y : G') (hn : X.ker.isoM (.inr Y) (i,f) ≠ 0) :
      Close X.T a (X.g.blockPlace (X.T'.lift Y)) (X.M / 16 : ℝ) :=
    (hf.trans (isoM_close X h.coarse hn).symm).mono (by linarith [cut_le X,range_le X])
  apply sum_subtype_eq _ _ h.region
  · intro Y hY
    have hz : X.ker.isoM (.inr Y.val) (i,f) = 0 := by
      by_contra hn
      exact hY (h.read_subset (h.block_near ha ((hnear Y hn).mono (by linarith))))
    simp [hz]
  · intro Y
    by_cases hz : X.ker.isoM (.inr Y.val) (i,f) = 0
    · simp [hz]
    · exact congrArg (fun z : Amb n => X.ker.isoM (.inr Y.val) (i,f) • z)
        (hval Y (hnear Y hz))

theorem adjN_eq {a : Lattice} (ha : Core X C a) {f : EdgeOf G'}
    (hf : Close X.T a (coarsePos X f) (X.M / 32 : ℝ)) (i : Fin 2)
    (clip : Bool) (A : G' → Option Lattice) :
    (∑ r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B,
      X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val r) (i,f) •
        (D₁ clip q V (X.chosen A q)).Nζ r) =
      ∑ r : (Fin 2 × X.T'.bondsIn S) ⊕ X.T'.plaquettesIn S,
      X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val r) (i,f) •
        (D₂ clip q' V (X.chosen A q')).Nζ r := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hnear (r : RowOf G' ⊕ G') (hn : X.ker.isoN r (i,f) ≠ 0) :
      Close X.T a (nPos X r) (X.M / 16 : ℝ) :=
    (hf.trans (isoN_close X h.coarse hn).symm).mono (by linarith [cut_le X,range_le X])
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply sum_subtype_eq _ _ (coarse_edges_mono X h.region)
    · intro e he
      have hz : X.ker.isoN (.inl (j,e.val)) (i,f) = 0 := by
        by_contra hn
        exact he (coarse_edges_mono X h.read_subset
          (h.coarse_edge_read ha (by
            simpa only [nPos,Sum.elim_inl] using (hnear _ hn).mono
              (show (X.M : ℝ) / 16 ≤ X.M / 4 by linarith))))
      simp [hz]
    · intro e
      by_cases hz : X.ker.isoN (.inl (j,e.val)) (i,f) = 0
      · simp [hz]
      · change X.ker.isoN (.inl (j,e.val)) (i,f) • _ =
          X.ker.isoN (.inl (j,e.val)) (i,f) • _
        exact congrArg (fun z => X.ker.isoN (.inl (j,e.val)) (i,f) • z)
          (h.nzeta_eq clip A ha (hnear _ hz)
            (.inl (j,⟨e.val,coarse_edges_mono X h.region e.property⟩))
            (.inl (j,e)) rfl rfl)
  · apply sum_subtype_eq _ _ (plaquettes_mono X h.region)
    · intro Y hY
      have hz : X.ker.isoN (.inr Y.val) (i,f) = 0 := by
        by_contra hn
        exact hY (plaquettes_mono X h.read_subset
          (h.plaquette_read ha (by
            simpa only [nPos,Sum.elim_inr] using (hnear _ hn).mono
              (show (X.M : ℝ) / 16 ≤ X.M / 4 by linarith))))
      simp [hz]
    · intro Y
      by_cases hz : X.ker.isoN (.inr Y.val) (i,f) = 0
      · simp [hz]
      · change X.ker.isoN (.inr Y.val) (i,f) • _ = X.ker.isoN (.inr Y.val) (i,f) • _
        exact congrArg (fun z => X.ker.isoN (.inr Y.val) (i,f) • z)
          (h.nzeta_eq clip A ha (hnear _ hz)
            (.inr ⟨Y.val,plaquettes_mono X h.region Y.property⟩) (.inr Y) rfl rfl)

end SigmaModel.ExpRegion.ReadContext

