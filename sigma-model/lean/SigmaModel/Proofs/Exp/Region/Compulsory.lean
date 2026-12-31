module

public import SigmaModel.Proofs.Exp.Region.Rows

/-!
# The compulsory energy and its tests for RegionFree (L1437–L1444, L1501–L1505)

Every near-mark sum is unaffected by removing the outside region.
-/

public section

namespace SigmaModel.ExpRegion

open ExpMarginals Bg.Polymer Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Restrict a sum of terms assigned to marks. -/
theorem within_sum_eq {I : Type} (B S : Finset I) (hBS : S ⊆ B)
    (m : Finset (Mark G G')) (t : ℝ) (pos : I → Lattice)
    (f : B → ℝ) (g : S → ℝ)
    (hmem : ∀ x : B, X.Near m t (pos x.val) → x.val ∈ S)
    (hval : ∀ x : S, X.Near m t (pos x.val) → f ⟨x.val,hBS x.property⟩ = g x) :
    (∑ x : B, X.within m t (pos x.val) (f x)) =
      ∑ x : S, X.within m t (pos x.val) (g x) := by
  classical
  apply sum_subtype_eq B S hBS
  · intro x hx
    have hn : ¬ X.Near m t (pos x.val) := fun hn => hx (hmem x hn)
    simp [StepOn.within,hn]
  · intro x
    by_cases hn : X.Near m t (pos x.val)
    · simp [StepOn.within,hn,hval x hn]
    · simp [StepOn.within,hn]

namespace ReadContext

variable {X} {B : Finset G'} {C : Finset (StepLabel G G')} {V : Config G' n}
  {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem near_core {t : ℝ} {a : Lattice} (ht : t ≤ 20) (hn : X.Near m t a) :
    Core X C a := by
  obtain ⟨k,hk,hd⟩ := hn
  exact core_of_mark X h.grid h.coarse h.scale
    ⟨k,hk,hd.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩

omit h in
theorem self_close (a : Lattice) {r : ℝ} (hr : 0 ≤ r) : Close X.T a a r :=
  ⟨0,map_zero _,by simpa [euclNorm] using hr⟩

theorem near_edge {e : EdgeOf G} {t : ℝ} (ht : t ≤ 20)
    (hn : X.Near m t (X.T.bondPlace e)) : e ∈ X.edges U :=
  h.edge_read (h.near_core ht hn) (self_close (X := X) _ (by positivity))

theorem near_coarse_edge {e : EdgeOf G'} {t : ℝ} (ht : t ≤ 20)
    (hn : X.Near m t (coarsePos X e)) : e ∈ X.T'.bondsIn U :=
  h.coarse_edge_read (h.near_core ht hn) (self_close (X := X) _ (by positivity))

theorem near_Y {Y : G'} {t : ℝ} (ht : t ≤ 20)
    (hn : X.Near m t (X.g.blockPlace (X.T'.lift Y))) : Y ∈ U :=
  h.block_near (h.near_core ht hn) (self_close (X := X) _ (by positivity))

theorem near_x {x : G} {t : ℝ} (ht : t ≤ 20)
    (hn : X.Near m t (X.T.sitePlace x)) : x ∈ X.sites U :=
  h.site_near (h.near_core ht hn) (self_close (X := X) _ (by positivity))

theorem near_plaquette {Y : G'} {t : ℝ} (ht : t ≤ 20)
    (hn : X.Near m t (X.g.plaquettePlace (X.T'.lift Y))) : Y ∈ X.T'.plaquettesIn U :=
  h.plaquette_read (h.near_core ht hn) (self_close (X := X) _ (by positivity))

private theorem assigned_fine_eq (A : G' → Option Lattice) (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
  let clip := decide (hasOutput m)
  let D₁ := X.energyIn B clip q V (X.chosen A q)
  let D₂ := X.energyIn S clip q' V (X.chosen A q')
  let sel₁ := fun r : RowOf G ⊕ G' =>
    if r ∈ X.rows B m then ‖X.affineAt sB (X.coord V q) r‖ ^ 2 / 2 else 0
  let sel₂ := fun r : RowOf G ⊕ G' =>
    if r ∈ X.rows S m then ‖X.affineAt sS (X.coord V q') r‖ ^ 2 / 2 else 0
  (∑ e : X.edges B, X.within m 5 (X.T.bondPlace e)
      (D₁.F e - ∑ i, sel₁ (Sum.inl (i,e.val)))) =
      ∑ e : X.edges S, X.within m 5 (X.T.bondPlace e)
      (D₂.F e - ∑ i, sel₂ (Sum.inl (i,e.val))) := by
  classical
  intro clip D₁ D₂ sel₁ sel₂
  apply within_sum_eq X _ _ (edges_mono X h.region)
  · intro e he
    exact edges_mono X h.read_subset (h.near_edge (by norm_num) he)
  · intro e he
    have ha := h.near_core (by norm_num : (5 : ℝ) ≤ 20) he
    have hc := self_close (X := X) (X.T.bondPlace e) (show 0 ≤ (X.M : ℝ)/16 by positivity)
    rw [h.F_eq clip A ha hc (edges_mono X h.region e.property) e.property hu hR hradius]
    congr 1
    exact Finset.sum_congr rfl fun i _ => h.sel_eq ha (r := Sum.inl (i,e.val)) hc

private theorem assigned_block_eq (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) :
  let clip := decide (hasOutput m)
  let D₁ := X.energyIn B clip q V (X.chosen A q)
  let D₂ := X.energyIn S clip q' V (X.chosen A q')
  let sel₁ := fun r : RowOf G ⊕ G' =>
    if r ∈ X.rows B m then ‖X.affineAt sB (X.coord V q) r‖ ^ 2 / 2 else 0
  let sel₂ := fun r : RowOf G ⊕ G' =>
    if r ∈ X.rows S m then ‖X.affineAt sS (X.coord V q') r‖ ^ 2 / 2 else 0
  (∑ Y : B, X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      (D₁.B Y - sel₁ (.inr Y.val))) =
      ∑ Y : S, X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      (D₂.B Y - sel₂ (.inr Y.val)) := by
  classical
  intro clip D₁ D₂ sel₁ sel₂
  refine within_sum_eq X B S h.region m 5 (fun Y => X.g.blockPlace (X.T'.lift Y))
    (fun Y => D₁.B Y - sel₁ (.inr Y.val)) (fun Y => D₂.B Y - sel₂ (.inr Y.val)) ?_ ?_
  · intro Y hY
    exact h.read_subset (h.near_Y (by norm_num) hY)
  · intro Y hY
    have ha := h.near_core (by norm_num : (5 : ℝ) ≤ 20) hY
    have hc := self_close (X := X) (X.g.blockPlace (X.T'.lift Y))
      (show 0 ≤ (X.M : ℝ)/16 by positivity)
    rw [h.B_eq clip A ha hc (h.region Y.property) Y.property (hA Y)]
    exact congrArg (D₂.B Y - ·) (h.sel_eq ha (r := .inr Y.val) hc)

private theorem assigned_bond_eq (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) :
  let clip := decide (hasOutput m)
  let D₁ := X.energyIn B clip q V (X.chosen A q)
  let D₂ := X.energyIn S clip q' V (X.chosen A q')
  (∑ f : X.T'.bondsIn B, X.within m 5 (coarsePos X f)
      (D₁.C f + D₁.U f + D₁.Z f + ∑ i, D₁.N (.inl (i,f)))) =
      ∑ f : X.T'.bondsIn S, X.within m 5 (coarsePos X f)
      (D₂.C f + D₂.U f + D₂.Z f + ∑ i, D₂.N (.inl (i,f))) := by
  classical
  intro clip D₁ D₂
  apply within_sum_eq X _ _ (coarse_edges_mono X h.region)
  · intro f hf
    exact coarse_edges_mono X h.read_subset (h.near_coarse_edge (by norm_num) hf)
  · intro f hf
    have ha := h.near_core (by norm_num : (5 : ℝ) ≤ 20) hf
    have hc := self_close (X := X) (coarsePos X f) (show 0 ≤ (X.M : ℝ)/32 by positivity)
    have hc' := self_close (X := X) (coarsePos X f) (show 0 ≤ (X.M : ℝ)/16 by positivity)
    have hN (i : Fin 2) : D₁.N (.inl (i,⟨f.val,coarse_edges_mono X h.region f.property⟩)) =
        D₂.N (.inl (i,f)) :=
      h.N_eq clip A ha (r := .inl (i,f.val)) (by simpa [nPos] using hc')
        (.inl (i,⟨f.val,coarse_edges_mono X h.region f.property⟩)) (.inl (i,f)) rfl rfl
    rw [C_eq (X := X) (B := B) (C := C) (V := V) (q := q) (q' := q') clip A
        (e := f.val) (coarse_edges_mono X h.region f.property) f.property,
      h.U_eq clip A ha hc (coarse_edges_mono X h.region f.property) f.property hA,
        h.Z_eq clip A ha hc (coarse_edges_mono X h.region f.property) f.property]
    simp only [hN]
    rfl

private theorem assigned_plaquette_eq (A : G' → Option Lattice) :
  let clip := decide (hasOutput m)
  let D₁ := X.energyIn B clip q V (X.chosen A q)
  let D₂ := X.energyIn S clip q' V (X.chosen A q')
  (∑ Y : X.T'.plaquettesIn B, X.within m 5
      (X.g.plaquettePlace (X.T'.lift Y.val)) (D₁.N (.inr Y))) =
      ∑ Y : X.T'.plaquettesIn S, X.within m 5
      (X.g.plaquettePlace (X.T'.lift Y.val)) (D₂.N (.inr Y)) := by
  classical
  intro clip D₁ D₂
  refine within_sum_eq X (X.T'.plaquettesIn B) (X.T'.plaquettesIn S)
    (plaquettes_mono X h.region) m 5 (fun Y => X.g.plaquettePlace (X.T'.lift Y))
    (fun Y => D₁.N (.inr Y)) (fun Y => D₂.N (.inr Y)) ?_ ?_
  · intro Y hY
    exact plaquettes_mono X h.read_subset (h.near_plaquette (by norm_num) hY)
  · intro Y hY
    have ha := h.near_core (by norm_num : (5 : ℝ) ≤ 20) hY
    have hc := self_close (X := X) (X.g.plaquettePlace (X.T'.lift Y.val))
      (show 0 ≤ (X.M : ℝ)/16 by positivity)
    exact h.N_eq clip A ha (r := .inr Y.val) (by simpa [nPos] using hc)
      (.inr ⟨Y.val,plaquettes_mono X h.region Y.property⟩) (.inr Y) rfl rfl

private theorem assigned_stat_eq  :
  (∑ r ∈ X.rows B m, X.within m 8 (rowPos X r) (X.rowStat sB r)) =
      ∑ r ∈ X.rows S m, X.within m 8 (rowPos X r) (X.rowStat sS r) := by
  classical
  calc
    _ = ∑ r ∈ X.rows S m, X.within m 8 (rowPos X r) (X.rowStat sB r) := by
      symm
      apply Finset.sum_subset (rows_mono X h.region m)
      intro r hr hrs
      have hn : ¬ X.Near m 8 (rowPos X r) := by
        intro hn
        have ha := h.near_core (by norm_num : (8 : ℝ) ≤ 20) hn
        exact hrs ((h.row_read ha (self_close (X := X) _ (by positivity))).mp hr)
      simp [StepOn.within,hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hn : X.Near m 8 (rowPos X r)
      · have ha := h.near_core (by norm_num : (8 : ℝ) ≤ 20) hn
        rw [h.rowStat_eq ha (self_close (X := X) _ (by positivity))]
      · simp [StepOn.within,hn]

theorem assigned_eq (A : G' → Option Lattice) (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.assigned sB A = X.assigned sS A := by
  classical
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (h.assigned_fine_eq A hu hR hradius) (h.assigned_block_eq A hA))
      (h.assigned_bond_eq A hA)) (h.assigned_plaquette_eq A)) h.assigned_stat_eq

end ReadContext
end SigmaModel.ExpRegion
