module

public import SigmaModel.Proofs.Exp.WeightSplit.AssignedEnergy
public import SigmaModel.Proofs.Exp.WeightSplit.RowData
public import SigmaModel.Proofs.Exp.WeightSplit.MarkTests

/-!
# Separation of the assigned exponent for WeightSplit (L1437–L1456, L1505)

The assigned terms and stationary squares have disjoint geometric
assignment sets, and the corresponding local values agree.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

variable {X} {C D : Finset (StepLabel G G')}

local notation "S" => supportUnion X.supp C
local notation "T" => supportUnion X.supp D
local notation "B" => S ∪ T
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf D
local notation "mU" => StepOn.patternOf (C ∪ D)

private theorem within_split (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hdisj : Disjoint S T) {a : Lattice} {v : ℝ} (hv : v ≤ 20)
    {x y z : ℝ} (hy : X.Near m v a → x = y) (hz : X.Near m' v a → x = z) :
    X.within mU v a x = X.within m v a y + X.within m' v a z := by
  unfold StepOn.within
  rw [near_union X]
  by_cases hC : X.Near m v a
  · have hn : ¬ X.Near m' v a :=
      fun hD => near_disjoint X hg hc hM hdisj hv hv hC hD
    simp [hC, hn, hy hC]
  · by_cases hD : X.Near m' v a
    · simp [hC, hD, hz hD]
    · simp [hC, hD]

private theorem sum_within_split {ι : Type*} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hdisj : Disjoint S T) (E : Finset ι) (a : ι → Lattice) {v : ℝ} (hv : v ≤ 20)
    (f fC fD : ι → ℝ)
    (hC : ∀ i ∈ E, X.Near m v (a i) → f i = fC i)
    (hD : ∀ i ∈ E, X.Near m' v (a i) → f i = fD i) :
    (∑ i ∈ E, X.within mU v (a i) (f i)) =
      (∑ i ∈ E, X.within m v (a i) (fC i)) +
        ∑ i ∈ E, X.within m' v (a i) (fD i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    within_split hg hc hM hdisj hv (hC i hi) (hD i hi)

private noncomputable def selectedTerm (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (r : RowOf G ⊕ G') : ℝ :=
  if r ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) r‖ ^ 2 / 2 else 0

private noncomputable def selectedStat (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (r : RowOf G ⊕ G') : ℝ :=
  if r ∈ X.rows s.B s.m then X.rowStat s r else 0

private theorem rows_same (h : LocalData X C D (readBlocks X C))
    {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r)) :
    r ∈ X.rows B mU ↔ r ∈ X.rows B m := by
  have hn := near_row_same h hr (v := 5 / 2) (by norm_num)
  unfold rowPos at hn
  simp only [StepOn.rows, Finset.mem_filter, hn]

private theorem selectedTerm_same (h : LocalData X C D (readBlocks X C))
    {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) :
    selectedTerm X ⟨B,mU,V,q⟩ r = selectedTerm X ⟨B,m,V,q⟩ r := by
  have hrows := rows_same h hr
  have hval := affineAt_same h hr V q (X.coord V q) (X.coord V q) (fun _ _ => rfl)
  unfold selectedTerm
  dsimp only
  simp only [hrows, hval]

private theorem selectedStat_same (h : LocalData X C D (readBlocks X C))
    {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) :
    selectedStat X ⟨B,mU,V,q⟩ r = selectedStat X ⟨B,m,V,q⟩ r := by
  have hrows := rows_same h hr
  unfold selectedStat
  dsimp only
  simp only [hrows, rowStat_same h hr V q]

private theorem transport_eq {α β : Type*} {B₁ B₂ : Finset α} (he : B₁ = B₂)
    (E : Finset α → Finset β) (f g : ∀ R₀, E R₀ → ℝ) (x : E B₂)
    (h : f B₁ ⟨x.val, he.symm ▸ x.property⟩ = g B₁ ⟨x.val, he.symm ▸ x.property⟩) :
    f B₂ x = g B₂ x := by
  subst B₁
  exact h

variable {V : Config G' n} {A AC AD : G' → Option Lattice}
  (h : AssignedContext X C D V A AC) (h' : AssignedContext X D C V A AD)
  (q : Config G n)

local notation "s" => StepState.mk B mU V q
local notation "t" => StepState.mk B m V q
local notation "t'" => StepState.mk B m' V q
local notation "DU" => X.energyIn B (decide (hasOutput mU)) q V (X.chosen A q)
local notation "DC" => X.energyIn B (decide (hasOutput m)) q V (X.chosen AC q)
local notation "DD" => X.energyIn B (decide (hasOutput m')) q V (X.chosen AD q)

include h h'

private theorem fine_split :
    (∑ e : X.edges B, X.within mU 5 (X.T.bondPlace e)
      ((DU).F e - ∑ i, selectedTerm X s (Sum.inl (i,e)))) =
    (∑ e : X.edges B, X.within m 5 (X.T.bondPlace e)
      ((DC).F e - ∑ i, selectedTerm X t (Sum.inl (i,e)))) +
    (∑ e : X.edges B, X.within m' 5 (X.T.bondPlace e)
      ((DD).F e - ∑ i, selectedTerm X t' (Sum.inl (i,e)))) := by
  apply sum_within_split h.localData.grid h.localData.coarse h.localData.scale
    h.localData.disj Finset.univ _ (by norm_num)
  · intro e _ he
    rw [h.F_same q e he]
    refine congrArg (HSub.hSub ((DC).F e)) (Finset.sum_congr rfl fun i _ => ?_)
    exact selectedTerm_same h.localData (r := Sum.inl (i,e.val))
      (core_mark X h.localData.grid h.localData.coarse h.localData.scale
        (near_mono X (C := C) (v := 5) (w := 20) (by norm_num) he)) V q
  · intro e _ he
    -- The same comparison with the components exchanged.
    have hswap : T ∪ S = B := Finset.union_comm _ _
    let e' : X.edges (T ∪ S) := ⟨e.val, hswap.symm ▸ e.property⟩
    have hF := h'.F_same q e' he
    rw [Finset.union_comm D C] at hF
    have hFe : (DU).F e = (DD).F e :=
      transport_eq hswap X.edges
        (fun R₀ e => (X.energyIn R₀ (decide (hasOutput mU)) q V (X.chosen A q)).F e)
        (fun R₀ e => (X.energyIn R₀ (decide (hasOutput m')) q V (X.chosen AD q)).F e) e hF
    rw [hFe]
    refine congrArg (HSub.hSub ((DD).F e)) (Finset.sum_congr rfl fun i _ => ?_)
    have hsel := selectedTerm_same h'.localData (r := Sum.inl (i,e.val))
      (core_mark X h'.localData.grid h'.localData.coarse h'.localData.scale
        (near_mono X (C := D) (v := 5) (w := 20) (by norm_num) he)) V q
    simpa only [Finset.union_comm D C, hswap] using hsel

private theorem block_split :
    (∑ Y : (B : Finset G'), X.within mU 5 (X.g.blockPlace (X.T'.lift Y))
      ((DU).B Y - selectedTerm X s (Sum.inr Y))) =
    (∑ Y : (B : Finset G'), X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      ((DC).B Y - selectedTerm X t (Sum.inr Y))) +
    (∑ Y : (B : Finset G'), X.within m' 5 (X.g.blockPlace (X.T'.lift Y))
      ((DD).B Y - selectedTerm X t' (Sum.inr Y))) := by
  apply sum_within_split h.localData.grid h.localData.coarse h.localData.scale
    h.localData.disj Finset.univ _ (by norm_num)
  · intro Y _ hY
    rw [h.B_same q Y hY, selectedTerm_same h.localData (r := Sum.inr Y.val)
      (core_mark X h.localData.grid h.localData.coarse h.localData.scale
        (near_mono X (C := C) (v := 5) (w := 20) (by norm_num) hY)) V q]
  · intro Y _ hY
    let hswap : T ∪ S = B := Finset.union_comm _ _
    let Y' : (T ∪ S : Finset G') := ⟨Y.val, hswap.symm ▸ Y.property⟩
    have hB := h'.B_same q Y' hY
    rw [Finset.union_comm D C] at hB
    have hBY : (DU).B Y = (DD).B Y :=
      transport_eq hswap id
        (fun R₀ y => (X.energyIn R₀ (decide (hasOutput mU)) q V (X.chosen A q)).B y)
        (fun R₀ y => (X.energyIn R₀ (decide (hasOutput m')) q V (X.chosen AD q)).B y) Y hB
    have hsel := selectedTerm_same h'.localData (r := Sum.inr Y.val)
      (core_mark X h'.localData.grid h'.localData.coarse h'.localData.scale
        (near_mono X (C := D) (v := 5) (w := 20) (by norm_num) hY)) V q
    rw [hBY, show selectedTerm X s (Sum.inr Y.val) = selectedTerm X t' (Sum.inr Y.val)
      from by simpa only [Finset.union_comm D C, hswap] using hsel]

private noncomputable def bondValue {I J K L : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (E₀ : EnergyData I J K L n) (f : J) (hN : Fin 2 → L) : ℝ :=
  E₀.C f + E₀.U f + E₀.Z f + ∑ i, E₀.N (hN i)

omit h' in
private theorem bond_same (f : X.T'.bondsIn B) (hf : X.Near m 5 (coarsePos X f.val)) :
    bondValue (DU) f (fun i => Sum.inl (i,f)) =
      bondValue (DC) f (fun i => Sum.inl (i,f)) := by
  unfold bondValue
  rw [h.C_same q f hf, h.U_same q f hf, h.Z_same q f hf]
  exact congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun i _ => h.N_same q (Sum.inl (i,f)) hf)

private theorem bond_split :
    (∑ f : X.T'.bondsIn B, X.within mU 5 (coarsePos X f.val)
      (bondValue (DU) f (fun i => Sum.inl (i,f)))) =
    (∑ f : X.T'.bondsIn B, X.within m 5 (coarsePos X f.val)
      (bondValue (DC) f (fun i => Sum.inl (i,f)))) +
    (∑ f : X.T'.bondsIn B, X.within m' 5 (coarsePos X f.val)
      (bondValue (DD) f (fun i => Sum.inl (i,f)))) := by
  apply sum_within_split h.localData.grid h.localData.coarse h.localData.scale
    h.localData.disj Finset.univ _ (by norm_num)
  · intro f _ hf
    exact bond_same h q f hf
  · intro f _ hf
    let hswap : T ∪ S = B := Finset.union_comm _ _
    let f' : X.T'.bondsIn (T ∪ S) := ⟨f.val,hswap.symm ▸ f.property⟩
    have hb := bond_same h' q f' hf
    rw [Finset.union_comm D C] at hb
    exact transport_eq hswap X.T'.bondsIn
      (fun R₀ f => bondValue
        (X.energyIn R₀ (decide (hasOutput mU)) q V (X.chosen A q)) f
        (fun i => Sum.inl (i,f)))
      (fun R₀ f => bondValue
        (X.energyIn R₀ (decide (hasOutput m')) q V (X.chosen AD q)) f
        (fun i => Sum.inl (i,f))) f hb

private theorem plaq_split :
    (∑ Y : X.T'.plaquettesIn B, X.within mU 5 (X.g.plaquettePlace (X.T'.lift Y.val))
      ((DU).N (Sum.inr Y))) =
    (∑ Y : X.T'.plaquettesIn B, X.within m 5 (X.g.plaquettePlace (X.T'.lift Y.val))
      ((DC).N (Sum.inr Y))) +
    (∑ Y : X.T'.plaquettesIn B, X.within m' 5 (X.g.plaquettePlace (X.T'.lift Y.val))
      ((DD).N (Sum.inr Y))) := by
  apply sum_within_split h.localData.grid h.localData.coarse h.localData.scale
    h.localData.disj Finset.univ _ (by norm_num)
  · intro Y _ hY
    exact h.N_same q (Sum.inr Y) hY
  · intro Y _ hY
    let hswap : T ∪ S = B := Finset.union_comm _ _
    let Y' : X.T'.plaquettesIn (T ∪ S) := ⟨Y.val,hswap.symm ▸ Y.property⟩
    have hN := h'.N_same q (Sum.inr Y') hY
    rw [Finset.union_comm D C] at hN
    exact transport_eq hswap X.T'.plaquettesIn
      (fun R₀ y => (X.energyIn R₀ (decide (hasOutput mU)) q V (X.chosen A q)).N (Sum.inr y))
      (fun R₀ y => (X.energyIn R₀ (decide (hasOutput m')) q V (X.chosen AD q)).N (Sum.inr y))
      Y hN

private theorem stat_split :
    (∑ r ∈ X.rows B mU, X.within mU 8 (rowPos X r) (X.rowStat s r)) =
      (∑ r ∈ X.rows B m, X.within m 8 (rowPos X r) (X.rowStat t r)) +
        ∑ r ∈ X.rows B m', X.within m' 8 (rowPos X r) (X.rowStat t' r) := by
  let R := ((Finset.univ ×ˢ X.edges B).disjSum B : Finset (RowOf G ⊕ G'))
  have he (a : Finset (Mark G G')) :
      (∑ r ∈ X.rows B a, X.within a 8 (rowPos X r) (X.rowStat ⟨B,a,V,q⟩ r)) =
        ∑ r ∈ R, X.within a 8 (rowPos X r) (selectedStat X ⟨B,a,V,q⟩ r) := by
    unfold StepOn.rows
    change (∑ r ∈ R.filter (fun r => ¬ X.Near a (5 / 2) (rowPos X r)),
      X.within a 8 (rowPos X r) (X.rowStat ⟨B,a,V,q⟩ r)) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    unfold selectedStat StepOn.rows
    have hm : r ∈ ((Finset.univ ×ˢ X.edges B).disjSum B) := hr
    simp only [Finset.mem_filter, hm, true_and]
    unfold StepOn.within rowPos
    split_ifs <;> rfl
  rw [he,he,he]
  apply sum_within_split h.localData.grid h.localData.coarse h.localData.scale
    h.localData.disj R _ (by norm_num)
  · intro r _ hr
    exact selectedStat_same h.localData (core_mark X h.localData.grid h.localData.coarse
      h.localData.scale (near_mono X (C := C) (v := 8) (w := 20) (by norm_num) hr)) V q
  · intro r _ hr
    have hs := selectedStat_same h'.localData (core_mark X h'.localData.grid h'.localData.coarse
      h'.localData.scale (near_mono X (C := D) (v := 8) (w := 20) (by norm_num) hr)) V q
    simpa only [Finset.union_comm D C, Finset.union_comm T S] using hs

theorem assigned_split :
    X.assigned s A = X.assigned t AC + X.assigned t' AD := by
  unfold StepOn.assigned
  dsimp only
  -- Use the common row and bond formulas before distributing their sums.
  have hf := fine_split h h' q
  have hb := block_split h h' q
  have hc := bond_split h h' q
  have hp := plaq_split h h' q
  have hs := stat_split h h' q
  unfold selectedTerm at hf hb
  unfold bondValue at hc
  unfold coarsePos at hc
  unfold rowPos at hs
  rw [hf,hb,hc,hp,hs]
  ring

end SigmaModel.ExpWeightSplit

