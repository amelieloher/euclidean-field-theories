module

public import SigmaModel.Proofs.Exp.Marginals.Buffers

/-!
# RegionMarginals: local affine rows
The two truncated kernels in a row of the affine source fit in the window buffer
of L1501–L1505.
-/

public section

namespace SigmaModel.ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem local_edge (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S : Finset G'} {x : G} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    {e : EdgeOf G} (he : Close X.T (X.T.sitePlace x) (X.T.bondPlace e) (X.M / 4 : ℝ)) :
    e ∈ X.edges S := by
  classical
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have h₁ := (he.trans (fine_base X.T e)).mono (show (X.M : ℝ)/4 + 1 ≤ X.M/2 by linarith)
  have h₂ := (he.trans (fine_tip X.T e)).mono (show (X.M : ℝ)/4 + 1 ≤ X.M/2 by linarith)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨local_site X hg hc hM hU hx h₁, Finset.mem_univ _⟩, local_site X hg hc hM hU hx h₂⟩

theorem local_coarse_edge (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S : Finset G'} {x : G} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    {e : EdgeOf G'} (he : Close X.T (X.T.sitePlace x) (coarsePos X e) (X.M / 4 : ℝ)) :
    e ∈ X.T'.bondsIn S := by
  classical
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have h₁ := (he.trans (coarse_base (T := X.T) hg e)).mono
    (show (X.M : ℝ)/4 + X.g.side ≤ X.M/2 by linarith)
  have h₂ := (he.trans (coarse_tip hg hc e)).mono
    (show (X.M : ℝ)/4 + X.g.side ≤ X.M/2 by linarith)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨local_block X hg hc hM hU hx h₁, Finset.mem_univ _⟩, local_block X hg hc hM hU hx h₂⟩

private theorem zeta_eq (V : Config G' n) {B S : Finset G'} (hB : S ⊆ B)
    (i : Fin 2) {e : EdgeOf G'} (he : e ∈ X.T'.bondsIn S)
    (hroot : ∀ f, X.ker.root' e f ≠ 0 → f ∈ X.T'.bondsIn S) :
    (X.quad B (X.parent V) V).ζ (i,⟨e,coarse_edges_mono X hB he⟩) =
      (X.quad S (X.parent V) V).ζ (i,⟨e,he⟩) := by
  classical
  by_cases hi : i = 0
  · simp [EnergyData.ζ,hi,StepOn.quad,StepOn.energyIn,EnergyData.Long]
  · simp only [EnergyData.ζ,hi,ite_false,StepOn.quad,StepOn.energyIn,one_smul,
      EnergyData.X',Bool.false_eq_true]
    rw [Finset.sum_coe_sort (X.T'.bondsIn B) (fun f => X.ker.root' e f • X.T'.diff V f),
      Finset.sum_coe_sort (X.T'.bondsIn S) (fun f => X.ker.root' e f • X.T'.diff V f)]
    symm
    apply Finset.sum_subset (coarse_edges_mono X hB)
    intro f hf hfs
    rw [show X.ker.root' e f = 0 from by
      by_contra hn
      exact hfs (hroot f hn),zero_smul]

private theorem zw_eq (V : Config G' n) {B S : Finset G'} (hB : S ⊆ B)
    (h : RowOf G ⊕ G')
    (hM : ∀ r, X.ker.isoM h r ≠ 0 →
      r.2 ∈ X.T'.bondsIn S ∧ ∀ f, X.ker.root' r.2 f ≠ 0 → f ∈ X.T'.bondsIn S) :
    ∀ (h₁ : (Fin 2 × X.edges B) ⊕ B) (h₂ : (Fin 2 × X.edges S) ⊕ S),
      Sum.map (Prod.map id Subtype.val) Subtype.val h₁ = h →
      Sum.map (Prod.map id Subtype.val) Subtype.val h₂ = h →
      (X.quad B (X.parent V) V).zw h₁ = (X.quad S (X.parent V) V).zw h₂ := by
  classical
  intro h₁ h₂ hh₁ hh₂
  unfold EnergyData.zw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ f : X.T'.bondsIn B,
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h₁) (i,f.val) •
      (X.quad B (X.parent V) V).ζ (i,f)) =
    ∑ f : X.T'.bondsIn S,
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val h₂) (i,f.val) •
      (X.quad S (X.parent V) V).ζ (i,f)
  rw [hh₁,hh₂]
  let F (D : Finset G') (f : EdgeOf G') : Amb n :=
    if hf : f ∈ X.T'.bondsIn D then
      X.ker.isoM h (i,f) • (X.quad D (X.parent V) V).ζ (i,⟨f,hf⟩)
    else 0
  have hs (D : Finset G') :
      (∑ f : X.T'.bondsIn D, X.ker.isoM h (i,f.val) •
        (X.quad D (X.parent V) V).ζ (i,f)) =
      ∑ f ∈ X.T'.bondsIn D, F D f := by
    rw [← Finset.sum_coe_sort (X.T'.bondsIn D) (F D)]
    apply Finset.sum_congr rfl
    intro f _
    simp only [F,dite_eq_left f.property]
  rw [hs B,hs S]
  calc
    _ = ∑ f ∈ X.T'.bondsIn S, F B f := by
      symm
      apply Finset.sum_subset (coarse_edges_mono X hB)
      intro f hf hfs
      simp [F,hf,show X.ker.isoM h (i,f) = 0 by
        by_contra hn
        exact hfs (hM (i,f) hn).1]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      simp only [F,dite_eq_left hf,dite_eq_left (coarse_edges_mono X hB hf)]
      by_cases hn : X.ker.isoM h (i,f) = 0
      · simp [hn]
      · rw [zeta_eq X V hB i hf (hM (i,f) hn).2]

private theorem fineX_eq (V : Config G' n) {B S : Finset G'} (hB : S ⊆ B)
    (i : Fin 2) {e : EdgeOf G} (he : e ∈ X.edges S)
    (hroot : ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges S) :
    (X.quad B (X.parent V) V).X (i,⟨e,edges_mono X hB he⟩) =
      (X.quad S (X.parent V) V).X (i,⟨e,he⟩) := by
  classical
  by_cases hi : i = 0
  · simp only [EnergyData.X,hi,ite_true,StepOn.quad,StepOn.energyIn]
  · simp only [EnergyData.X,hi,ite_false,StepOn.quad,StepOn.energyIn]
    rw [Finset.sum_coe_sort (X.edges B) (fun f => X.ker.root e f • X.T.diff (X.parent V) f),
      Finset.sum_coe_sort (X.edges S) (fun f => X.ker.root e f • X.T.diff (X.parent V) f)]
    symm
    apply Finset.sum_subset (edges_mono X hB)
    intro f hf hfs
    rw [show X.ker.root e f = 0 from by
      by_contra hn
      exact hfs (hroot f hn),zero_smul]

theorem row_region_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S B : Finset G'} {x : G} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hB : S ⊆ B) (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    {h : RowOf G ⊕ G'} (hh : Close X.T (X.T.sitePlace x) (rowPos X h) (X.M / 8 : ℝ))
    (m : Finset (Mark G G')) (V : Config G' n) (q : Config G n)
    (hf : X.fixed B m = X.fixed S m) :
    (h ∈ X.rows B m ↔ h ∈ X.rows S m) ∧
      X.affine ⟨B,m,V,q⟩ h = X.affine ⟨S,m,V,q⟩ h := by
  classical
  have hcut := (cut_le X).trans (range_le X)
  have hM0 : (0 : ℝ) ≤ X.M := Nat.cast_nonneg _
  have hread : ∀ r, X.ker.isoM h r ≠ 0 → r.2 ∈ X.T'.bondsIn S ∧
      ∀ f, X.ker.root' r.2 f ≠ 0 → f ∈ X.T'.bondsIn S := by
    intro r hr
    have hnear := hh.trans (isoM_close X hc hr)
    refine ⟨local_coarse_edge X hg hc hM hU hx (hnear.mono (by linarith)),?_⟩
    intro f hf
    exact local_coarse_edge X hg hc hM hU hx
      ((hnear.trans (root'_close X hc hf)).mono (by linarith))
  have hphys : X.phys B (X.parent V) V h = X.phys S (X.parent V) V h := by
    cases h with
    | inl r =>
      have he : r.2 ∈ X.edges S := local_edge X hg hc hM hU hx (hh.mono (by linarith))
      have heB := edges_mono X hB he
      have hz : ∀ f, X.ker.root r.2 f ≠ 0 → f ∈ X.edges S := by
        intro f hf
        exact local_edge X hg hc hM hU hx ((hh.trans (root_close X hf)).mono (by linarith))
      simp only [StepOn.phys,dite_eq_left he,dite_eq_left heB]
      rw [fineX_eq X V hB r.1 he hz,
        zw_eq X V hB (Sum.inl r) hread (Sum.inl (r.1,⟨r.2,heB⟩))
          (Sum.inl (r.1,⟨r.2,he⟩)) rfl rfl]
    | inr Y =>
      have hY : Y ∈ S := local_block X hg hc hM hU hx (hh.mono (by linarith))
      have hYB := hB hY
      simp only [StepOn.phys,dite_eq_left hY,dite_eq_left hYB]
      rw [zw_eq X V hB (Sum.inr Y) hread (Sum.inr ⟨Y,hYB⟩)
          (Sum.inr ⟨Y,hY⟩) rfl rfl]
      rfl
  refine ⟨⟨?_,fun hh => rows_mono X hB m hh⟩,?_⟩
  · intro hr
    have hn := (Finset.mem_filter.mp hr).2
    apply Finset.mem_filter.mpr
    refine ⟨?_,hn⟩
    cases h with
    | inl r =>
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_univ _,local_edge X hg hc hM hU hx (hh.mono (by linarith))⟩)
    | inr Y =>
      exact Finset.inr_mem_disjSum.mpr (local_block X hg hc hM hU hx (hh.mono (by linarith)))
  · simp only [StepOn.affine,hphys,hf]

end SigmaModel.ExpMarginals
