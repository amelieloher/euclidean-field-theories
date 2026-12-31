module

public import SigmaModel.Proofs.Exp.Energy.Mean
public import SigmaModel.Proofs.Exp.Energy.RegionalActions

/-! The weighted block mean error inside the region (EnergyLowerAt, L1284–L1292). -/

public section

open scoped Matrix

namespace SigmaModel.EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (A : G' → Option Lattice)

open Classical in
/-- Blocks whose mean discrepancy can enter the adjoint term. -/
@[expose] noncomputable def meanBlocks : Finset s.B :=
  Finset.univ.filter fun Y => X.Near s.m 9 (X.g.blockPlace (X.T'.lift Y))

@[expose] def internalFine (Y : G') (e : EdgeOf Lattice) : EdgeOf G :=
  (X.T.siteOf X.g X.T' Y e.1, e.2)

private theorem internalFine_chord (Y : G') (e : EdgeOf Lattice) :
    (s.q (X.T.siteOf X.g X.T' Y (e.1 + unitStep e.2)) : Amb n) -
      s.q (X.T.siteOf X.g X.T' Y e.1) = X.T.diff s.q (internalFine X Y e) := by
  unfold Periods.diff Periods.tip Periods.step internalFine Periods.siteOf
  rw [← map_add]
  congr 2
  abel

private theorem block_edge_near (hg : X.g.IsLawful) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (Y : G') (hY : X.Near s.m 9 (X.g.blockPlace (X.T'.lift Y))) {e : EdgeOf Lattice}
    (he : e ∈ internalEdges X.g) :
    X.Near s.m 14 (X.T.bondPlace (internalFine X Y e)) := by
  classical
  have he' : e.1 ∈ X.g.block := by
    simpa only [internalEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] using (Finset.mem_filter.mp he).1
  have hi := (ObsGrid.mem_block_iff_index hg e.1).mp he'
  have hx : X.g.index (X.g.mat *ᵥ X.T'.lift Y + e.1) = X.T'.lift Y := by
    rw [add_comm, hg.index_add, hi, zero_add]
  have hd := (IndexSpread.proof X.g hg (X.g.mat *ᵥ X.T'.lift Y + e.1) 0).2.1
  rw [hx] at hd
  have hdist : X.T.placeDist (X.T.sitePlace (internalFine X Y e).1)
      (X.g.blockPlace (X.T'.lift Y)) ≤ X.g.side := by
    change X.T.placeDist (X.T.sitePlace (X.T.proj (X.g.mat *ᵥ X.T'.lift Y + e.1))) _ ≤ _
    rw [site_project_place]
    exact (place_plane_le X.T _ _).trans (by rwa [block_site_dist])
  have h₁ := place_triangle X.T (X.T.bondPlace (internalFine X Y e))
    (X.T.sitePlace (internalFine X Y e).1) (X.g.blockPlace (X.T'.lift Y))
  have h₂ := (place_plane_le X.T _ _).trans (edge_base_dist
    (X.T.lift (internalFine X Y e).1, e.2)).le
  change X.T.placeDist (X.T.bondPlace (internalFine X Y e))
    (X.T.sitePlace (internalFine X Y e).1) ≤ 1 / 2 at h₂
  apply near_transfer hY
  linarith only [h₁, h₂, hdist, hM, Nat.cast_nonneg (α := ℝ) X.M]

/-- Total long-chord budget of one block. -/
@[expose] noncomputable def meanLong (Y : G') : ℝ :=
  ∑ e ∈ internalEdges X.g, longChord (fun k => s.q (X.T.siteOf X.g X.T' Y k)) X.u e

theorem meanLong_nonneg (Y : G') : 0 ≤ meanLong X s Y := by
  unfold meanLong longChord
  exact Finset.sum_nonneg fun e _ => by split <;> positivity

theorem local_mean_error {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hm : X.IsMarked s A)
    (hu : 0 ≤ X.u) {C : ℝ}
    (hC : ∀ (n : ℕ) (g : StepGrid) (q : Lattice → Sph n) (mhat : Amb n) (u : ℝ),
      g.IsRegular A₀ → 0 ≤ u → g.IsDirection (fun k => (q k : Amb n)) mhat →
      ‖g.mean (fun k => (q k : Amb n)) - mhat‖ ≤
        256 * (g.side : ℝ) ^ 2 * u ^ 2 + C / g.side * ∑ e ∈ internalEdges g, longChord q u e)
    (Y : s.B) (hY : Y ∈ meanBlocks X s) :
    ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
      256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y := by
  classical
  have hn : X.Near s.m 9 (X.g.blockPlace (X.T'.lift Y)) := (Finset.mem_filter.mp hY).2
  exact hC n X.g (fun k => s.q (X.T.siteOf X.g X.T' Y k)) _ X.u hg hu
    (hm.direction Y Y.property (near_mono (X := X) (s := s)
      (by norm_num : (9 : ℝ) ≤ 14) _ hn))

private theorem internalFine_injOn (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (Q : Finset s.B) :
    Set.InjOn (fun p : s.B × EdgeOf Lattice => internalFine X p.1 p.2)
      (↑(Q ×ˢ internalEdges X.g) : Set (s.B × EdgeOf Lattice)) := by
  classical
  intro p hp q hq he
  have hp' : p.2.1 ∈ X.g.block :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1).1
  have hq' : q.2.1 ∈ X.g.block :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1).1
  let E := ObsEnergy.blockSiteEquiv hg hc
  have hE : E (p.1.val, ⟨p.2.1, hp'⟩) = E (q.1.val, ⟨q.2.1, hq'⟩) := by
    simp only [E, ObsEnergy.blockSiteEquiv_apply]
    exact congrArg (fun e : EdgeOf G => e.1) he
  have h' := E.injective hE
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h')
  · apply Prod.ext
    · exact congrArg (fun p : G' × X.g.block => p.2.val) h'
    · exact congrArg (fun e : EdgeOf G => e.2) he

theorem sum_meanLong_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hm : X.IsMarked s A) (hu : 0 ≤ X.u)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) :
    ∑ Y ∈ meanBlocks X s, meanLong X s Y ≤
      ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖ := by
  classical
  let P : Finset (s.B × EdgeOf Lattice) := meanBlocks X s ×ˢ internalEdges X.g
  let inj (p : s.B × EdgeOf Lattice) := internalFine X p.1 p.2
  let P' := P.filter fun p => X.u < ‖X.T.diff s.q (inj p)‖
  let J := longMarked X s
  have hsub : P'.image inj ⊆ J.image Subtype.val := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp', hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hY, he'⟩ := Finset.mem_product.mp hp'
    have hn : X.Near s.m 9 (X.g.blockPlace (X.T'.lift p.1)) := (Finset.mem_filter.mp hY).2
    have hnear := block_edge_near X s hg hM p.1 hn he'
    have hmem := placed_fine hg hc hP hM (inj p) (near_mono (X := X) (s := s)
      (by norm_num : (14 : ℝ) ≤ 30) _ hnear)
    let f : X.edges s.B := ⟨inj p, hmem⟩
    have hf : f ∈ J := by
      simp only [J, longMarked, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fine_marked_of_long X s A hm hu f hnear hl, hl⟩
    exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hinj : Set.InjOn inj (↑P' : Set (s.B × EdgeOf Lattice)) := by
    apply (internalFine_injOn X s hg hc (meanBlocks X s)).mono
    exact Finset.filter_subset _ _
  calc
    _ = ∑ p ∈ P, (if X.u < ‖X.T.diff s.q (inj p)‖ then ‖X.T.diff s.q (inj p)‖ else 0) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro Y _
      unfold meanLong
      apply Finset.sum_congr rfl
      intro e _
      simp only [longChord, internalFine_chord, inj]
    _ = ∑ p ∈ P', ‖X.T.diff s.q (inj p)‖ := by rw [Finset.sum_filter]
    _ = ∑ e ∈ P'.image inj, ‖X.T.diff s.q e‖ := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ e ∈ J.image Subtype.val, ‖X.T.diff s.q e‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ = _ := by rw [Finset.sum_image Subtype.val_injective.injOn]

end SigmaModel.EnergyLowerAt
