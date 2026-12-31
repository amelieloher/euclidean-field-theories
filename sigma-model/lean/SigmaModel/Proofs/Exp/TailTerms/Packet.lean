module

public import SigmaModel.Proofs.Exp.TailTerms.Site
public import SigmaModel.Proofs.Exp.TailTerms.Series
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Fine and coarse kinetic indices (L1463–L1466, L1640)
-/

public section

namespace SigmaModel.ExpTail

open Classical
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A plane-edge root lifted from its own grid. -/
@[expose] def liftEdge (T : Periods G) (e : EdgeOf G) : EdgeOf Lattice := (T.lift e.1,e.2)

@[expose] noncomputable def pairPath (e : EdgeOf Lattice) (d : Displacements) : Finset Lattice :=
  bondPathSites e (atRoot e d.1) ∪ bondPathSites e (atRoot e d.2)

@[expose] noncomputable def pathKey (T : Periods G) (p : G → G') (e : EdgeOf G)
    (d : Displacements) : Finset G' := (pairPath (liftEdge T e) d).image (p ∘ T.proj)

@[expose] noncomputable def projPair (T : Periods G) (e : EdgeOf G) (d : Displacements) :
    EdgeOf G × EdgeOf G :=
  (T.projEdge (atRoot (liftEdge T e) d.1), T.projEdge (atRoot (liftEdge T e) d.2))

omit [AddCommGroup G'] in
theorem pathKey_card (T : Periods G) (p : G → G') (e : EdgeOf G)
    (d : Displacements) : (pathKey T p e d).card ≤ 8*pairLength d := by
  unfold pathKey pairPath
  apply Finset.card_image_le.trans
  have h := path_pair_card (liftEdge T e) (atRoot (liftEdge T e) d.1)
    (atRoot (liftEdge T e) d.2)
  simpa [atRoot,pairLength] using h

omit [AddCommGroup G'] in
theorem pathKey_root (T : Periods G) (p : G → G') (e : EdgeOf G)
    (d : Displacements) : p e.1 ∈ pathKey T p e d := by
  refine Finset.mem_image.mpr ⟨T.lift e.1, (pair_endpoints (liftEdge T e) _ _).1, ?_⟩
  simp [T.proj_lift]

omit [AddCommGroup G'] in
theorem pathKey_tip (T : Periods G) (p : G → G') (e : EdgeOf G)
    (d : Displacements) : p (T.tip e) ∈ pathKey T p e d := by
  refine Finset.mem_image.mpr ⟨T.lift e.1 + unitStep e.2,
    (pair_endpoints (liftEdge T e) _ _).2.1, ?_⟩
  simp [Periods.tip,Periods.step,T.proj_lift]

theorem projPair_mem (T : Periods G) (e : EdgeOf G) (d : Displacements) :
    projPair T e d ∈ (T.bondsIn (pathKey T id e d)) ×ˢ (T.bondsIn (pathKey T id e d)) := by
  have h := pair_endpoints (liftEdge T e) (atRoot (liftEdge T e) d.1)
    (atRoot (liftEdge T e) d.2)
  simp only [Finset.mem_product,Periods.bondsIn,Finset.mem_filter,Finset.mem_univ,and_true]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    apply Finset.mem_image.mpr
  · exact ⟨_,h.2.2.1,rfl⟩
  · exact ⟨_,h.2.2.2.1,by simp [projPair,Periods.projEdge,Periods.tip,Periods.step]⟩
  · exact ⟨_,h.2.2.2.2.1,rfl⟩
  · exact ⟨_,h.2.2.2.2.2,by simp [projPair,Periods.projEdge,Periods.tip,Periods.step]⟩

theorem fine_pathKey_conn (g : StepGrid) (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (e : EdgeOf G) (d : Displacements) :
    T'.Connected (pathKey T (T.blockOf g T') e d) := by
  unfold pathKey pairPath
  rw [← Finset.image_image]
  exact fine_path_connected T T' g hg hc _ _ _

theorem coarse_pathKey_conn (T : Periods G) (e : EdgeOf G) (d : Displacements) :
    T.Connected (pathKey T id e d) := by
  unfold pathKey pairPath
  simpa only [Function.id_comp] using coarse_path_connected T _ _ _

@[expose] noncomputable def fineRoots (g : StepGrid) (T : Periods G) (T' : Periods G')
    (P : Finset G') : Finset (EdgeOf G) :=
  (sitesOf g T T' P) ×ˢ Finset.univ

theorem fineRoots_mem (g : StepGrid) (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (P : Finset G') (e : EdgeOf G) :
    e ∈ fineRoots g T T' P ↔ T.blockOf g T' e.1 ∈ P := by
  simp only [fineRoots,Finset.mem_product,Finset.mem_univ,and_true,sitesOf,Finset.mem_biUnion]
  constructor
  · rintro ⟨Y,hY,he⟩
    obtain ⟨k,hk,h⟩ := Finset.mem_image.mp he
    rw [← h,Periods.siteOf,block_project g T T' hg hc]
    rw [show g.mat *ᵥ T'.lift Y+k = k+g.mat *ᵥ T'.lift Y by abel,hg.index_add]
    have hki : g.index k = 0 := (Finset.mem_filter.mp hk).2
    rw [hki,zero_add,T'.proj_lift]
    exact hY
  · intro he
    let z := T.lift e.1
    let i := g.index z
    let k := z-g.mat *ᵥ i
    refine ⟨T'.proj i,he,Finset.mem_image.mpr ⟨k,ObsEnergy.offset_mem hg _,?_⟩⟩
    have hp := ObsTorus.base_project (T := T) (T' := T') hc i
    unfold Periods.siteOf at hp ⊢
    rw [add_zero] at hp
    rw [map_add,hp]
    dsimp [k,z]
    rw [map_sub,T.proj_lift]
    abel

theorem fineRoots_card (g : StepGrid) (T : Periods G) (T' : Periods G')
    (P : Finset G') : (fineRoots g T T' P).card ≤ (2*g.block.card)*P.card := by
  rw [fineRoots,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have h := Finset.card_biUnion_le_card_mul P
    (fun Y => g.block.image (T.siteOf g T' Y)) g.block.card
    (fun _ _ => Finset.card_image_le)
  unfold sitesOf
  exact (Nat.mul_le_mul_right 2 h).trans_eq (by ring)

/-- Radius and coefficient envelope common to both grids. -/
@[expose] noncomputable def pairAmplitude (B c : ℝ) (M side : ℕ) : ℝ :=
  B^2 * Real.exp (4*c) * Real.exp (-c*M/(8000000*side))

theorem omitted_coeff (g : StepGrid) (hg : g.IsLawful) (M : ℕ)
    (R : EdgeOf Lattice → EdgeOf Lattice → ℝ) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (h : KernelLe (fun e f => euclNorm (e.1 - f.1)) c R B B)
    (e : EdgeOf Lattice) (d : Displacements) (coarse : Bool)
    (ht : ¬ ((if coarse then placeDist (g.coarsePlace e) (g.coarsePlace (atRoot e d.1))
      else placeDist (edgePlace e) (edgePlace (atRoot e d.1))) ≤ cutRange M ∧
      (if coarse then placeDist (g.coarsePlace e) (g.coarsePlace (atRoot e d.2))
      else placeDist (edgePlace e) (edgePlace (atRoot e d.2))) ≤ cutRange M)) :
    |R e (atRoot e d.1) * R e (atRoot e d.2)| ≤
      pairAmplitude B c M g.side * Real.exp (-(c/4)*pairLength d) := by
  refine (coeff_bound R hc hB h e d).trans ?_
  unfold pairAmplitude
  rw [mul_assoc (B^2 * Real.exp (4*c)), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have hs : (0:ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hh := omitted_length g hg M e d coarse ht
  have hdiv : (M:ℝ)/(8000000*g.side) ≤ (pairLength d:ℝ)/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hn := mul_le_mul_of_nonneg_left hdiv hc.le
  rw [show -c*(M:ℝ)/(8000000*g.side) = - (c*(M/(8000000*g.side))) by ring]
  linarith

end SigmaModel.ExpTail
