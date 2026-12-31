module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateEnergy
public import SigmaModel.Proofs.Exp.SquareSymmetry.GeometryFactors

/-! Local exponent and compulsory factors in WeightSquareSymmetry (L1433–L1456, L1752). -/

public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h

theorem coord_state_sym :
    (X).coord (s').V (s').q = (X).coord s.V s.q ∘ (v).symm := by
  funext x
  obtain ⟨y,rfl⟩ := (v).surjective x
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact coord_sym (F := F) (K := K) J s y

theorem rowFar_sym (r : RowOf Lattice ⊕ Lattice) :
    (X).rowFar s' (rowEquiv D.g h r) = (X).rowFar s r := by
  simp only [StepOn.rowFar,StepOn.rowRest,StepOn.rowStat,phys_sym J s,
    coord_state_sym (F := F) (K := K) J s,affineAt_sym J s,resid_sym J s,
    row_norm,(G).rowPlace_sym,beyond_sym J s]

theorem bondFar_sym (f : Periods.plane.bondsIn s.B) :
    (X).bondFar s' ((G).coarseEdgeEquiv s.B f) = (X).bondFar s f := by
  have he := state_quad (F := F) (K := K) J s
  let Q := (X).quad s.B s.q s.V
  let Q' := (X).quad (s').B (s').q (s').V
  let f' : Periods.plane.bondsIn (s').B := (G).coarseEdgeEquiv s.B f
  have hU : Q'.U f' = Q.U f := he.U f
  have hZ : Q'.Z f' = Q.Z f := he.Z f
  have hN (i : Fin 2) : Q'.N (.inl (i,f')) = Q.N (.inl (i,f)) :=
    he.N (.inl (i,f))
  change (X).beyond (s').m 5 (D.g.coarsePlace (symEdge h f.val))
      (Q'.U f' + Q'.Z f' + ∑ i, Q'.N (.inl (i,f'))) =
    (X).beyond s.m 5 (D.g.coarsePlace f.val) (Q.U f + Q.Z f + ∑ i, Q.N (.inl (i,f)))
  rw [hU,hZ,coarsePlace_sym D.g h J.compatible,beyond_sym J s]
  simp only [hN]

theorem plaquetteFar_sym (Y : Periods.plane.plaquettesIn s.B) :
    (X).plaquetteFar s' ((G).faceEquiv s.B Y) = (X).plaquetteFar s Y := by
  have he := state_quad (F := F) (K := K) J s
  let Y' : Periods.plane.plaquettesIn (s').B := (G).faceEquiv s.B Y
  have hN : ((X).quad (s').B (s').q (s').V).N (.inr Y') =
      ((X).quad s.B s.q s.V).N (.inr Y) := he.N (.inr Y)
  change (X).beyond (s').m 5 (D.g.plaquettePlace (plaquetteEquiv h Y))
    (((X).quad (s').B (s').q (s').V).N (.inr Y')) = _
  rw [hN,plaquettePlace_sym D.g h J.compatible,beyond_sym J s]
  rfl

private theorem locExp_edges_sym (o : Lattice) :
    (∑ e ∈ (X).edges (s').B, endWeight D.g Periods.plane Periods.plane e (symMap h o) *
      ∑ i, (X).rowFar s' (.inl (i,e))) =
    ∑ e ∈ (X).edges s.B, endWeight D.g Periods.plane Periods.plane e o *
      ∑ i, (X).rowFar s (.inl (i,e)) := by
  rw [show (X).edges (s').B = ((X).edges s.B).map (fineBond D.g h).toEmbedding from
    edges_sym X h J.lawful J.compatible rfl rfl s.B, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  change endWeight D.g Periods.plane Periods.plane (D.g.symBond h e) (symMap h o) * _ = _
  rw [endWeight_sym J]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact rowFar_sym (F := F) (K := K) J s (.inl (i,e))

private theorem locExp_block_sym (o : Lattice) :
    (∑ Y ∈ @Finset.filter Lattice (fun Y => Y = symMap h o) (fun _ => Classical.propDecidable _)
        (s').B, (X).rowFar s' (.inr Y)) =
      ∑ Y ∈ @Finset.filter Lattice (fun Y => Y = o) (fun _ => Classical.propDecidable _)
        s.B, (X).rowFar s (.inr Y) := by
  classical
  simp only [Finset.sum_filter]
  rw [show (s').B = regionMap h s.B from rfl,regionMap,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro Y _
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  simp only [show (coarseSite h).toEmbedding Y = symMap h Y from rfl]
  by_cases hy : Y = o
  · subst Y
    simp only [ite_true]
    exact rowFar_sym (F := F) (K := K) J s (.inr o)
  · have hy' : symMap h Y ≠ symMap h o := fun he => hy (hi he)
    simp only [hy,hy',ite_false]

private theorem locExp_bonds_sym (o : Lattice) :
    (∑ f : Periods.plane.bondsIn (s').B, coarseEndWeight Periods.plane f.val (symMap h o) *
      (X).bondFar s' f) =
      ∑ f : Periods.plane.bondsIn s.B, coarseEndWeight Periods.plane f.val o * (X).bondFar s f := by
  let e : Periods.plane.bondsIn s.B ≃ Periods.plane.bondsIn (s').B :=
    (G).coarseEdgeEquiv s.B
  symm
  apply Fintype.sum_equiv e
  intro f
  symm
  change coarseEndWeight Periods.plane (symEdge h f.val) (symMap h o) * _ = _
  rw [coarseEndWeight_sym]
  exact congrArg (fun z => coarseEndWeight Periods.plane f.val o * z)
    (bondFar_sym (F := F) (K := K) J s f)

private theorem locExp_plaquettes_sym (o : Lattice) :
    (∑ Y : Periods.plane.plaquettesIn (s').B, cornerWeight Periods.plane Y.val (symMap h o) *
      (X).plaquetteFar s' Y) =
      ∑ Y : Periods.plane.plaquettesIn s.B, cornerWeight Periods.plane Y.val o *
        (X).plaquetteFar s Y := by
  let e : Periods.plane.plaquettesIn s.B ≃ Periods.plane.plaquettesIn (s').B :=
    (G).faceEquiv s.B
  symm
  apply Fintype.sum_equiv e
  intro Y
  symm
  change cornerWeight Periods.plane (plaquetteEquiv h Y.val) (symMap h o) * _ = _
  rw [cornerWeight_sym]
  exact congrArg (fun z => cornerWeight Periods.plane Y.val o * z)
    (plaquetteFar_sym (F := F) (K := K) J s Y)

theorem locExp_sym (o : Lattice) :
    (X).locExp s' (symMap h o) = (X).locExp s o := by
  classical
  simp only [StepOn.locExp, Finset.sum_filter]
  have hb := locExp_block_sym (F := F) (K := K) J s o
  simp only [Finset.sum_filter] at hb
  rw [locExp_edges_sym J s,hb,locExp_bonds_sym J s,locExp_plaquettes_sym J s]
  congr 1
  rw [show (X).free (s').B (s').m = ((X).free s.B s.m).map (v).toEmbedding from
    free_sym X h J.lawful J.compatible rfl rfl s.B s.m,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  change (if D.g.index (D.g.symSite h x) = symMap h o then
      (X).beyond (s').m 14 (Periods.plane.sitePlace (D.g.symSite h x))
        (Real.log (inner ℝ ((X).parent (s').V (D.g.symSite h x) : Amb n)
          ((s').q (D.g.symSite h x) : Amb n))) else 0) = _
  have hm : D.g.index (D.g.symSite h x) = symMap h o ↔ D.g.index x = o := by
    rw [index_sym J.lawful h J.compatible,hi.eq_iff]
  apply if_congr hm
  · rw [sitePlace_sym,beyond_sym J s,parent_sym J s,stateq]
  · rfl

end SigmaModel.ExpSquareSymmetry
