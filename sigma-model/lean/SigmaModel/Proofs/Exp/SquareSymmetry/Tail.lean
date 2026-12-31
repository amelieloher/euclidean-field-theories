module

public import SigmaModel.Proofs.Exp.SquareSymmetry.GeometryFactors
public import SigmaModel.Proofs.Exp.SquareSymmetry.Blocks
public import SigmaModel.Proofs.Exp.SquareSymmetry.StateReadouts

/-! Retained paths and old terms for WeightSquareSymmetry (L1463–L1468, L1752). -/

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
local notation "b" => fineBond D.g h
local notation "v'" => coarseSite h
local notation "b'" => coarseBond h

omit J in
private theorem planeLift (x : Lattice) : Periods.plane.lift x = x := rfl

omit J in
private theorem planeImage (P : Finset Lattice) [DecidableEq Lattice] :
    P.image Periods.plane.proj = P := by
  ext x
  simp only [Finset.mem_image]
  change (∃ y ∈ P, y = x) ↔ x ∈ P
  simp

omit J in
private theorem planeProjEdge (e : EdgeOf Lattice) : Periods.plane.projEdge e = e := rfl

theorem tailInSummand_sym (P : Finset Lattice) (e : EdgeOf Lattice)
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    (X).tailInSummand s' (regionMap h P) (D.g.symBond h e)
      (D.g.symBond h f.1, D.g.symBond h f.2) = (X).tailInSummand s P e f := by
  classical
  have hi : Function.Injective (fun P : Finset Lattice => P.map (v').toEmbedding) :=
    Finset.map_injective _
  simp only [StepOn.tailInSummand,planeLift,planeImage,planeProjEdge,Prod.eta,
    bondPathSites_sym,← Finset.map_union,blocksOf_sym J,regionMap,hi.eq_iff,
    fine_edgePlace_sym,placeMap_dist,J.raw.root,stateFineDiff]
  split_ifs with hc
  · simp only [real_inner_smul_left,real_inner_smul_right]
    calc
      _ = (sign h e * sign h e) * (sign h f.1 * sign h f.1) *
          (sign h f.2 * sign h f.2) * (D.O.root e f.1 * D.O.root e f.2 *
            inner ℝ (Periods.plane.diff s.q f.1) (Periods.plane.diff s.q f.2)) := by ring
      _ = _ := by simp [sign_sq]
  · rfl

theorem tailOutSummand_sym (P : Finset Lattice) (e : EdgeOf Lattice)
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    (X).tailOutSummand s' (regionMap h P) (symEdge h e)
      (symEdge h f.1,symEdge h f.2) = (X).tailOutSummand s P e f := by
  classical
  have hi : Function.Injective (fun P : Finset Lattice => P.map (v').toEmbedding) :=
    Finset.map_injective _
  simp only [StepOn.tailOutSummand,planeLift,planeImage,planeProjEdge,Prod.eta,
    coarse_bondPathSites_sym,← Finset.map_union,regionMap,hi.eq_iff,
    coarsePlace_sym D.g h J.compatible,placeMap_dist,J.raw.root',stateCoarseDiff]
  split_ifs with hc
  · simp only [real_inner_smul_left,real_inner_smul_right]
    calc
      _ = (sign h e * sign h e) * (sign h f.1 * sign h f.1) *
          (sign h f.2 * sign h f.2) * (D.O.root' e f.1 * D.O.root' e f.2 *
            inner ℝ (Periods.plane.diff s.V f.1) (Periods.plane.diff s.V f.2)) := by ring
      _ = _ := by simp [sign_sq]
  · rfl

omit J in
theorem hasOutput_sym' : hasOutput (s').m ↔ hasOutput s.m := by
  unfold hasOutput
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨e,rfl⟩ := (b').surjective f
    change markEquiv D.g h (.inr (.inr e)) ∈ s.m.map (markEquiv D.g h).toEmbedding at hf
    exact ⟨e,by simpa using hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨symEdge h f,Finset.mem_map.mpr ⟨.inr (.inr f),hf,rfl⟩⟩

theorem tailIn_sym (o : Lattice) (P : Finset Lattice) :
    (X).tailIn s' (symMap h o) (regionMap h P) = (X).tailIn s o P := by
  unfold StepOn.tailIn
  rw [show (X).edges (s').B = ((X).edges s.B).map (b).toEmbedding from
    edges_sym X h J.lawful J.compatible rfl rfl s.B,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  have ht : (∑' f, (X).tailInSummand s' (regionMap h P) (D.g.symBond h e) f) =
      ∑' f, (X).tailInSummand s P e f := by
    rw [← ((b).prodCongr b).tsum_eq]
    exact tsum_congr fun f => tailInSummand_sym (F := F) (K := K) J s P e f
  change endWeight D.g Periods.plane Periods.plane (D.g.symBond h e) (symMap h o) *
    (Periods.plane.mask D.S.rStar D.u (s').q (D.g.symBond h e) / 2) *
    (∑' f, (X).tailInSummand s' (regionMap h P) (D.g.symBond h e) f) = _
  rw [ht,stateFineMask s,endWeight_sym J]

theorem tailOut_sym (o : Lattice) (P : Finset Lattice) :
    (X).tailOut s' (symMap h o) (regionMap h P) = (X).tailOut s o P := by
  unfold StepOn.tailOut
  rw [show (s').B = regionMap h s.B from rfl,(G).coarseBonds,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  have ht : (∑' f, (X).tailOutSummand s' (regionMap h P) (symEdge h e) f) =
      ∑' f, (X).tailOutSummand s P e f := by
    rw [← ((b').prodCongr b').tsum_eq]
    exact tsum_congr fun f => tailOutSummand_sym (F := F) (K := K) J s P e f
  change coarseEndWeight Periods.plane (symEdge h e) (symMap h o) *
    ((if hasOutput (s').m then Periods.plane.mask D.S.rStar D.u' (s').V
      (symEdge h e) else 1) / 2) *
    (∑' f, (X).tailOutSummand s' (regionMap h P) (symEdge h e) f) = _
  rw [ht,stateCoarseMask s,coarseEndWeight_sym]
  exact congrArg (fun z => coarseEndWeight Periods.plane e o * (z / 2) *
    ∑' f, (X).tailOutSummand s P e f) (if_congr (hasOutput_sym' s) rfl rfl)

end SigmaModel.ExpSquareSymmetry
