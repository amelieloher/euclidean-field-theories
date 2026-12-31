module

public import SigmaModel.Proofs.Exp.SquareSymmetry.MarkTests

/-! Optional factors and selected products (L1445–L1486, L1752). -/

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

theorem att_sym (P : Finset Lattice) :
    (X).att s' (regionMap h P) = (X).att s P := by
  classical
  have hreg : regionMap h P = @Finset.image _ _ instDecidableEqLattice (symMap h) P := by
    ext x
    simp only [regionMap,Finset.mem_map,Finset.mem_image,Equiv.toEmbedding_apply]
    rfl
  have hw : wide D.g Periods.plane D.M 10 (regionMap h P) =
      @Finset.image _ _ instDecidableEqLattice (symMap h) (wide D.g Periods.plane D.M 10 P) := by
    rw [hreg]
    convert wide_sym D.g h D.M 10 P using 2
    ext y
    simp only [Finset.mem_image]
  unfold StepOn.att
  rw [Finset.prod_filter,show (X).free (s').B (s').m = ((X).free s.B s.m).map
    (v).toEmbedding from free_sym X h J.lawful J.compatible rfl rfl s.B s.m,
    Finset.prod_map,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro x _
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  have hm : D.g.index (D.g.symSite h x) ∈ wide D.g Periods.plane D.M 10 (regionMap h P) ↔
      D.g.index x ∈ wide D.g Periods.plane D.M 10 P := by
    rw [hw,index_sym J.lawful h J.compatible]
    simp only [Finset.mem_image,hi.eq_iff,exists_eq_right]
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  have hm' : (X).T.blockOf (X).g (X).T' ((v).toEmbedding x) ∈
      wide (X).g (X).T' (X).M 10 (regionMap h P) ↔
      (X).T.blockOf (X).g (X).T' x ∈ wide (X).g (X).T' (X).M 10 P := hm
  exact if_congr hm' (congrArg (X).cutB (turnSq_sym J s x)) rfl

theorem chartFactor_sym (o : Lattice) :
    (∏ x ∈ ((X).free (s').B (s').m).filter (fun x =>
      Periods.plane.blockOf D.g Periods.plane x = symMap h o ∧
        ¬ (X).Near (s').m 14 (Periods.plane.sitePlace x)),
      (X).cutA ((X).turnSq (s').V (s').q x)) =
    ∏ x ∈ ((X).free s.B s.m).filter (fun x =>
      Periods.plane.blockOf D.g Periods.plane x = o ∧
        ¬ (X).Near s.m 14 (Periods.plane.sitePlace x)),
      (X).cutA ((X).turnSq s.V s.q x) := by
  classical
  rw [Finset.prod_filter,show (X).free (s').B (s').m = ((X).free s.B s.m).map
    (v).toEmbedding from free_sym X h J.lawful J.compatible rfl rfl s.B s.m,
    Finset.prod_map,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro x _
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  change (if D.g.index (D.g.symSite h x) = symMap h o ∧
    ¬ (X).Near (s').m 14 (Periods.plane.sitePlace (D.g.symSite h x)) then
      (X).cutA ((X).turnSq (s').V (s').q (D.g.symSite h x)) else 1) = _
  have hm : (D.g.index (D.g.symSite h x) = symMap h o ∧
      ¬ (X).Near (s').m 14 (Periods.plane.sitePlace (D.g.symSite h x))) ↔
      (D.g.index x = o ∧ ¬ (X).Near s.m 14 (Periods.plane.sitePlace x)) := by
    rw [index_sym J.lawful h J.compatible,hi.eq_iff,nearSite_sym J s]
  exact if_congr hm (congrArg (X).cutA (turnSq_sym J s x)) rfl

end SigmaModel.ExpSquareSymmetry
