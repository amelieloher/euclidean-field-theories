module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateKernels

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

theorem within_sym (t : ℝ) (x : Lattice) (w : ℝ) :
    (X).within (s').m t (placeMap D.g h x) w = (X).within s.m t x w :=
  if_congr ((G).near s.m t x) rfl rfl

theorem beyond_sym (t : ℝ) (x : Lattice) (w : ℝ) :
    (X).beyond (s').m t (placeMap D.g h x) w = (X).beyond s.m t x w :=
  if_congr ((G).near s.m t x) rfl rfl

theorem endWeight_sym (e : EdgeOf Lattice) (o : Lattice) :
    endWeight D.g Periods.plane Periods.plane (D.g.symBond h e) (symMap h o) =
      endWeight D.g Periods.plane Periods.plane e o := by
  apply (fineMove D.g h).endWeight_move (T' := Periods.plane) (g := D.g)
    (f' := coarseSite h) (index_sym J.lawful h J.compatible)

omit J in
theorem coarseEndWeight_sym (h : Code) (f : EdgeOf Lattice) (o : Lattice) :
    coarseEndWeight Periods.plane (symEdge h f) (symMap h o) =
      coarseEndWeight Periods.plane f o :=
  (coarseMove h).coarseWeight_move o f

omit J in
private theorem corners_weight (Y o : Lattice) :
    cornerWeight Periods.plane Y o = (∑ x ∈ corners Y, if x = o then (1 : ℝ) else 0) / 4 := by
  classical
  have he : corners Y =
      ({Y, Y + unitStep 0, Y + unitStep 1, Y + unitStep 0 + unitStep 1} : Finset Lattice) := by
    ext x
    simp only [corners,Finset.mem_insert,Finset.mem_singleton]
  rw [he]
  unfold cornerWeight
  have hstep (i : Fin 2) : Periods.plane.step i = unitStep i := rfl
  rw [Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
  · simp only [hstep]
    split_ifs <;> norm_num
  all_goals
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    repeat' constructor
    all_goals
      intro he
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      simp [unitStep] at h0 h1

omit J in
theorem cornerWeight_sym (h : Code) (Y o : Lattice) :
    cornerWeight Periods.plane (plaquetteEquiv h Y) (symMap h o) =
      cornerWeight Periods.plane Y o := by
  rw [corners_weight,corners_weight,corners_sym,Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change (if symMap h x = symMap h o then (1 : ℝ) else 0) = _
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  exact if_congr hi.eq_iff rfl rfl

omit J in
theorem row_norm (h : Code) (r : RowOf Lattice ⊕ Lattice) (w : Amb n) :
    ‖rowSign h r • w‖ = ‖w‖ := by
  cases r <;> simp [rowSign,sign_norm]

end SigmaModel.ExpSquareSymmetry
