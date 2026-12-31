module

public import SigmaModel.Proofs.Exp.KineticExponent.Regroup
public import SigmaModel.Proofs.Exp.KineticExponent.Squares
import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Loc.Near.FrozenMasks
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Full and truncated kinetic rows (L1463–L1466)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

private def planeEquiv : Site 0 0 ≃ Lattice where
  toFun := toLattice
  invFun := toPlane
  left_inv := by rintro ⟨x, y⟩; rfl
  right_inv := LocSiteSums.toLattice_toPlane

theorem root_abs {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (h : O.IsBounded g c B) (hc : 0 ≤ c) :
    (∀ e, Summable (fun f => ‖O.root e f‖)) ∧
      ∀ e, Summable (fun f => ‖O.root' e f‖) :=
  ⟨(ObsFold.AbsBound.of_weighted hc (fun _ _ => ObsTorus.euclNorm_nonneg _) h.root).row,
    (ObsFold.AbsBound.of_weighted hc (fun _ _ => ObsTorus.euclNorm_nonneg _) h.root').row⟩

variable {G : Type} [AddCommGroup G] {n : ℕ}
variable (T : Periods G) (q : Config G n)

theorem root_vector_abs (r : EdgeOf Lattice → ℝ) (hr : Summable (fun f => ‖r f‖)) :
    Summable (fun f => ‖r f • T.diff q (T.projEdge f)‖) := by
  refine (hr.mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun f => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (LocSiteSums.chord_le_two T q _) (norm_nonneg _)

theorem apply_root (ε : ℕ → EdgeCoef) (c d R : ℝ) (i : ℕ) (e : EdgeOf G)
    (h : Summable (fun f => ‖edgeKer (ε i) (T.lift e.1, e.2) f‖)) :
    (StepGeometry.ofRoots c d R ε).apply i (bondDiff (T.extend q)) (T.liftBond e) =
      ∑' f, edgeKer (ε i) (T.lift e.1, e.2) f • T.diff q (T.projEdge f) := by
  let E := Equiv.prodCongr (planeEquiv.trans (Equiv.addLeft (T.lift e.1)))
    (Equiv.refl (Fin 2))
  have hs := root_vector_abs T q _ h
  rw [← E.tsum_eq _]
  change _ = ∑' p, ((fun f => edgeKer (ε i) (T.lift e.1, e.2) f •
    T.diff q (T.projEdge f)) ∘ E) p
  rw [(hs.of_norm.comp_injective E.injective).tsum_prod]
  unfold StepGeometry.apply
  apply tsum_congr
  intro y
  rw [tsum_fintype]
  apply sum_congr rfl
  intro ν _
  rw [LocNear.plane_chord]
  have h₁ : (T.lift e.1 + toLattice y) - T.lift e.1 = toLattice y := by abel
  simp [E, planeEquiv, edgeKer, StepGeometry.ofRoots, Periods.liftBond,
    Periods.projEdge, LocSiteSums.toLattice_add, LocSiteSums.toLattice_toPlane, h₁]

theorem fold_root [Fintype G] (r : EdgeOf Lattice → ℝ) (keep : EdgeOf Lattice → Prop)
    (hr : Summable (fun f => ‖r f‖)) :
    (∑ j : EdgeOf G, (∑' f : {f // T.projEdge f = j},
        if keep f.val then r f.val else 0) • T.diff q j) =
      ∑' f, if keep f then r f • T.diff q (T.projEdge f) else 0 := by
  let a := fun f => if keep f then r f else 0
  have ha : Summable (fun f => ‖a f‖) := hr.of_nonneg_of_le (fun _ => norm_nonneg _) (by
    intro f
    dsimp [a]
    split_ifs <;> simp)
  have hv := (root_vector_abs T q a ha).of_norm
  rw [sum_fold_smul a T.projEdge (T.diff q) ha hv]
  apply tsum_congr
  intro f
  dsimp [a]
  split_ifs <;> simp

private theorem keyed_square {I J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : I → E)
    (hv : Summable (fun i => ‖v i‖)) (keep : I → Prop) (key : I × I → J) :
    (∑ j : J, ∑' f : I × I,
      if key f = j ∧ ¬ (keep f.1 ∧ keep f.2) then inner ℝ (v f.1) (v f.2) else 0) =
      ‖∑' f, v f‖ ^ 2 - ‖∑' f, if keep f then v f else 0‖ ^ 2 := by
  let w := fun f : I × I =>
    if keep f.1 ∧ keep f.2 then 0 else inner ℝ (v f.1) (v f.2)
  have hw' : Summable (fun f => ‖w f‖) := by
    refine (inner_pair_summable v hv).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro f
    dsimp [w]
    split_ifs <;> simp
  have hw : Summable w := hw'.of_norm
  rw [square_tail v hv keep, ← sum_tsum_by_key w key hw]
  apply sum_congr rfl
  intro j _
  apply tsum_congr
  intro f
  by_cases hj : key f = j <;> by_cases hk : keep f.1 ∧ keep f.2 <;> simp [w, hj, hk]

theorem root_tail_by_key {J : Type*} [Fintype J] (r : EdgeOf Lattice → ℝ)
    (keep : EdgeOf Lattice → Prop) (key : EdgeOf Lattice × EdgeOf Lattice → J)
    (hr : Summable (fun f => ‖r f‖)) :
    (∑ j : J, ∑' f : EdgeOf Lattice × EdgeOf Lattice,
        if key f = j ∧ ¬ (keep f.1 ∧ keep f.2) then r f.1 * r f.2 *
          inner ℝ (T.diff q (T.projEdge f.1)) (T.diff q (T.projEdge f.2)) else 0) =
      ‖∑' f, r f • T.diff q (T.projEdge f)‖ ^ 2 -
        ‖∑' f, if keep f then r f • T.diff q (T.projEdge f) else 0‖ ^ 2 := by
  let v := fun f => r f • T.diff q (T.projEdge f)
  have hv := root_vector_abs T q r hr
  change _ = ‖∑' f, v f‖ ^ 2 - ‖∑' f, if keep f then v f else 0‖ ^ 2
  rw [← keyed_square v hv keep key]
  apply sum_congr rfl
  intro j _
  apply tsum_congr
  intro f
  split_ifs
  · dsimp [v]
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  · rfl
end SigmaModel.KineticExponentIdentity
