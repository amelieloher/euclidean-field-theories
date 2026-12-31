module
public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Summing weighted site and edge profiles in P2:L2425–2428. -/

public section

namespace SigmaModel.PredSup

open SigmaModel.Pred
open ObsLoads

theorem edge_sum_le (F : Edge → ℝ) (hF : ∀ e, 0 ≤ F e) {R : ℝ}
    (h : ∀ j, Summable (fun x => F (x,j)) ∧ (∑' x, F (x,j)) ≤ R) :
    Summable F ∧ (∑' e, F e) ≤ 2 * R := by
  let p : Fin 2 × Lattice ≃ Edge := Equiv.prodComm (Fin 2) Lattice
  have hp : Summable (fun t : Fin 2 × Lattice => F (p t)) :=
    (summable_prod_of_nonneg (fun t => hF (p t))).2
      ⟨fun j => (h j).1, (hasSum_fintype _).summable⟩
  refine ⟨p.summable_iff.mp hp, ?_⟩
  rw [← p.tsum_eq F, hp.tsum_prod, tsum_fintype]
  calc
    _ ≤ ∑ _j : Fin 2, R := Finset.sum_le_sum fun j _ => (h j).2
    _ = _ := by simp

theorem summable_step_exp {r : ℝ} (hr : 0 < r) :
    Summable (fun x : Lattice => Real.exp (-r * stepNorm x)) := by
  apply (DriftMapFold.summable_lattice_exp hr).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le)
  intro x
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (euclNorm_le_stepNorm x) (by linarith)

theorem translate_sum {F : Lattice → ℝ} (hF : Summable F) (x : Lattice) :
    Summable (fun y => F (y-x)) ∧ (∑' y, F (y-x)) = ∑' y, F y := by
  exact ⟨(Equiv.subRight x).summable_iff.mpr hF, (Equiv.subRight x).tsum_eq F⟩

theorem translated_neg_sum {F : Lattice → ℝ} (hF : Summable F) (x : Lattice) :
    Summable (fun y => F (x-y)) ∧ (∑' y, F (x-y)) = ∑' y, F y := by
  exact ⟨(Equiv.subLeft x).summable_iff.mpr hF, (Equiv.subLeft x).tsum_eq F⟩

end SigmaModel.PredSup
