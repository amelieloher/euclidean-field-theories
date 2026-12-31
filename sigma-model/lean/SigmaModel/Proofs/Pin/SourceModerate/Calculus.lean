module

public import SigmaModel.Proofs.Lift.Uncut.Proof

/-! Jet calculus for the differentiated source in L4400–L4411. -/

public section

namespace SigmaModel.PinSourceModerateProof

open Bg LiftFlatScore Filter
open scoped Matrix Topology

noncomputable section

/-- Taking one ambient derivative loses one order of the jet, with the same budget. -/
theorem jet_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {f : E → F} {p : E} {B : ℝ}
    (h : LiftFlatScore.JetAt (r+1) f p B) : LiftFlatScore.JetAt r (fderiv ℝ f) p B := by
  refine ⟨h.smooth.fderiv_right (by norm_cast), fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.norm_le (j+1) (by omega)

/-- A linear map has a jet controlled by its norm and its value at the point. -/
theorem jet_linear_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ)
    (A : E →L[ℝ] F) (p : E) {B : ℝ} (hA : ‖A‖ ≤ B) (hp : ‖A p‖ ≤ B) :
    LiftFlatScore.JetAt r A p B := by
  refine ⟨A.contDiff.contDiffAt, fun j _ => ?_⟩
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hp
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ A = fun _ => A from
      funext fun _ => A.fderiv]
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hA
    | succ j => simpa [iteratedFDeriv_succ_const] using (norm_nonneg A).trans hA

/-- Applying a jet of continuous linear maps to a vector jet. -/
theorem jet_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} {f : E → F →L[ℝ] G} {g : E → F} {p : E} {A B : ℝ}
    (hf : LiftFlatScore.JetAt r f p A) (hg : LiftFlatScore.JetAt r g p B) :
    LiftFlatScore.JetAt r (fun y => f y (g y)) p (2^r*A*B) := by
  let : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
  let : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
  let L : F →L[ℝ] (F →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G
  have h := hg.bilinear hf L
  refine h.mono ?_
  have hn : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    apply (ContinuousLinearMap.opNorm_le_iff (by positivity)).2
    intro T
    simpa [L, mul_comm] using T.le_opNorm v
  calc
    _ ≤ 2^r * 1 * B * A := by gcongr <;> first | exact hf.nonneg | exact hg.nonneg
    _ = _ := by ring

end

end SigmaModel.PinSourceModerateProof

