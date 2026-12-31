module

public import SigmaModel.Defs.Obs.Edges
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Linear cancellation in FarResidual

The fine and observation rows of the cancellation in L1386–L1393.
-/

public section

namespace SigmaModel.FarResidual

/-- The full affine row applied to the predictor has zero coefficient at each output spin. -/
theorem predictionRow_eq {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {O : StepOps G G'} {s : Fin 2 → G} {s' : Fin 2 → G'} {c₀ : ℝ}
    (hO : O.IsExact s s' c₀) (h : RowOf G ⊕ G') (Y : G') :
    kerMul (Sum.elim (rowKer s c₀ O.root) (fun Z x => -O.avg Z x)) O.pred h Y +
      Sum.elim (fun _ => 0) (fun Z => kerOne Z Y) h =
    kerMul O.isoM (rowKer s' c₀ O.root') h Y := by
  cases h with
  | inl r =>
    simpa [kerMul] using (hO.isoM_pred r Y).symm
  | inr Z =>
    have hcoarse :
        kerMul O.isoM (rowKer s' c₀ O.root') (Sum.inr Z) Y =
          kerMul (kerT (rowKer s' c₀ O.root')) (rowKer s' c₀ O.root') Z Y := by
      unfold kerMul
      exact tsum_congr fun r => by rw [hO.isoM_coarse Z r]; rfl
    rw [hcoarse, hO.next_eq]
    simp only [Sum.elim_inr, kerMul, neg_mul, tsum_neg, sub_eq_add_neg, add_comm]

open ObsFold

/-- Apply an absolutely summable row to a bounded field. -/
@[expose] noncomputable def rowAction {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → J → ℝ) (v : J → E) (i : I) : E :=
  ∑' j, A i j • v j

theorem rowAction_summable {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → J → ℝ} (hA : AbsBound A) {v : J → E} {b : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ b) (i : I) :
    Summable fun j => ‖A i j • v j‖ := by
  apply ((hA.row i).mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)

private theorem product_summable {I J K E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : I → J → ℝ} {B : J → K → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) {v : K → E} {b : ℝ}
    (hv : ∀ k, ‖v k‖ ≤ b) (i : I) :
    Summable (fun p : J × K => (A i p.1 * B p.1 p.2) • v p.2) := by
  have hprod := hA.rowProduct hB i
  have hsum := hprod.mul_right b
  have hle (p : J × K) : ‖(A i p.1 * B p.1 p.2) • v p.2‖ ≤
      ‖A i p.1 * B p.1 p.2‖ * b := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv p.2) (norm_nonneg _)
  exact (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle).of_norm

theorem rowAction_comp {I J K E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : I → J → ℝ} {B : J → K → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) {v : K → E} {b : ℝ}
    (hv : ∀ k, ‖v k‖ ≤ b) (i : I) :
    rowAction A (rowAction B v) i = rowAction (kerMul A B) v i := by
  have hs := product_summable hA hB hv i
  unfold rowAction kerMul
  calc
    _ = ∑' j, ∑' k, (A i j * B j k) • v k := by
      apply tsum_congr
      intro j
      rw [← ((rowAction_summable hB hv j).of_norm).tsum_const_smul]
      simp only [smul_smul]
    _ = ∑' k, ∑' j, (A i j * B j k) • v k := hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro k
      exact ((hA.mul hB).1 i k).of_norm.tsum_smul_const (v k)

theorem rowAction_sub {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : I → J → ℝ} (hA : AbsBound A) {v w : J → E} {B C : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ C) (i : I) :
    rowAction A (fun j => v j - w j) i = rowAction A v i - rowAction A w i := by
  unfold rowAction
  simp only [smul_sub]
  exact (rowAction_summable hA hv i).of_norm.tsum_sub
    (rowAction_summable hA hw i).of_norm

theorem rowAction_bound {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : I → J → ℝ} {v : J → E} {B R : ℝ} (i : I)
    (hB : 0 ≤ B) (hv : ∀ j, ‖v j‖ ≤ B)
    (hA : Summable fun j => |A i j|) (hR : (∑' j, |A i j|) ≤ R) :
    ‖rowAction A v i‖ ≤ R * B := by
  have he (j : J) : ‖A i j • v j‖ ≤ |A i j| * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  have hs := (hA.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) he
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum he (hA.mul_right B)).trans (by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right hR hB))

theorem predictor_row_action {G G' E : Type} [AddCommGroup G] [AddCommGroup G']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {O : StepOps G G'} {s : Fin 2 → G} {s' : Fin 2 → G'} {c₀ : ℝ}
    (hO : O.IsExact s s' c₀)
    (hD : AbsBound (Sum.elim (rowKer s c₀ O.root) (fun Z x => -O.avg Z x)))
    (hM : AbsBound O.isoM) (hD' : AbsBound (rowKer s' c₀ O.root'))
    (hP : AbsBound O.pred) {v : G' → E} {B : ℝ} (hv : ∀ Y, ‖v Y‖ ≤ B)
    (h : RowOf G ⊕ G') :
    rowAction (Sum.elim (rowKer s c₀ O.root) (fun Z x => -O.avg Z x)) (rowAction O.pred v) h +
      Sum.elim (fun _ => 0) v h =
      rowAction O.isoM (rowAction (rowKer s' c₀ O.root') v) h := by
  classical
  let D := Sum.elim (rowKer s c₀ O.root) (fun Z x => -O.avg Z x)
  let M := kerMul O.isoM (rowKer s' c₀ O.root')
  rw [rowAction_comp hD hP hv, rowAction_comp hM hD' hv]
  change rowAction (kerMul D O.pred) v h + Sum.elim (fun _ => 0) v h = rowAction M v h
  cases h with
  | inl r =>
    have he (Y : G') : kerMul D O.pred (Sum.inl r) Y = M (Sum.inl r) Y := by
      simpa only [Sum.elim_inl, add_zero] using predictionRow_eq hO (Sum.inl r) Y
    simp only [Sum.elim_inl, add_zero, rowAction, he]
  | inr Z =>
    have he (Y : G') : kerMul D O.pred (Sum.inr Z) Y + kerOne Z Y = M (Sum.inr Z) Y :=
      predictionRow_eq hO (Sum.inr Z) Y
    have hone : rowAction (kerOne : G' → G' → ℝ) v Z = v Z := by
      unfold rowAction
      rw [tsum_eq_single Z]
      · simp [kerOne]
      · intro Y hY
        simp [kerOne, Ne.symm hY]
    rw [Sum.elim_inr, ← hone]
    unfold rowAction
    rw [← (rowAction_summable (hD.mul hP).2 hv (Sum.inr Z)).of_norm.tsum_add
      (rowAction_summable absBound_one hv Z).of_norm]
    exact tsum_congr fun Y => by rw [← add_smul, he]

end SigmaModel.FarResidual
