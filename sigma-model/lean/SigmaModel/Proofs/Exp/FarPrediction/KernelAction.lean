module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Defs.Obs.Edges
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Absolute kernel actions for the linear cancellation in `FarPrediction` (L1386–L1395). -/

public section

namespace SigmaModel.FarPrediction

open ObsFold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I J K : Type}

/-- Action of an absolutely summable real kernel on a bounded vector field. -/
@[expose] noncomputable def act (A : I → J → ℝ) (v : J → E) (x : I) : E := ∑' y, A x y • v y

omit [CompleteSpace E] in
theorem act_summable {A : I → J → ℝ} (hA : AbsBound A) {v : J → E} {B : ℝ}
    (hB : ∀ y, ‖v y‖ ≤ B) (x : I) : Summable (fun y => ‖A x y • v y‖) := by
  apply ((hA.row x).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)

omit [CompleteSpace E] in
theorem act_bound {A : I → J → ℝ} {v : J → E} {B R : ℝ}
    (hA : AbsBound A) (hB : 0 ≤ B) (hv : ∀ y, ‖v y‖ ≤ B)
    (x : I) (hR : (∑' y, ‖A x y‖) ≤ R) : ‖act A v x‖ ≤ R * B := by
  have hs := act_summable hA hv x
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (fun y => ?_) ((hA.row x).mul_right B)).trans ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv y) (norm_nonneg _)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hR hB

theorem act_comp {A : I → J → ℝ} {D : J → K → ℝ} {v : K → E} {B : ℝ}
    (hA : AbsBound A) (hD : AbsBound D) (hv : ∀ y, ‖v y‖ ≤ B) :
    act (kerMul A D) v = act A (act D v) := by
  funext x
  have hs : Summable (fun p : J × K => (A x p.1 * D p.1 p.2) • v p.2) := by
    refine ((hA.rowProduct hD x).mul_right B).of_norm_bounded fun p => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _)
  simp only [act, kerMul]
  have he (z : K) : (∑' y, A x y * D y z) • v z =
      ∑' y, (A x y * D y z) • v z := by
    exact (((hA.mul hD).1 x z).of_norm.tsum_smul_const (v z)).symm
  simp_rw [he, mul_smul]
  have hs' : Summable (Function.uncurry fun y z => A x y • D y z • v z) := by
    convert hs using 1
    funext p
    exact (mul_smul _ _ _).symm
  rw [hs'.tsum_comm]
  apply tsum_congr
  intro y
  exact (act_summable hD hv y).of_norm.tsum_const_smul (A x y)

theorem act_sub {A : I → J → ℝ} {v w : J → E} {B C : ℝ} (hA : AbsBound A)
    (hv : ∀ y, ‖v y‖ ≤ B) (hw : ∀ y, ‖w y‖ ≤ C) :
    act A (v - w) = act A v - act A w := by
  funext x
  simp only [act, Pi.sub_apply, smul_sub]
  exact (act_summable hA hv x).of_norm.tsum_sub (act_summable hA hw x).of_norm

theorem act_kernel_sub {A D : I → J → ℝ} {v : J → E} {B : ℝ}
    (hA : AbsBound A) (hD : AbsBound D) (hv : ∀ y, ‖v y‖ ≤ B) :
    act (fun x y => A x y - D x y) v = act A v - act D v := by
  funext x
  simp only [act, sub_smul, Pi.sub_apply]
  exact (act_summable hA hv x).of_norm.tsum_sub (act_summable hD hv x).of_norm

omit [CompleteSpace E] in
theorem act_one (v : I → E) : act kerOne v = v := by
  classical
  funext x
  rw [act, tsum_eq_single x]
  · simp [kerOne]
  · intro y hy
    simp [kerOne, Ne.symm hy]

omit [CompleteSpace E] in
theorem act_bounded {A : I → J → ℝ} (hA : AbsBound A) {v : J → E} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ y, ‖v y‖ ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖act A v x‖ ≤ R := by
  obtain ⟨R, D, hR, hD, h⟩ := hA
  have hA : AbsBound A := ⟨R, D, hR, hD, h⟩
  refine ⟨R * B, mul_nonneg hR hB, fun x => act_bound hA hB hv x ?_⟩
  simpa only [zero_mul, Real.exp_zero, one_mul] using (h.1 x).2

/-- Linear readout before truncation, with the two cancellation identities of L1388. -/
theorem linear_cancel {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (O : StepOps G G') (s : Fin 2 → G) (s' : Fin 2 → G') (c₀ : ℝ)
    (hO : O.IsExact s s' c₀)
    (hD : AbsBound (rowKer s c₀ O.root)) (hD' : AbsBound (rowKer s' c₀ O.root'))
    (hM : AbsBound (fun ρ r => O.isoM (Sum.inl ρ) r))
    (hM' : AbsBound (fun Y r => O.isoM (Sum.inr Y) r))
    (hP : AbsBound O.pred) (hQ : AbsBound O.avg)
    (v : G' → E) (t : G → E) {B C : ℝ} (hB : 0 ≤ B)
    (hv : ∀ Y, ‖v Y‖ ≤ B) (ht : ∀ x, ‖t x‖ ≤ C)
    (hq : act O.avg t = v) :
    act (rowKer s c₀ O.root) t -
        act (fun ρ r => O.isoM (Sum.inl ρ) r) (act (rowKer s' c₀ O.root') v) =
      act (rowKer s c₀ O.root) (t - act O.pred v) ∧
    -act (fun Y r => O.isoM (Sum.inr Y) r) (act (rowKer s' c₀ O.root') v) =
      -act O.avg (t - act O.pred v) := by
  let D := rowKer s c₀ O.root
  let D' := rowKer s' c₀ O.root'
  let M := fun ρ r => O.isoM (Sum.inl ρ) r
  let M' := fun Y r => O.isoM (Sum.inr Y) r
  obtain ⟨R, _, hp⟩ := act_bounded hP hB hv
  have h₁ : kerMul M D' = kerMul D O.pred := funext fun ρ => funext (hO.isoM_pred ρ)
  have h₂ : kerMul M' D' = fun Y Z => kerOne Y Z - kerMul O.avg O.pred Y Z := by
    have he : M' = kerT D' := funext fun Y => funext (hO.isoM_coarse Y)
    rw [he]
    exact funext fun Y => funext (hO.next_eq Y)
  constructor
  · rw [← act_comp hM hD' hv, h₁, act_comp hD hP hv, act_sub hD ht hp]
  · rw [← act_comp hM' hD' hv, h₂, act_kernel_sub absBound_one (hQ.mul hP).2 hv,
      act_one, act_comp hQ hP hv, act_sub hQ ht hp, hq]

end SigmaModel.FarPrediction
