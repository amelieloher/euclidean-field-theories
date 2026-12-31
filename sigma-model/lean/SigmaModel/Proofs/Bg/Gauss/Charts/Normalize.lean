module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The uniform normalization derivative bound `NormalizeVectorDerivative` used
in the normalized expansions at L1361–1368. -/

public section

namespace SigmaModel.Bg

open ChartEstimates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem normalizeSmooth (j : ℕ) {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ j (normalizeVector : V → V) x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem normalizePositiveScale {a : ℝ} (ha : 0 < a) (x : V) :
    normalizeVector (a • x) = normalizeVector x := by
  simp only [normalizeVector, norm_smul, Real.norm_of_nonneg ha.le, mul_inv, smul_smul]
  rw [mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

private theorem normIdAtUnit {x : V} (hx : ‖x‖ = 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (id : V → V) x‖ ≤ 1 := by
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero, id_eq, hx] using le_rfl
  | succ i =>
    exact (normLinearHigher (ContinuousLinearMap.id ℝ V) x (i + 1) (by omega)).trans
      ContinuousLinearMap.norm_id_le

private theorem normSquareAtUnit {x : V} (hx : ‖x‖ = 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y : V => inner ℝ y y) x‖ ≤ (2 : ℝ) ^ i := by
  have h := (innerSL ℝ (E := V)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (contDiff_id (n := (i : WithTop ℕ∞))) contDiff_id x le_rfl (norm_innerSL_le ℝ)
  refine h.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * 1 * 1 :=
      Finset.sum_le_sum fun k _ => by gcongr <;> exact normIdAtUnit hx _
    _ = _ := by simp [← Nat.cast_sum, Nat.sum_range_choose]

private noncomputable def invSqrt (s : ℝ) : ℝ := (Real.sqrt s)⁻¹

private noncomputable def invSqrtBound (j : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i invSqrt 1‖

private theorem invSqrtBoundPos (j : ℕ) : 0 < invSqrtBound j := by
  unfold invSqrtBound
  positivity

private theorem normInvSqrtAtUnit (j i : ℕ) (hi : i ≤ j) {x : V} (hx : ‖x‖ = 1) :
    ‖iteratedFDeriv ℝ i (fun y : V => invSqrt (inner ℝ y y)) x‖ ≤
      j.factorial * invSqrtBound j * (2 : ℝ) ^ j := by
  let Q := fun y : V => inner ℝ y y
  have hQ : Q x = 1 := by simp [Q, hx]
  have hQd : ContDiffAt ℝ i Q x := contDiffAt_id.inner ℝ contDiffAt_id
  have hS : ContDiffAt ℝ i invSqrt (Q x) := by
    rw [hQ]
    exact (Real.contDiffAt_sqrt one_ne_zero).inv (by simp)
  refine (normCompAt hQd hS (D := 2) (C := invSqrtBound j) ?_
    (fun k _ _ => normSquareAtUnit hx k)).trans ?_
  · intro k hk
    rw [hQ, invSqrtBound]
    exact (Finset.single_le_sum (s := Finset.range (j + 1))
      (f := fun l => ‖iteratedFDeriv ℝ l invSqrt 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans (by linarith)
  · have := invSqrtBoundPos j
    gcongr; first | exact hi | norm_num

private theorem normNormalizeAtUnit (j : ℕ) {x : V} (hx : ‖x‖ = 1) :
    ‖iteratedFDeriv ℝ j (normalizeVector : V → V) x‖ ≤
      j.factorial * invSqrtBound j * (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
  let F := fun y : V => invSqrt (inner ℝ y y)
  have hF : F = fun y => ‖y‖⁻¹ := by
    funext y
    simp [F, invSqrt]
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hFd : ContDiffAt ℝ j F x := by
    rw [hF]
    exact (contDiffAt_id.norm ℝ hx0).inv (by simp [hx])
  let B : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  have hb : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have h := normBilinearAt B hFd (contDiffAt_id (x := x))
  have he : (fun y => B (F y) (id y)) = normalizeVector := by
    simp only [B, hF, ContinuousLinearMap.lsmul_apply, id_eq]
    rfl
  rw [he] at h
  refine h.trans ?_
  have := invSqrtBoundPos j
  calc
    _ ≤ 1 * ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (j.factorial * invSqrtBound j * (2 : ℝ) ^ j) * 1 := by
      gcongr with i hi
      · exact normInvSqrtAtUnit j i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hx
      · exact normIdAtUnit hx _
    _ = _ := by
      simp only [mul_one, one_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem NormalizeVectorDerivative.proof : NormalizeVectorDerivative.Stmt := by
  intro j
  have hpos := invSqrtBoundPos j
  refine ⟨j.factorial * invSqrtBound j * (2 : ℝ) ^ j * (2 : ℝ) ^ j, by positivity, ?_⟩
  intro V _ _ x hx
  refine ⟨normalizeSmooth j hx, ?_⟩
  let L : V →L[ℝ] V := ‖x‖⁻¹ • ContinuousLinearMap.id ℝ V
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hLx : ‖L x‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
  have hL : ‖L‖ ≤ ‖x‖⁻¹ := by
    change ‖‖x‖⁻¹ • ContinuousLinearMap.id ℝ V‖ ≤ ‖x‖⁻¹
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have he : (normalizeVector : V → V) ∘ L = normalizeVector :=
    funext fun y => normalizePositiveScale (inv_pos.mpr hxpos) y
  have h := normLinearCompAt L (normalizeSmooth j (x := L x) (by
    intro hz
    simp [hz] at hLx))
  rw [he] at h
  exact h.trans (mul_le_mul (normNormalizeAtUnit j hLx)
    (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) (by positivity))

end SigmaModel.Bg
