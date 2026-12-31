module

public import SigmaModel.Proofs.Compact.Force.Noise
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Area correction of the moving tangent graph (P2:L999–1001, L1039–1047)
-/

public section

open ContinuousLinearMap

namespace SigmaModel.CompactForce

open Compact

noncomputable section

variable {g : Grid} {n : ℕ} {T : Config g.X n}

def areaScalar (u : Amb n) : ℝ := Real.log (1 - ‖u‖ ^ 2)

theorem areaScalar_smooth (u : Amb n) (hu : ‖u‖ ≤ 1 / 2) :
    ContDiffAt ℝ 2 areaScalar u := by
  unfold areaScalar
  have h : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).log h.ne'

theorem areaScalar_first_zero :
    fderiv ℝ (areaScalar (n := n)) 0 = 0 := by
  unfold areaScalar
  have he := (((hasFDerivAt_id (𝕜 := ℝ) (0 : Amb n)).norm_sq).const_sub 1).log
    (by norm_num)
  have he' := he.fderiv
  simp only [id_eq] at he'
  rw [he']
  simp

theorem areaScalar_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : Amb n, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ (fderiv ℝ areaScalar) u‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := smooth_gradient_bound (r := 1 / 2) (by norm_num)
    (fun u hu => areaScalar_smooth (n := n) u
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)) areaScalar_first_zero
  exact ⟨M, hM, fun u hu => (h u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)).2⟩

def areaRead (x : g.X) : TangentCoords T →L[ℝ] Amb n :=
  (Bg.SpinTangent (T x)).subtypeL.comp (proj x)

theorem areaRead_apply (x : g.X) (z : TangentCoords T) :
    areaRead x z = (z x : Amb n) := by simp [areaRead]

@[expose] def areaTerm (T : Config g.X n) (b : ℝ) (z : TangentCoords T) : ℝ :=
  (∑ x, areaScalar (areaRead x z)) / (2 * b)

theorem areaTerm_eq (T : Config g.X n) (b : ℝ) (z : TangentCoords T) :
    areaTerm T b z = (∑ x, Real.log (1 - ‖z x‖ ^ 2)) / (2 * b) := by
  simp [areaTerm, areaScalar, areaRead_apply]

theorem areaTerm_smooth (b : ℝ) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1 / 2) :
    ContDiffAt ℝ 2 (areaTerm T b) z := by
  unfold areaTerm
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro x _
  have h : ContDiffAt ℝ 2 (areaScalar ∘ areaRead (T := T) x) z :=
    (areaScalar_smooth _ (hz x)).comp z (areaRead (T := T) x).contDiff.contDiffAt
  exact h

theorem areaTerm_force (b : ℝ) (x : g.X) (v : Bg.SpinTangent (T x)) :
    fderiv ℝ (areaTerm T b) 0 (Pi.single x v) = 0 := by
  unfold areaTerm
  have hs (i : g.X) : ContDiffAt ℝ 2 (areaScalar ∘ areaRead (T := T) i) 0 :=
    (areaScalar_smooth _ (by simp [areaRead_apply])).comp 0
      (areaRead (T := T) i).contDiff.contDiffAt
  have he : (fun z : TangentCoords T => (∑ i, areaScalar (areaRead i z)) / (2 * b)) =
      (2 * b)⁻¹ • (fun z => ∑ i, (areaScalar ∘ areaRead i) z) := by
    funext z
    simp [div_eq_mul_inv, mul_comm]
  rw [he, fderiv_const_smul ((ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => hs i).differentiableAt
    (by decide)), fderiv_fun_sum (fun i _ => (hs i).differentiableAt (by decide))]
  simp only [smul_apply, sum_apply]
  have h (i : g.X) : fderiv ℝ (areaScalar ∘ areaRead (T := T) i) 0 = 0 := by
    rw [fderiv_comp 0 ((areaScalar_smooth _ (by simp [areaRead_apply])).differentiableAt
      (by decide)) (areaRead (T := T) i).differentiableAt, map_zero,
      areaScalar_first_zero, zero_comp]
  simp [h]

private theorem area_read_second (i : g.X) (z : TangentCoords T)
    (hz : ‖z i‖ ≤ 1 / 2) (v w : TangentCoords T) :
    iteratedFDeriv ℝ 2 (areaScalar ∘ areaRead i) z ![v,w] =
      iteratedFDeriv ℝ 2 areaScalar (areaRead i z) ![areaRead i v, areaRead i w] := by
  rw [second_comp_apply (areaRead (T := T) i).contDiff.contDiffAt
    (areaScalar_smooth _ hz)]
  have h : fderiv ℝ (areaRead (T := T) i) = fun _ => areaRead i :=
    funext fun _ => ContinuousLinearMap.fderiv _
  simp [iteratedFDeriv_two_apply, h, fderiv_fun_const]

theorem areaTerm_hessian {M : ℝ} (hM : 0 < M)
    (hbound : ∀ u : Amb n, ‖u‖ ≤ 1 / 2 → ‖fderiv ℝ (fderiv ℝ areaScalar) u‖ ≤ M)
    {b : ℝ} (hb : 0 < b) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1 / 2)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (η : ℝ) :
    |iteratedFDeriv ℝ 2 (areaTerm T b) z ![Pi.single x v, Pi.single y w]| ≤
      M * b⁻¹ * Real.exp (-η * siteDist (g.index x) (g.index y)) := by
  have hs (i : g.X) : ContDiffAt ℝ 2 (areaScalar ∘ areaRead (T := T) i) z :=
    (areaScalar_smooth _ (hz i)).comp z (areaRead (T := T) i).contDiff.contDiffAt
  have he : areaTerm T b = (2 * b)⁻¹ • (fun z => ∑ i, (areaScalar ∘ areaRead i) z) := by
    funext z
    simp [areaTerm, div_eq_mul_inv, mul_comm]
  rw [he, iteratedFDeriv_const_smul_apply (ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => hs i),
    iteratedFDeriv_fun_sum_apply (fun i _ => hs i)]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  have hzero (i : g.X) (h : i ≠ x ∨ i ≠ y) :
      iteratedFDeriv ℝ 2 (areaScalar ∘ areaRead (T := T) i) z
        ![Pi.single x v, Pi.single y w] = 0 := by
    rw [area_read_second i z (hz i)]
    rcases h with h | h
    · apply ContinuousMultilinearMap.map_coord_zero (i := 0)
      simp [areaRead_apply, Pi.single_eq_of_ne h]
    · apply ContinuousMultilinearMap.map_coord_zero (i := 1)
      simp [areaRead_apply, Pi.single_eq_of_ne h]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst y
      rw [area_read_second x z (hz x), areaRead_apply, areaRead_apply, Pi.single_eq_same,
        areaRead_apply, Pi.single_eq_same, abs_mul,
        abs_of_nonneg (show 0 ≤ (2 * b)⁻¹ by positivity)]
      have hh := second_apply_bound (f := areaScalar) (areaRead (T := T) x z)
        (v : Amb n) (w : Amb n)
      have h' := hh.trans (mul_le_mul
        (mul_le_mul (hbound _ (hz x)) hv (norm_nonneg _) hM.le) hw (norm_nonneg _)
        (by positivity : 0 ≤ M * 1))
      simp only [mul_one] at h'
      have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ (2 * b)⁻¹ by positivity)
      refine h''.trans ?_
      simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero,
        Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h₂ : (2 * b)⁻¹ ≤ b⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_right h₂ hM.le).trans_eq (by ring)
    · rw [hzero x (Or.inr h), mul_zero, abs_zero]
      positivity
  · intro i _ hi
    exact hzero i (Or.inl hi)
  · simp

end
end SigmaModel.CompactForce
