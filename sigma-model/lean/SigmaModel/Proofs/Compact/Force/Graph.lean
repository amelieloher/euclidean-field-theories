module

public import SigmaModel.Proofs.Compact.Force.Calculus
public import SigmaModel.Proofs.Tools.CommonChart.Differential
public import SigmaModel.Defs.Compact.Energy

/-!
# Moving graph coordinates in the force estimate (P2:L997–1001, L1035–1047)
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace SigmaModel.CompactForce

open Compact

noncomputable section

variable {X : Type*} [Fintype X] {n : ℕ} {T : Config X n}

theorem graph_smooth {z : TangentCoords T} (hz : ∀ x, ‖z x‖ < 1) :
    ContDiffAt ℝ 2 (movingChart (T := T)) z := by
  apply contDiffAt_pi.mpr
  intro x
  let hp := (proj (R := ℝ) x : TangentCoords T →L[ℝ] Bg.SpinTangent (T x))
  have hc : ContDiffAt ℝ 2 (fun t : TangentCoords T => t x) z :=
    hp.contDiff.contDiffAt
  have h : 0 < 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x), hz x]
  have hs := (contDiffAt_const.sub (hc.norm_sq ℝ)).sqrt h.ne'
  exact hs.smul contDiffAt_const |>.add
    (((Bg.SpinTangent (T x)).subtypeL.contDiff.contDiffAt).comp z hc)

theorem graph_velocity (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1)
    (v : TangentCoords T) (x : X) :
    fderiv ℝ (movingChart (T := T)) z v x =
      (v x : Amb n) - (inner ℝ (z x) (v x) / Real.sqrt (1 - ‖z x‖ ^ 2)) •
        (T x : Amb n) := by
  have h := Tools.hasFDerivAt_graphPoint (T x) 1 (z x) (by simpa using hz x)
  let hp := (proj (R := ℝ) x : TangentCoords T →L[ℝ] Bg.SpinTangent (T x))
  have hd := h.comp z hp.hasFDerivAt
  have hh : HasFDerivAt (fun t : TangentCoords T => movingChart t x)
      ((Tools.graphDifferential (T x) 1 (z x)).comp hp) z := by
    convert hd using 1
    funext t
    simp [hp, movingChart, Bg.spinGraphChart, LiftFlatScore.graphPoint,
      LiftFlatScore.height]
  rw [fderiv_pi (fun i => ((contDiffAt_pi.mp (graph_smooth hz)) i).differentiableAt
    (by decide))]
  rw [pi_apply, hh.fderiv]
  simp [hp, Tools.graphDifferential, LiftFlatScore.height, div_eq_mul_inv, mul_comm]

theorem graph_velocity_zero (v : TangentCoords T) (x : X) :
    fderiv ℝ (movingChart (T := T)) 0 v x = (v x : Amb n) := by
  rw [graph_velocity 0 (by simp)]
  simp

theorem graph_acceleration (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1)
    (v w : TangentCoords T) (x : X) :
    iteratedFDeriv ℝ 2 (movingChart (T := T)) z ![v, w] x =
      (-(inner ℝ (v x) (w x) / Real.sqrt (1 - ‖z x‖ ^ 2)) -
        inner ℝ (z x) (v x) * inner ℝ (z x) (w x) /
          (Real.sqrt (1 - ‖z x‖ ^ 2)) ^ 3) • (T x : Amb n) := by
  rw [second_pi_apply (graph_smooth hz), second_apply_eq
    ((contDiffAt_pi.mp (graph_smooth hz)) x)]
  have hnear : ∀ᶠ t : TangentCoords T in 𝓝 z, ∀ x, ‖t x‖ < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).norm.continuousAt.eventually_lt
      continuousAt_const (hz i))
  have he : (fun t : TangentCoords T => fderiv ℝ (fun s => movingChart s x) t w) =ᶠ[𝓝 z]
      (fun t => (w x : Amb n) -
        (inner ℝ (t x) (w x) / Real.sqrt (1 - ‖t x‖ ^ 2)) • (T x : Amb n)) := by
    filter_upwards [hnear] with t ht
    have h := graph_velocity t ht w x
    rw [fderiv_pi (fun i => ((contDiffAt_pi.mp (graph_smooth ht)) i).differentiableAt
      (by decide)), pi_apply] at h
    exact h
  rw [he.fderiv_eq]
  let P : TangentCoords T →L[ℝ] Bg.SpinTangent (T x) := proj x
  have hpos : 0 < 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x), hz x]
  have hs := ((P.hasFDerivAt.norm_sq).const_sub 1).sqrt hpos.ne'
  have hi := P.hasFDerivAt.inner ℝ (hasFDerivAt_const (w x) z)
  have hinv := (hasDerivAt_inv (Real.sqrt_pos.mpr hpos).ne').comp_hasFDerivAt z hs
  have hdiv := hi.mul hinv
  have hd := (hasFDerivAt_const (w x : Amb n) z).sub (hdiv.smul_const (T x : Amb n))
  simp only [div_eq_mul_inv]
  change fderiv ℝ (fun t : TangentCoords T => (w x : Amb n) -
    (inner ℝ (P t) (w x) * (Real.sqrt (1 - ‖P t‖ ^ 2))⁻¹) • (T x : Amb n)) z v = _
  have hd' := hd.fderiv
  change fderiv ℝ (fun t : TangentCoords T => (w x : Amb n) -
    (inner ℝ (P t) (w x) * (Real.sqrt (1 - ‖P t‖ ^ 2))⁻¹) • (T x : Amb n)) z = _ at hd'
  rw [hd']
  simp [P, div_eq_mul_inv, fderivInnerCLM_apply]
  rw [← neg_smul]
  congr 1
  have hspos := Real.sqrt_pos.mpr hpos
  field_simp [hspos.ne']
  ring

section Single

variable [DecidableEq X]

theorem graph_single_velocity (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1)
    (x : X) (v : Bg.SpinTangent (T x)) :
    fderiv ℝ (movingChart (T := T)) z (Pi.single x v) =
      Pi.single x ((v : Amb n) -
        (inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)) • (T x : Amb n)) := by
  ext y
  rw [graph_velocity z hz]
  by_cases h : y = x
  · subst y
    simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype X] [DecidableEq X] in
theorem graph_dist (z : TangentCoords T) (x : X) (hz : ‖z x‖ ≤ 1 / 2) :
    ‖movingChart z x - (T x : Amb n)‖ ≤ 2 * ‖z x‖ := by
  have ha : 0 ≤ 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x)]
  have hs := Real.sq_sqrt ha
  have h₁ : Real.sqrt (1 - ‖z x‖ ^ 2) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - ‖z x‖ ^ 2)]
  have h₂ : 1 - ‖z x‖ ≤ Real.sqrt (1 - ‖z x‖ ^ 2) := by
    apply (Real.le_sqrt (by linarith) ha).2
    nlinarith [norm_nonneg (z x), mul_nonneg (norm_nonneg (z x))
      (show 0 ≤ 1 - ‖z x‖ by linarith)]
  rw [movingChart, Bg.spinGraphChart, add_sub_right_comm]
  have he : Real.sqrt (1 - ‖z x‖ ^ 2) • (T x : Amb n) - (T x : Amb n) =
      (Real.sqrt (1 - ‖z x‖ ^ 2) - 1) • (T x : Amb n) := by simp [sub_smul]
  rw [he]
  calc
    _ ≤ ‖(Real.sqrt (1 - ‖z x‖ ^ 2) - 1) • (T x : Amb n)‖ + ‖(z x : Amb n)‖ :=
      norm_add_le _ _
    _ ≤ 2 * ‖z x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
      have hT : ‖(T x : Amb n)‖ = 1 := by simp
      rw [hT, mul_one]
      change -(Real.sqrt (1 - ‖z x‖ ^ 2) - 1) + ‖z x‖ ≤ 2 * ‖z x‖
      linarith

omit [Fintype X] [DecidableEq X] in
theorem graph_height_ge (z : TangentCoords T) (x : X) (hz : ‖z x‖ ≤ 1 / 2) :
    1 / 2 ≤ Real.sqrt (1 - ‖z x‖ ^ 2) := by
  have h : 0 ≤ 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x)]
  nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg (1 - ‖z x‖ ^ 2), norm_nonneg (z x)]

omit [Fintype X] [DecidableEq X] in
theorem graph_velocity_correction {z : TangentCoords T} (x : X)
    (v : Bg.SpinTangent (T x)) (hz : ‖z x‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) :
    |inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)| ≤ 2 * ‖z x‖ := by
  have hs := graph_height_ge z x hz
  rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (1 - ‖z x‖ ^ 2))]
  apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (1 - ‖z x‖ ^ 2))).2
  have h := abs_real_inner_le_norm (z x) v
  calc
    _ ≤ ‖z x‖ * ‖v‖ := h
    _ ≤ ‖z x‖ := by nlinarith [norm_nonneg (z x)]
    _ ≤ _ := by nlinarith [norm_nonneg (z x)]

theorem graph_single_acceleration (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1 / 2)
    (x y : X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∃ a : ℝ, |a| ≤ 4 ∧
      iteratedFDeriv ℝ 2 (movingChart (T := T)) z ![Pi.single x v, Pi.single y w] =
        if x = y then Pi.single x (a • (T x : Amb n)) else 0 := by
  by_cases he : x = y
  · subst y
    let h := Real.sqrt (1 - ‖z x‖ ^ 2)
    let a := -(inner ℝ v w / h) -
        inner ℝ (z x) v * inner ℝ (z x) w / h ^ 3
    have hh : 1 / 2 ≤ h := graph_height_ge z x (hz x)
    have hh0 : 0 < h := by linarith
    have hvw : |inner ℝ v w| ≤ 1 := (abs_real_inner_le_norm v w).trans
      (by nlinarith [norm_nonneg v, norm_nonneg w])
    have hzv : |inner ℝ (z x) v| ≤ 1 / 2 := (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (z x), norm_nonneg v, hz x])
    have hzw : |inner ℝ (z x) w| ≤ 1 / 2 := (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (z x), norm_nonneg w, hz x])
    refine ⟨a, ?_, ?_⟩
    · calc
        |a| ≤ |inner ℝ v w / h| + |inner ℝ (z x) v * inner ℝ (z x) w / h ^ 3| := by
          simpa [a, sub_eq_add_neg, abs_neg] using abs_add_le (-(inner ℝ v w / h))
            (-(inner ℝ (z x) v * inner ℝ (z x) w / h ^ 3))
        _ ≤ 2 + 2 := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos hh0, abs_of_pos (pow_pos hh0 3)]
          apply add_le_add
          · apply (div_le_iff₀ hh0).2
            linarith
          · apply (div_le_iff₀ (pow_pos hh0 3)).2
            have hp : (1 / 2 : ℝ) ^ 3 ≤ h ^ 3 :=
              pow_le_pow_left₀ (by norm_num) hh 3
            nlinarith [abs_nonneg (inner ℝ (z x) v), abs_nonneg (inner ℝ (z x) w)]
        _ = 4 := by norm_num
    · rw [ite_eq_left rfl]
      funext i
      rw [graph_acceleration z (fun i => (hz i).trans_lt (by norm_num))]
      by_cases hi : i = x
      · subst i
        simp [a, h]
      · simp [Pi.single_eq_of_ne hi]
  · refine ⟨0, by norm_num, ?_⟩
    rw [ite_eq_right he]
    funext i
    rw [graph_acceleration z (fun i => (hz i).trans_lt (by norm_num))]
    by_cases hi : i = x
    · subst i
      simp [Pi.single_eq_of_ne he]
    · simp [Pi.single_eq_of_ne hi]

end Single
end
end SigmaModel.CompactForce

