module

public import SigmaModel.Proofs.Del.SampleJoin.FaceGeometry
public import SigmaModel.Proofs.Del.SampleJoin.ShrinkEnergy
public import SigmaModel.Proofs.Del.SampleJoin.ProfileFrame
public import SigmaModel.Proofs.Geom.Profile.Regular

/-!
# Exact sample of a shrinking profile for DelSampleJoin

The replacement may be read either in face coordinates or at the reciprocal
spacing of DelSmoothIncrement, P2:L4509–4515.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

noncomputable section

variable {R : ℕ} [NeZero R]

def profileSample (ψ : ℝ → ℝ) (D t : ℝ) (p : Site R R)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q : Spins R 3) : Spins R 3 :=
  fun x => if ‖faceOffset p x‖ < 2 * (D * t) then
    let w := O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x))
    if hw : w ≠ 0 then unitSpin w hw else q x
  else q x

omit [NeZero R] in
theorem profileSample_exactInsert {ψ : ℝ → ℝ} {D t : ℝ} {p : Site R R} {q : Spins R 3}
    {frame : Sph 3 → Sph 3} {b : Sph 3} {v : Sph 2} {sign : Fin 2}
    {A : E2 ≃ₗᵢ[ℝ] E2} {O : Amb 3 ≃ₗᵢ[ℝ] Amb 3}
    (hprofile : ∀ x, O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv x) =
      profileAt ψ (D * t) t frame b v sign x) :
    profileSample ψ D t p A O q = exactInsert ψ (D * t) t frame p 0 b v sign q := by
  funext x
  simp only [profileSample, exactInsert, sub_zero, hprofile]

theorem localProfileSample_profileSample {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D t : ℝ} (hD : 1 ≤ D) (ht : 1 ≤ t) (p : Site R R)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q : Spins R 3)
    (hflat : ∀ x ∈ ball p (Nat.ceil (100 * ((2 * D + 2) + 10) / t⁻¹)),
      (q x : Amb 3) = O (EuclideanSpace.single 2 1)) :
    LocalProfileSample ψ D t⁻¹ p A O (t⁻¹ • faceSite (0, 0)) q
      (profileSample ψ D t p A O q) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hh : 0 < t⁻¹ := inv_pos.mpr ht₀
  have hoff : ‖t⁻¹ • faceSite (0, 0)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    have he : ‖faceSite (0, 0)‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, faceSite]
    exact (mul_le_mul_of_nonneg_left he hh.le).trans_eq (mul_one _)
      |>.trans (inv_le_one_of_one_le₀ ht)
  obtain ⟨_, _, hr⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  have hA : ‖(A.toContinuousLinearEquiv : E2 →L[ℝ] E2)‖ ≤ 1 :=
    A.toLinearIsometry.norm_toContinuousLinearMap_le
  have hA' : ‖(A.toContinuousLinearEquiv.symm : E2 →L[ℝ] E2)‖ ≤ 1 :=
    A.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨hun, hfar, _, _⟩ := (hr A.toContinuousLinearEquiv hA hA').2 t ht₀
  have hcompare (x : Site R R) :
      O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x)) =
        unitProfile ψ D A O (t⁻¹ • faceSite (0, 0)) (nodePoint t⁻¹ p x) := by
    rw [insertionProfile_rescale ψ ht₀, faceOffset_eq_nodePoint_add]
    rfl
  refine ⟨fun x hx => ?_, fun x hx => ⟨hflat x hx, ?_⟩⟩
  · have hout : ¬ ‖faceOffset p x‖ < 2 * (D * t) := by
      intro hin
      refine hx (mem_ball_of_norm_nodePoint_le hh ?_)
      have he := norm_sub_le (t⁻¹ • faceOffset p x) (t⁻¹ • faceSite (0, 0))
      rw [faceOffset_eq_nodePoint_add, add_sub_cancel_right] at he
      have hn := norm_smul t⁻¹ (faceOffset p x)
      rw [Real.norm_of_nonneg hh.le] at hn
      have hsmall : t⁻¹ * ‖faceOffset p x‖ ≤ 2 * D := by
        have hk := mul_le_mul_of_nonneg_left hin.le hh.le
        convert hk using 1
        field_simp
      rw [← faceOffset_eq_nodePoint_add] at he
      linarith only [he, hn, hsmall, hoff]
    simp [profileSample, hout]
  · by_cases hin : ‖faceOffset p x‖ < 2 * (D * t)
    · have hnorm :
          ‖O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x))‖ = 1 :=
        (O.norm_map _).trans (hun _)
      have hn : O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv
          (faceOffset p x)) ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
      simp only [profileSample, ite_eq_left hin, dite_eq_left hn]
      change hat (O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x))) = _
      rw [hat, hnorm, inv_one, one_smul, hcompare]
    · rw [profileSample, ite_eq_right hin, hflat x hx, ← hcompare]
      congr 1
      symm
      apply hfar
      linarith [le_of_not_gt hin]

omit [NeZero R] in
theorem profileSample_apply_off {ψ : ℝ → ℝ} {D t : ℝ} {p x : Site R R}
    {A : E2 ≃ₗᵢ[ℝ] E2} {O : Amb 3 ≃ₗᵢ[ℝ] Amb 3} {q : Spins R 3}
    (hout : 2 * (D * t) ≤ ‖faceOffset p x‖) :
    profileSample ψ D t p A O q x = q x := by
  rw [profileSample, ite_eq_right (not_lt.mpr hout)]

omit [NeZero R] in
theorem profileSample_apply_flat {ψ : ℝ → ℝ} {D t : ℝ} {p x : Site R R}
    {A : E2 ≃ₗᵢ[ℝ] E2} {O : Amb 3 ≃ₗᵢ[ℝ] Amb 3} {q : Spins R 3}
    (hflat : (q x : Amb 3) = O (EuclideanSpace.single 2 1))
    (hunit : ‖insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x)‖ = 1)
    (hfar : 2 * (D * t) ≤ ‖faceOffset p x‖ →
      insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x) =
        EuclideanSpace.single 2 1) :
    (profileSample ψ D t p A O q x : Amb 3) =
      O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x)) := by
  by_cases hin : ‖faceOffset p x‖ < 2 * (D * t)
  · let y := O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (faceOffset p x))
    have hy : ‖y‖ = 1 := (O.norm_map _).trans hunit
    have hyn : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
    simp only [profileSample, ite_eq_left hin]
    change (↑(if hw : y ≠ 0 then unitSpin y hw else q x) : Amb 3) = y
    rw [dite_eq_left hyn]
    change hat y = y
    rw [hat, hy, inv_one, one_smul]
  · have hout := le_of_not_gt hin
    rw [profileSample_apply_off hout, hfar hout, hflat]

end
end SigmaModel.DelSampleJoin


