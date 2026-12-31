module

public import SigmaModel.Proofs.Del.MicroscopicProfile.Frame
import SigmaModel.Proofs.Del.InsertionImage.Lattice
import SigmaModel.Proofs.Del.InsertionImage.Profile
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth

/-! The fixed-radius microscopic insertion profile, P2:L3960–3963 and L3997–4000. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Del Compact Bg DelInsertionImage

noncomputable section

variable {R : ℕ}

theorem plane_unit_far {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) {z : E2} (hz : z ≠ 0) :
    let w := insertionProfile ψ r t (ContinuousLinearEquiv.refl ℝ E2) z
    ‖w‖ = 1 ∧ (2 * r ≤ ‖z‖ → w = EuclideanSpace.single 2 1) := by
  obtain ⟨_, h⟩ := InsertionProfileFamily.proof ψ hψ Set.univ isOpen_univ
    (fun _ => r) (fun _ => t) (fun _ => ContinuousLinearEquiv.refl ℝ E2)
    contDiff_const.contDiffOn contDiff_const.contDiffOn contDiff_const.contDiffOn (fun _ _ => hr)
  exact ⟨(h 0 (Set.mem_univ _) z).1 (Or.inr hz), (h 0 (Set.mem_univ _) z).2⟩

theorem insertion_coord {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {r : ℝ} (hr : 0 < r)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (t : ℝ) (p base x : Site R R)
    (v : Sph 2) (sign : Fin 2) (q : Spins R 3) :
    let w := profileAt ψ r t frame (q base) v sign (faceOffset p x)
    (insertionMap ψ r t frame p base v sign q x : Amb 3) =
      shortestRotation (q base : Amb 3) w (q x : Amb 3) := by
  intro w
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl, DelInsertionImage.profileAt_norm hf]
    exact (plane_unit_far hψ hr t (faceOffset_ne_zero p x)).1
  let W : Sph 3 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hi : -1 < inner ℝ (q base : Amb 3) (W : Amb 3) :=
    DelInsertionImage.neg_one_lt_inner_profileAt hf ψ r t (q base) v sign (faceOffset_ne_zero p x)
  have h := (ShortestRotation.proof 3 (q base) W hi).1 (q x : Amb 3)
  have hn : ‖shortestRotation (q base : Amb 3) w (q x : Amb 3)‖ = 1 := h.trans (by simp)
  have hm : shortestRotation (q base : Amb 3) w (q x : Amb 3) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  change ((if h : shortestRotation (q base : Amb 3) w (q x : Amb 3) ≠ 0 then
    unitSpin _ h else q x : Sph 3) : Amb 3) = _
  rw [dite_eq_left hm]
  change hat _ = _
  rw [hat, hn, inv_one, one_smul]

theorem insertion_fixed {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {r : ℝ} (hr : 0 < r)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (t : ℝ) (p base x : Site R R)
    (v : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (hx : t = 0 ∨ 2 * r ≤ ‖faceOffset p x‖) :
    insertionMap ψ r t frame p base v sign q x = q x := by
  apply Subtype.ext
  rw [insertion_coord hψ hr hf]
  have hw : insertionProfile ψ r t (ContinuousLinearEquiv.refl ℝ E2) (faceOffset p x) =
      EuclideanSpace.single 2 1 := by
    rcases hx with rfl | hx
    · have hz : ‖faceOffset p x‖ ≠ 0 := norm_ne_zero_iff.mpr (faceOffset_ne_zero p x)
      ext i
      fin_cases i <;> simp [insertionProfile, hz]
    · exact (plane_unit_far hψ hr t (faceOffset_ne_zero p x)).2 hx
  rw [DelInsertionImage.profileAt_eq_base _ _ _ _ _ _ _ _ hw, Shortest.rotation_self]
  rfl

theorem exact_coord {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {r : ℝ} (hr : 0 < r)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (t : ℝ) (p x : Site R R)
    (b : Sph 3) (v : Sph 2) (sign : Fin 2) :
    (exactInsert ψ r t frame p 0 b v sign (fun _ => b) x : Amb 3) =
      profileAt ψ r t frame b v sign (faceOffset p x) := by
  let w := profileAt ψ r t frame b v sign (faceOffset p x)
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl, DelInsertionImage.profileAt_norm hf]
    exact (plane_unit_far hψ hr t (faceOffset_ne_zero p x)).1
  have hne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  simp only [exactInsert, sub_zero]
  split_ifs with hx
  · change hat w = w
    rw [hat, hw, inv_one, one_smul]
  · exact (DelInsertionImage.profileAt_eq_base ψ r t frame b v sign (faceOffset p x)
      ((plane_unit_far hψ hr t (faceOffset_ne_zero p x)).2 (le_of_not_gt hx))).symm

theorem plane_scale_smooth (ψ : ℝ → ℝ) (r s : ℝ) {z : E2} (hz : z ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun u : ℝ => insertionProfile ψ r (u * s) (ContinuousLinearEquiv.refl ℝ E2) z) := by
  let a (u : ℝ) := u * s * ψ (‖z‖ / r)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := by unfold a; fun_prop
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun u => ‖z‖^2 + a u ^ 2) :=
    contDiff_const.add (ha.pow 2)
  have hd0 (u : ℝ) : ‖z‖^2 + a u ^ 2 ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) (sq_nonneg _))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (((contDiff_const.mul ha).mul contDiff_const).div hd hd0 :
      ContDiff ℝ (⊤ : ℕ∞) (fun u => 2 * a u * z 0 / (‖z‖^2 + a u ^ 2)))
  · exact (((contDiff_const.mul ha).mul contDiff_const).div hd hd0 :
      ContDiff ℝ (⊤ : ℕ∞) (fun u => -2 * a u * z 1 / (‖z‖^2 + a u ^ 2)))
  · exact ((contDiff_const.sub (ha.pow 2)).div hd hd0 :
      ContDiff ℝ (⊤ : ℕ∞) (fun u => (‖z‖^2 - a u ^ 2) / (‖z‖^2 + a u ^ 2)))

end

end SigmaModel.DelMicroscopicInsertion
