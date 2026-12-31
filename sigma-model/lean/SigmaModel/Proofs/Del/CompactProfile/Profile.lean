module

public import SigmaModel.Proofs.Del.CompactProfile.Coordinates
public import SigmaModel.Proofs.Del.CompactProfile.Frame
public import SigmaModel.Proofs.Geom.Profile.Regular
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Locality and chords for DelCompactProfileEnergy, P2:L3978–3990
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Compact Del Sampling

noncomputable section

variable {R : ℕ} [NeZero R]

def changedDisk (p : Site R R) (offset : E2) (u : ℝ) : Finset (Site R R) :=
  Finset.univ.filter fun x => ‖faceOffset p x - offset‖ < 2 * u

theorem mem_changedDisk {p x : Site R R} {offset : E2} {u : ℝ} :
    x ∈ changedDisk p offset u ↔ ‖faceOffset p x - offset‖ < 2 * u := by
  simp [changedDisk]

theorem changedDisk_card {p : Site R R} {offset : E2} {u : ℝ} (hu : 0 ≤ u) :
    ((changedDisk p offset u).card : ℝ) ≤ (4 * u + 3) ^ 2 := by
  have h : (changedDisk p offset u).card ≤ (gridBox (faceCentre offset) (2*u)).card := by
    apply Finset.card_le_card_of_injOn (faceLift p)
    · intro x hx
      apply mem_gridBox
      rw [← faceOffset_sub]
      exact (mem_changedDisk.mp hx).le
    · exact (faceLift_injective p).injOn
  exact (Nat.cast_le.mpr h).trans ((gridBox_card _ (by positivity)).trans_eq (by ring))

theorem changedDisk_near {p x y : Site R R} {offset : E2} {u : ℝ}
    (hR : 100 * (u+1) < (R : ℝ)) (hu : 1 ≤ u) (hoff : ‖offset‖ ≤ 1)
    (hx : x ∈ changedDisk p offset u) (hd : (siteDist x y : ℝ) ≤ u + 1) :
    ‖(faceOffset p x - offset) - (faceOffset p y - offset)‖ ≤ siteDist x y ∧
      ‖faceOffset p y - offset‖ ≤ 4 * u := by
  have hx' := mem_changedDisk.mp hx
  have hxp := faceLift_stepNorm_le (p := p) (x := x) hoff
  rw [faceLift_stepNorm] at hxp
  have hnear : 2 * (siteDist x p + siteDist x y) < R := by
    have hh : (2 : ℝ) * ((siteDist x p : ℝ) + siteDist x y) < R := by linarith
    exact_mod_cast hh
  have h := nearby_faceOffset hnear offset
  have ht := norm_sub_le (faceOffset p x - offset) (faceOffset p x - offset -
    (faceOffset p y - offset))
  rw [sub_sub_cancel] at ht
  exact ⟨h, by linarith⟩

theorem profile_chord_bound (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ)
    (ratio : ℝ) (hratio : 1 ≤ ratio) :
    ∃ A : ℝ, 0 < A ∧ ∀ (scale : ℝ), 1 ≤ scale →
    let f := insertionProfile ψ (ratio * scale) scale (ContinuousLinearEquiv.refl ℝ E2)
    (∀ z, ‖f z‖ = 1) ∧
    (∀ z, 2 * (ratio * scale) ≤ ‖z‖ → f z = EuclideanSpace.single 2 1) ∧
    (∀ x y, ‖f x - f y‖ ≤ (A / scale) * ‖x - y‖) := by
  let idE := ContinuousLinearEquiv.refl ℝ E2
  have hid : ‖idE.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  obtain ⟨A, hA, h⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl ratio hratio
  obtain ⟨hsmooth, hprofile⟩ := h idE hid hid
  refine ⟨A, hA, fun scale hs => ?_⟩
  have hs' : 0 < scale := by linarith
  obtain ⟨hn, hext, hd, _⟩ := hprofile scale hs'
  refine ⟨hn, fun z hz => hext z (by rwa [mul_assoc]), ?_⟩
  have hsm : ContDiff ℝ (1 : WithTop ℕ∞)
      (insertionProfile ψ (ratio * scale) scale idE) := by
    apply contDiffOn_univ.mp
    exact (hsmooth.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ => hs')
  intro x y
  exact (convex_univ : Convex ℝ (Set.univ : Set E2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsm.differentiable (by simp) z)
    (fun z _ => by simpa only [norm_iteratedFDeriv_one, pow_one] using hd 1 le_rfl (by decide) z)
    (Set.mem_univ y) (Set.mem_univ x)

section Insert

variable {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
variable (ψ : ℝ → ℝ) (u scale : ℝ) (p : Site R R) (offset : E2)
variable (b : Sph 3) (phase : Sph 2) (sign : Fin 2)

local notation "f" => insertionProfile ψ u scale (ContinuousLinearEquiv.refl ℝ E2)

theorem exactInsert_on (hunit : ∀ z, ‖f z‖ = 1) (q : Spins R 3) {x : Site R R}
    (hx : x ∈ changedDisk p offset u) :
    (exactInsert ψ u scale frame p offset b phase sign q x : Amb 3) =
      profileFrame hf b phase sign (f (faceOffset p x - offset)) := by
  have hw : ‖profileAt ψ u scale frame b phase sign (faceOffset p x - offset)‖ = 1 := by
    rw [← profileFrame_apply hf, LinearIsometry.norm_map, hunit]
  have hn := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  unfold exactInsert
  simp [mem_changedDisk.mp hx, hn, unitSpin, hat, hw, profileFrame_apply hf]

theorem exactInsert_off (q : Spins R 3) {x : Site R R} (hx : x ∉ changedDisk p offset u) :
    exactInsert ψ u scale frame p offset b phase sign q x = q x := by
  simp [exactInsert, ← mem_changedDisk, hx]

theorem exactInsert_read (hunit : ∀ z, ‖f z‖ = 1)
    (hext : ∀ z, 2*u ≤ ‖z‖ → f z = EuclideanSpace.single 2 1)
    (q : Spins R 3) {x : Site R R} (hx : x ∈ changedDisk p offset u ∨ q x = b) :
    (exactInsert ψ u scale frame p offset b phase sign q x : Amb 3) =
      profileFrame hf b phase sign (f (faceOffset p x - offset)) := by
  by_cases h : x ∈ changedDisk p offset u
  · exact exactInsert_on hf ψ u scale p offset b phase sign hunit q h
  · rw [exactInsert_off (frame := frame) ψ u scale p offset b phase sign q h,
      hx.resolve_left h, hext _ (le_of_not_gt (fun hh => h (mem_changedDisk.mpr hh))),
      profileFrame_pole]

end Insert

end
end SigmaModel.DelCompactProfileEnergy
