module

public import KPZ.Proofs.Sec11.LimitHeights.UpdateMeas
public import KPZ.Proofs.Sec11.LimitHeights.UpdateGrid
public import KPZ.Proofs.Sec11.LimitHeights.Moduli

/-! Interpolating the removal error on the disk of radius `M` from the points
in the disk of radius `M + 1` and removing the one-unit lag (Step 1 of the proof of Theorem 11.1).
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

private theorem compare_max {u v s t : ℝ} {ω : B.Ω} {y z : Plane} {Q e : ℝ}
    (h₁ : IsAttainedMax (objective B u s t ω y) (maximum B u s t ω y))
    (h₂ : IsAttainedMax (objective B v s t ω z) (maximum B v s t ω z))
    (h₁Q : ∀ x, objective B u s t ω y x = maximum B u s t ω y → ‖x‖ < Q)
    (h₂Q : ∀ x, objective B v s t ω z x = maximum B v s t ω z → ‖x‖ < Q)
    (h : ∀ x, ‖x‖ < Q → |objective B u s t ω y x - objective B v s t ω z x| ≤ e) :
    |maximum B u s t ω y - maximum B v s t ω z| ≤ e := by
  obtain ⟨hl, x, hx⟩ := h₁
  obtain ⟨hr, x', hx'⟩ := h₂
  have hp := abs_le.mp (h x (h₁Q x hx))
  have hp' := abs_le.mp (h x' (h₂Q x' hx'))
  exact abs_le.mpr ⟨by linarith only [hx', hp'.1, hl x'], by linarith only [hx, hp.2, hr x]⟩

theorem interpolate_update {M Q s t τ e : ℝ} {ω : B.Ω}
    (hT : 0 < B.T) (hmesh : 2 * B.T⁻¹ ≤ 1) (hτ : 2 * B.T⁻¹ ≤ τ)
    (hQ : M + 1 ≤ Q) (he : 0 ≤ e)
    (hconf : ∀ u ∈ ({s, lag B s} : Set ℝ), ∀ y : Plane, ‖y‖ < M + 1 →
      IsAttainedMax (objective B u s t ω y) (maximum B u s t ω y) ∧
        ∀ x, objective B u s t ω y x = maximum B u s t ω y → ‖x‖ < Q)
    (hgrid : ∀ i : updateGrid B M, let y := updateGridPoint B M i
      ‖y‖ < M + 1 → |B.heightSlice (lag B t) ω y - maximum B (lag B s) s t ω y| ≤ 2 * e)
    (hs : spaceOsc B Q (lag B t) τ ω ≤ ENNReal.ofReal e)
    (hk : kernelModulus Q τ (fun x y => B.landscape η s t x y ω)
      (fun x y => B.landscape η s t x y ω) ≤ ENNReal.ofReal e)
    (ht₁ : timeOsc B Q (lag B s) s ω ≤ ENNReal.ofReal e)
    (ht₂ : timeOsc B Q (lag B t) t ω ≤ ENNReal.ofReal e) :
    updateError B M s s t t ω ≤ ENNReal.ofReal (6 * e) := by
  unfold updateError
  refine iSup_le fun y => iSup_le fun hy => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨i, hi⟩ := grid_near (inv_pos.mpr hT) (le_of_lt hy)
  let z := updateGridPoint B M i
  have hyz : ‖y - z‖ ≤ 2 * B.T⁻¹ := hi
  have hz : ‖z‖ < M + 1 := by
    have hh := norm_add_le (z - y) y
    rw [sub_add_cancel, norm_sub_rev z y] at hh
    linarith only [hh, hyz, hmesh, hy]
  have hy₁ : ‖y‖ < M + 1 := hy.trans (lt_add_one _)
  have hyQ := hy₁.trans_le hQ
  have hzQ := hz.trans_le hQ
  have hmd : ‖y - z‖ ≤ τ := hyz.trans hτ
  have hys := hconf (lag B s) (by simp) y hy₁
  have hzs := hconf (lag B s) (by simp) z hz
  have hy₀ := hconf s (by simp) y hy₁
  have hspace : |B.heightSlice (lag B t) ω y - B.heightSlice (lag B t) ω z| ≤ e := by
    apply (ENNReal.ofReal_le_ofReal_iff he).mp
    refine le_trans ?_ hs
    unfold spaceOsc
    exact le_iSup_of_le y (le_iSup_of_le z (le_iSup
      (fun _ : ‖y‖ < Q ∧ ‖z‖ < Q ∧ ‖y - z‖ ≤ τ => ENNReal.ofReal
        |B.heightSlice (lag B t) ω y - B.heightSlice (lag B t) ω z|) ⟨hyQ, hzQ, hmd⟩))
  have hkernel (x : Plane) (hx : ‖x‖ < Q) :
      |objective B (lag B s) s t ω y x - objective B (lag B s) s t ω z x| ≤ e := by
    unfold objective
    rw [add_sub_add_left_eq_sub]
    apply (ENNReal.ofReal_le_ofReal_iff he).mp
    have hh : ‖x‖ < Q ∧ ‖y‖ < Q ∧ ‖x‖ < Q ∧ ‖z‖ < Q ∧ ‖x - x‖ + ‖y - z‖ ≤ τ :=
      ⟨hx, hyQ, hx, hzQ, by simpa only [sub_self, norm_zero, zero_add] using hmd⟩
    refine le_trans ?_ hk
    unfold kernelModulus
    exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le x (le_iSup_of_le z
      (le_iSup (fun _ : ‖x‖ < Q ∧ ‖y‖ < Q ∧ ‖x‖ < Q ∧ ‖z‖ < Q ∧ ‖x - x‖ + ‖y - z‖ ≤ τ =>
        ENNReal.ofReal |B.landscape η s t x y ω - B.landscape η s t x z ω|) hh))))
  have hmax := compare_max B hys.1 hzs.1 hys.2 hzs.2 hkernel
  have hstart (x : Plane) (hx : ‖x‖ < Q) :
      |objective B s s t ω y x - objective B (lag B s) s t ω y x| ≤ e := by
    unfold objective
    rw [add_sub_add_right_eq_sub]
    apply (ENNReal.ofReal_le_ofReal_iff he).mp
    refine le_trans ?_ ht₁
    unfold timeOsc
    exact le_iSup_of_le x (le_iSup (fun _ : ‖x‖ < Q => ENNReal.ofReal
      |B.heightSlice s ω x - B.heightSlice (lag B s) ω x|) hx)
  have hmaxlag := compare_max B hy₀.1 hys.1 hy₀.2 hys.2 hstart
  have hend : |B.heightSlice t ω y - B.heightSlice (lag B t) ω y| ≤ e := by
    apply (ENNReal.ofReal_le_ofReal_iff he).mp
    refine le_trans ?_ ht₂
    unfold timeOsc
    exact le_iSup_of_le y (le_iSup (fun _ : ‖y‖ < Q => ENNReal.ofReal
      |B.heightSlice t ω y - B.heightSlice (lag B t) ω y|) hyQ)
  have hgr := hgrid i hz
  change |B.heightSlice t ω y - maximum B s s t ω y| ≤ _
  have h₁ := abs_le.mp hend
  have h₂ := abs_le.mp hspace
  have h₃ := abs_le.mp hgr
  have h₄ := abs_le.mp hmax
  have h₅ := abs_le.mp hmaxlag
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1, h₃.1, h₄.2, h₅.2],
    by linarith only [h₁.2, h₂.2, h₃.2, h₄.1, h₅.1]⟩

end KPZ.LimitHeights
