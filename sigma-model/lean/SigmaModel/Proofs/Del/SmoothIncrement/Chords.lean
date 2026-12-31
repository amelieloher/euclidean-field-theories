module

public import SigmaModel.Proofs.Del.SmoothIncrement.Window
public import SigmaModel.Proofs.Del.SmoothIncrement.Smooth
import SigmaModel.Proofs.Compact.Quartic.Normalized

/-!
# Chords of actual samples for DelSmoothIncrement
P2:L4476–4486. Short chords in the sampling window follow the derivative bound,
and unit length controls chords whose lattice length exceeds the inverse mesh.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact CompactQuartic Del Bg.PathGeometry

noncomputable section

variable {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}

/-- The local readout of one smooth template. -/
structure Sample (r h B : ℝ) (o : Site R R) (v : JoinContField)
    (q : Spins R 3) : Prop where
  regular : JoinContRegular (200 * (r + 10)) v
  derivative : ∀ z ∈ joinContRegion (200 * (r + 10)), ‖fderiv ℝ v z‖ ≤ B
  read : ∀ x ∈ ball o (Nat.ceil (100 * (r + 10) / h)), (q x : Amb 3) = v (nodePoint h o x)

theorem Sample.lipschitz (H : Window r h R) {v : JoinContField} {q : Spins R 3}
    (Q : Sample r h B o v q) {x y : Site R R}
    (hx : h * siteDist x o ≤ 10 * (r + 5)) (hy : h * siteDist y o ≤ 10 * (r + 5))
    (hxy : h * siteDist x y ≤ 1) (hB : 0 ≤ B) :
    ‖(q y : Amb 3) - q x‖ ≤ B * (h * siteDist x y) := by
  let S := joinContRegion (200 * (r + 10))
  have hs : IsOpen S := Metric.isOpen_ball
  have hc : Convex ℝ S := convex_ball _ _
  have hd (z : E2) (hz : z ∈ S) : DifferentiableAt ℝ v z :=
    ((Q.regular.1.differentiableOn (by norm_num)) z hz).differentiableAt (hs.mem_nhds hz)
  rw [Q.read x (H.sample_mem hx), Q.read y (H.sample_mem hy)]
  exact (hc.norm_image_sub_le_of_norm_fderiv_le hd Q.derivative (H.regular_mem hx)
    (H.regular_mem hy)).trans (mul_le_mul_of_nonneg_left (H.node_displacement hx hxy) hB)

theorem Sample.touching_bound (H : Window r h R) {v : JoinContField} {q : Spins R 3}
    (Q : Sample r h B o v q) (hB : 0 ≤ B) {x y : Site R R}
    (hx : x ∈ ball o (Nat.ceil (r / h)) ∨ y ∈ ball o (Nat.ceil (r / h))) :
    ‖(q y : Amb 3) - q x‖ ≤ (B + 2) * (h * siteDist x y) := by
  have hhd : 0 ≤ h * (siteDist x y : ℝ) := mul_nonneg H.spacing.le (by positivity)
  by_cases hd : h * (siteDist x y : ℝ) ≤ 1
  · have hbound : h * (siteDist x o : ℝ) ≤ 10 * (r + 5) ∧
        h * (siteDist y o : ℝ) ≤ 10 * (r + 5) := by
      have ha : (siteDist x o : ℝ) ≤ siteDist x y + siteDist y o := by
        exact_mod_cast dist_triangle x y o
      have hb : (siteDist y o : ℝ) ≤ siteDist x y + siteDist x o := by
        rw [dist_comm x y]
        exact_mod_cast dist_triangle y x o
      rcases hx with hx | hy
      · have hx' := H.change_bound hx
        constructor <;> linarith [H.radius, mul_le_mul_of_nonneg_left hb H.spacing.le]
      · have hy' := H.change_bound hy
        constructor <;> linarith [H.radius, mul_le_mul_of_nonneg_left ha H.spacing.le]
    exact (Q.lipschitz H hbound.1 hbound.2 hd hB).trans
      (mul_le_mul_of_nonneg_right (by linarith) hhd)
  · have hch : ‖(q y : Amb 3) - q x‖ ≤ 2 := by
      simpa only [spin_norm, ← one_add_one_eq_two] using
        norm_sub_le (q y : Amb 3) (q x : Amb 3)
    exact hch.trans (by nlinarith)

theorem Sample.bond_bound (H : Window r h R) {v : JoinContField} {q : Spins R 3}
    (Q : Sample r h B o v q) (hB : 0 ≤ B) {e : Bond R}
    (hx : h * siteDist e.1 o ≤ 10 * (r + 5))
    (hy : h * siteDist e.tip o ≤ 10 * (r + 5)) :
    chord q e ≤ B * h := by
  have ht : siteDist e.1 e.tip ≤ 1 := dist_step_le e
  have hd : (siteDist e.1 e.tip : ℝ) ≤ 1 := by exact_mod_cast ht
  have hhd := mul_le_mul_of_nonneg_left hd H.spacing.le
  rw [mul_one] at hhd
  rw [chord, norm_sub_rev]
  exact (Q.lipschitz H hx hy (hhd.trans H.spacing_le) hB).trans
    (mul_le_mul_of_nonneg_left hhd hB)

end
end SigmaModel.DelSmoothIncrement
