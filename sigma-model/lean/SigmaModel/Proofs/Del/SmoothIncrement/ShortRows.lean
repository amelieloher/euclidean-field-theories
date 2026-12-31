module

public import SigmaModel.Proofs.Del.SmoothIncrement.SampleLift
import all SigmaModel.Proofs.Del.SmoothIncrement.Energy

/-!
# Short displacements in DelSmoothIncrement
P2:L4482–4486. Taylor comparison along each short chord turns the
difference of its squared lengths into a difference of squared directional derivatives.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact CompactQuartic Del Sampling DelCompactProfileEnergy Bg.PathGeometry

noncomputable section

/-- The difference of squared directional derivatives at one point. -/
@[expose] def linearIncrement (v w : JoinContField) (z d : E2) : ℝ :=
  ‖fderiv ℝ w z d‖ ^ 2 - ‖fderiv ℝ v z d‖ ^ 2

theorem linearIncrement_abs_le {v w : JoinContField} {z d : E2} {B : ℝ}
    (hv : ‖fderiv ℝ v z‖ ≤ B) (hw : ‖fderiv ℝ w z‖ ≤ B) :
    |linearIncrement v w z d| ≤ 2 * B ^ 2 * ‖d‖ ^ 2 := by
  have h (f : E2 →L[ℝ] Amb 3) (hf : ‖f‖ ≤ B) : ‖f d‖ ^ 2 ≤ (B * ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _))) 2
  dsimp [linearIncrement]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  nlinarith only [h _ hv, h _ hw]

variable {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}

/-- The samples and their common exterior, together with the bound supplied by the mesh. -/
structure SamplePair (r h B : ℝ) (o : Site R R) (v w : JoinContField)
    (q q' : Spins R 3) : Prop where
  window : Window r h R
  derivative_nonneg : 0 ≤ B
  first : Sample r h B o v q
  second : Sample r h B o w q'
  agrees : agreesOff (ball o (Nat.ceil (r / h))) q q'
  agrees_continuum : Set.EqOn v w (joinContDisk r)ᶜ

theorem short_chord_linearized (H : Window r h R) {v : JoinContField} {q : Spins R 3}
    (Q : Sample r h B o v q) {x : Site R R} (hx : x ∈ sampleSquare o r h) {p : Lattice}
    (hp : h * (stepNorm p : ℝ) ≤ 1) {θ : ℝ}
    (hm : ∀ a ∈ joinContRegion (200 * (r + 10)), ∀ b ∈ joinContRegion (200 * (r + 10)),
      ‖a - b‖ ≤ h * stepNorm p → ‖fderiv ℝ v a - fderiv ℝ v b‖ ≤ θ) :
    let y := x + (Periods.square R R).proj p
    |‖(q y : Amb 3) - q x‖ ^ 2 - h ^ 2 * ‖fderiv ℝ v (nodePoint h o x) (latticeVector p)‖ ^ 2|
      ≤ 2 * B * θ * h ^ 2 * (stepNorm p : ℝ) ^ 2 := by
  intro y
  let z := nodePoint h o x
  let S := Metric.closedBall z (h * (stepNorm p : ℝ))
  have hh := H.spacing
  have hx' := H.sample_square_bound hx
  have hd : (siteDist x y : ℝ) ≤ stepNorm p := by exact_mod_cast proj_add_dist x p
  have hy' : h * (siteDist y o : ℝ) ≤ 4 * r + 11 := by
    have ht : (siteDist y o : ℝ) ≤ siteDist x y + siteDist x o := by
      rw [dist_comm x y]
      exact_mod_cast dist_triangle y x o
    linarith [mul_le_mul_of_nonneg_left ht hh.le, mul_le_mul_of_nonneg_left hd hh.le]
  have hnode : nodePoint h o y - z = h • latticeVector p :=
    H.node_proj_add (by linarith [H.radius]) hp
  have hnorm : ‖nodePoint h o y - z‖ ≤ h * (stepNorm p : ℝ) := by
    rw [hnode, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (latticeVector_norm_le_stepNorm p) hh.le
  have hS : S ⊆ joinContRegion (200 * (r + 10)) := by
    intro u hu
    have hu' : ‖u - z‖ ≤ h * (stepNorm p : ℝ) := by simpa [S, dist_eq_norm] using hu
    have hb : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
    have hz : ‖z‖ ≤ h * siteDist x o := nodePoint_norm hh.le o x
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right]
    linarith [H.radius]
  have hzs : z ∈ S := Metric.mem_closedBall_self (by positivity)
  have hys : nodePoint h o y ∈ S := by simpa [S, dist_eq_norm] using hnorm
  have hf (u : E2) (hu : u ∈ S) : DifferentiableAt ℝ v u := by
    have hu' := hS hu
    exact (Q.regular.1.differentiableOn (by norm_num) u hu').differentiableAt
      (Metric.isOpen_ball.mem_nhds hu')
  have hθ : 0 ≤ θ := (norm_nonneg _).trans (hm z (hS hzs) z (hS hzs) (by
    rw [sub_self, norm_zero]
    positivity))
  have hB : 0 ≤ B := (norm_nonneg _).trans (Q.derivative z (hS hzs))
  have ht := (squared_chord_of_derivative_oscillation (convex_closedBall _ _) hzs hys hf
    (fun u hu => Q.derivative u (hS hu)) (fun u hu =>
      hm u (hS hu) z (hS hzs) (by simpa [S, dist_eq_norm] using hu))).2
  rw [← Q.read x (H.sample_mem (by linarith [H.radius])),
    ← Q.read y (H.sample_mem (by linarith [H.radius])), hnode, map_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow] at ht
  exact ht.trans (by
    calc
      _ ≤ 2 * B * θ * (h * (stepNorm p : ℝ)) ^ 2 := by
        rw [hnode] at hnorm
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
          (by positivity)
      _ = _ := by ring)

theorem SamplePair.short_row {v w : JoinContField} {q q' : Spins R 3}
    (Q : SamplePair r h B o v w q q') {p : Lattice}
    (hp : h * (stepNorm p : ℝ) ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hm : ∀ a ∈ joinContRegion (200 * (r + 10)), ∀ b ∈ joinContRegion (200 * (r + 10)),
      ‖a - b‖ ≤ h * stepNorm p →
        ‖fderiv ℝ v a - fderiv ℝ v b‖ + ‖fderiv ℝ w a - fderiv ℝ w b‖ ≤ θ) :
    |(∑ x, chordIncrement q q' x (x + (Periods.square R R).proj p)) -
      h ^ 2 * (∑ x ∈ sampleSquare o r h, linearIncrement v w
        (nodePoint h o x) (latticeVector p))| ≤
      (4 * r + 11) ^ 2 * (4 * B * θ) * (stepNorm p : ℝ) ^ 2 := by
  let y (x : Site R R) := x + (Periods.square R R).proj p
  have hh := Q.window.spacing
  have hzero (x : Site R R) (hx : x ∉ sampleSquare o r h) :
      chordIncrement q q' x (y x) = 0 := by
    apply chordIncrement_eq_zero Q.agrees
    · intro he
      exact hx (Q.window.sample_square_mem (by linarith [Q.window.change_bound he]))
    · intro he
      have hd : (siteDist x (y x) : ℝ) ≤ stepNorm p := by exact_mod_cast proj_add_dist x p
      have ht : (siteDist x o : ℝ) ≤ siteDist x (y x) + siteDist (y x) o := by
        exact_mod_cast dist_triangle x (y x) o
      apply hx (Q.window.sample_square_mem ?_)
      linarith [Q.window.change_bound he, mul_le_mul_of_nonneg_left ht hh.le,
        mul_le_mul_of_nonneg_left hd hh.le]
  change |(∑ x, chordIncrement q q' x (y x)) -
    h ^ 2 * (∑ x ∈ sampleSquare o r h, _)| ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ (sampleSquare o r h)) (fun x _ hx => hzero x hx),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (x : Site R R) (hx : x ∈ sampleSquare o r h) :
      |chordIncrement q q' x (y x) -
        h ^ 2 * linearIncrement v w (nodePoint h o x) (latticeVector p)| ≤
        4 * B * θ * h ^ 2 * (stepNorm p : ℝ) ^ 2 := by
    have hv := short_chord_linearized Q.window Q.first hx hp
      (fun a ha b hb hd => (le_add_of_nonneg_right (norm_nonneg _)).trans (hm a ha b hb hd))
    have hw := short_chord_linearized Q.window Q.second hx hp
      (fun a ha b hb hd => (le_add_of_nonneg_left (norm_nonneg _)).trans (hm a ha b hb hd))
    unfold chordIncrement linearIncrement
    rw [mul_sub, sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  calc
    _ ≤ ∑ _x ∈ sampleSquare o r h, 4 * B * θ * h ^ 2 * (stepNorm p : ℝ) ^ 2 :=
      Finset.sum_le_sum hb
    _ = (((sampleSquare o r h).card : ℝ) * h ^ 2) * (4 * B * θ) * (stepNorm p : ℝ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have := Q.derivative_nonneg
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Q.window.sample_square_card o) (by positivity))
        (by positivity)

end
end SigmaModel.DelSmoothIncrement
