module

public import SigmaModel.Proofs.Del.SmoothIncrement.ChordBudget
public import SigmaModel.Proofs.Stiff.JetStep.Torus
import all SigmaModel.Proofs.Del.CompactProfile.Coordinates

/-!
# Reindexing the sampled increment for DelSmoothIncrement
P2:L4482–4488. Use one buffered square for short displacements, and lift it
injectively into the plane.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact CompactQuartic Del Sampling DelCompactProfileEnergy Bg.PathGeometry

noncomputable section

variable {R : ℕ} [NeZero R] {r h : ℝ} {o : Site R R}

/-- The buffered coordinate square that contains both ends of every short changed chord. -/
@[expose] def sampleSquare (o : Site R R) (r h : ℝ) : Finset (Site R R) :=
  ball o (Nat.ceil ((2 * r + 4) / h))

/-- The unwrapped plane sites belonging to the sampling square. -/
@[expose] def sampleLift (o : Site R R) (r h : ℝ) : Finset Lattice :=
  (sampleSquare o r h).image (faceLift o)

omit [NeZero R] in
private theorem Window.sample_radius (H : Window r h R) :
    h * (Nat.ceil ((2 * r + 4) / h) : ℝ) ≤ 2 * r + 5 := by
  have h₁ := Nat.ceil_lt_add_one
    (div_nonneg (show 0 ≤ 2 * r + 4 by linarith [H.radius]) H.spacing.le)
  have ht := mul_lt_mul_of_pos_left h₁ H.spacing
  rw [mul_add, mul_one, show h * ((2 * r + 4) / h) = 2 * r + 4 by field_simp [H.spacing.ne']] at ht
  linarith [H.spacing_le]

omit [NeZero R] in
theorem Window.sample_square_bound (H : Window r h R) {x : Site R R}
    (hx : x ∈ sampleSquare o r h) :
    h * siteDist x o ≤ 4 * r + 10 := by
  have hd : (siteDist x o : ℝ) ≤ 2 * (Nat.ceil ((2 * r + 4) / h) : ℝ) := by
    rw [dist_comm]
    exact_mod_cast ball_dist_le o x _ hx
  linarith [mul_le_mul_of_nonneg_left hd H.spacing.le, H.sample_radius]

omit [NeZero R] in
theorem Window.sample_square_mem (H : Window r h R) {x : Site R R}
    (hx : h * siteDist x o ≤ 2 * r + 4) : x ∈ sampleSquare o r h := by
  apply ball_contains_dist
  rw [dist_comm]
  have h := ((le_div_iff₀ H.spacing).2 (by simpa [mul_comm] using hx)).trans
    (Nat.le_ceil ((2 * r + 4) / h))
  exact_mod_cast h

omit [NeZero R] in
theorem Window.sample_square_card (H : Window r h R) (o : Site R R) :
    ((sampleSquare o r h).card : ℝ) * h ^ 2 ≤ (4 * r + 11) ^ 2 := by
  have hc : ((sampleSquare o r h).card : ℝ) ≤
      (2 * (Nat.ceil ((2 * r + 4) / h) : ℝ) + 1) ^ 2 := by
    exact_mod_cast ball_card_le_square o (Nat.ceil ((2 * r + 4) / h))
  have hh := H.spacing
  calc
    _ ≤ (2 * (Nat.ceil ((2 * r + 4) / h) : ℝ) + 1) ^ 2 * h ^ 2 := by gcongr
    _ = (2 * (h * (Nat.ceil ((2 * r + 4) / h) : ℝ)) + h) ^ 2 := by ring
    _ ≤ (4 * r + 11) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [H.sample_radius, H.spacing_le]) 2

theorem proj_add_dist (x : Site R R) (p : Lattice) :
    siteDist x (x + (Periods.square R R).proj p) ≤ stepNorm p := by
  apply ReferenceJetStep.siteDist_le_stepNorm x _ p
  abel

theorem Window.node_proj_add (H : Window r h R) {x : Site R R} {p : Lattice}
    (hx : h * siteDist x o ≤ 10 * (r + 5)) (hp : h * stepNorm p ≤ 1) :
    nodePoint h o (x + (Periods.square R R).proj p) - nodePoint h o x =
      h • latticeVector p := by
  let y := x + (Periods.square R R).proj p
  have hd : (siteDist x y : ℝ) ≤ stepNorm p := by exact_mod_cast proj_add_dist x p
  have hdy := mul_le_mul_of_nonneg_left hd H.spacing.le
  have hs : (2 : ℝ) * ((siteDist x o : ℝ) + siteDist x y) < R := by
    by_contra! he
    nlinarith [H.side_mul, H.radius, mul_le_mul_of_nonneg_left he H.spacing.le]
  have hpp : (2 : ℝ) * (stepNorm p : ℝ) < R := by
    by_contra! he
    nlinarith [H.side_mul, H.radius, mul_le_mul_of_nonneg_left he H.spacing.le]
  rw [nodePoint_sub (by exact_mod_cast hs)]
  rw [show faceLift x y = p from faceLift_project x p (by exact_mod_cast hpp)]

theorem Window.sampleLift_covers (H : Window r h R) {z : Lattice}
    (hz : ‖h • latticeVector z‖ ≤ r) : z ∈ sampleLift o r h := by
  have hn := stepNorm_le_twice_latticeVector z
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos H.spacing] at hz
  have hl : h * (stepNorm z : ℝ) ≤ 2 * r := by
    linarith [mul_le_mul_of_nonneg_left hn H.spacing.le]
  have hs : (2 : ℝ) * (stepNorm z : ℝ) < R := by
    by_contra! he
    nlinarith [H.side_mul, H.radius, mul_le_mul_of_nonneg_left he H.spacing.le]
  refine Finset.mem_image.mpr ⟨faceProject o z, H.sample_square_mem ?_, ?_⟩
  · have hd : (siteDist (faceProject o z) o : ℝ) ≤ stepNorm z := by
      rw [dist_comm]
      exact_mod_cast proj_add_dist o z
    linarith [mul_le_mul_of_nonneg_left hd H.spacing.le]
  · exact faceLift_project o z (by exact_mod_cast hs)

omit [NeZero R] in
theorem sum_sampleLift (f : Lattice → ℝ) :
    ∑ z ∈ sampleLift o r h, f z = ∑ x ∈ sampleSquare o r h, f (faceLift o x) :=
  Finset.sum_image (faceLift_injective o).injOn

end
end SigmaModel.DelSmoothIncrement
