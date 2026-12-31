module

public import SigmaModel.Proofs.Del.SmoothIncrement.ShortRows

/-!
# Absolute row budgets for DelSmoothIncrement
P2:L4482–4486. The third moment of the kernel absorbs the long-displacement tail
after using the squared-distance bound and counting changed endpoints.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact Del Sampling DelCompactProfileEnergy Bg.PathGeometry

noncomputable section

variable {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}

@[expose] def chordRow (q q' : Spins R 3) (p : Lattice) : ℝ :=
  ∑ x, chordIncrement q q' x (x + (Periods.square R R).proj p)

@[expose] def linearRow (o : Site R R) (r h : ℝ) (v w : JoinContField) (p : Lattice) : ℝ :=
  h ^ 2 * ∑ x ∈ sampleSquare o r h, linearIncrement v w (nodePoint h o x) (latticeVector p)

theorem SamplePair.chord_row_bound {v w : JoinContField} {q q' : Spins R 3}
    (Q : SamplePair r h B o v w q q') (p : Lattice) :
    |chordRow q q' p| ≤ 4 * (B + 2) ^ 2 * (2 * r + 3) ^ 2 * (stepNorm p : ℝ) ^ 2 := by
  classical
  let A := ball o (Nat.ceil (r / h))
  let d := (Periods.square R R).proj p
  let S := A ∪ A.image (fun x => x - d)
  have hcard : (S.card : ℝ) ≤ 2 * (A.card : ℝ) := by
    have h := (Finset.card_union_le A (A.image (fun x => x - d))).trans
      (Nat.add_le_add_left Finset.card_image_le _)
    change S.card ≤ A.card + A.card at h
    exact_mod_cast (show S.card ≤ 2 * A.card by omega)
  have hm (x : Site R R) : x ∈ S ↔ x ∈ A ∨ x + d ∈ A := by
    simp only [S, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr (by simpa)
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨x + d, hx, add_sub_cancel_right _ _⟩
  have hzero (x : Site R R) (hx : x ∉ S) : chordIncrement q q' x (x + d) = 0 :=
    chordIncrement_eq_zero Q.agrees (fun ha => hx ((hm x).2 (Or.inl ha)))
      (fun ha => hx ((hm x).2 (Or.inr ha)))
  change |∑ x, chordIncrement q q' x (x + d)| ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hzero x hx)]
  have hB := Q.derivative_nonneg
  calc
    _ ≤ ∑ x ∈ S, |chordIncrement q q' x (x + d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, 2 * (B + 2) ^ 2 * h ^ 2 * (stepNorm p : ℝ) ^ 2 :=
      Finset.sum_le_sum fun x hx => (chordIncrement_bound Q.window Q.first Q.second
        hB ((hm x).1 hx)).trans (by gcongr; exact proj_add_dist x p)
    _ = ((S.card : ℝ) * h ^ 2) * (2 * (B + 2) ^ 2 * (stepNorm p : ℝ) ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (2 * (2 * r + 3) ^ 2) * (2 * (B + 2) ^ 2 * (stepNorm p : ℝ) ^ 2) := by
      have hc := (mul_le_mul_of_nonneg_right hcard (sq_nonneg h)).trans
        (show 2 * (A.card : ℝ) * h ^ 2 ≤ 2 * (2 * r + 3) ^ 2 by
          have hh := mul_le_mul_of_nonneg_left (Q.window.changed_card o) (by norm_num : (0:ℝ) ≤ 2)
          convert hh using 1
          ring)
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem SamplePair.linear_row_bound {v w : JoinContField} {q q' : Spins R 3}
    (Q : SamplePair r h B o v w q q') (p : Lattice) :
    |linearRow o r h v w p| ≤ (4 * r + 11) ^ 2 * (2 * B ^ 2) * (stepNorm p : ℝ) ^ 2 := by
  have hb (x : Site R R) (hx : x ∈ sampleSquare o r h) :
      |linearIncrement v w (nodePoint h o x) (latticeVector p)| ≤
        2 * B ^ 2 * (stepNorm p : ℝ) ^ 2 := by
    have hnx := Q.window.regular_mem (show h * siteDist x o ≤ 10 * (r + 5) by
      linarith [Q.window.sample_square_bound hx, Q.window.radius])
    refine (linearIncrement_abs_le (Q.first.derivative _ hnx) (Q.second.derivative _ hnx)).trans ?_
    gcongr
    exact latticeVector_norm_le_stepNorm p
  simp only [linearRow, abs_mul, abs_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ h ^ 2 * (∑ _x ∈ sampleSquare o r h, 2 * B ^ 2 * (stepNorm p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb))
        (sq_nonneg h)
    _ = (((sampleSquare o r h).card : ℝ) * h ^ 2) * (2 * B ^ 2 * (stepNorm p : ℝ) ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (Q.window.sample_square_card o) (by positivity :
          0 ≤ 2 * B ^ 2 * (stepNorm p : ℝ) ^ 2)

theorem SamplePair.row_error {v w : JoinContField} {q q' : Spins R 3}
    (Q : SamplePair r h B o v w q q') {N θ : ℝ}
    (hN : 0 < N) (hhN : h * N ≤ 1) (hθ : 0 ≤ θ)
    (hm : ∀ a ∈ joinContRegion (200 * (r + 10)), ∀ b ∈ joinContRegion (200 * (r + 10)),
      ‖a - b‖ ≤ h * N →
        ‖fderiv ℝ v a - fderiv ℝ v b‖ + ‖fderiv ℝ w a - fderiv ℝ w b‖ ≤ θ)
    (p : Lattice) :
    |chordRow q q' p - linearRow o r h v w p| ≤
      ((4 * r + 11) ^ 2 * (4 * B * θ) +
        (4 * (B + 2) ^ 2 * (2 * r + 3) ^ 2 + (4 * r + 11) ^ 2 * (2 * B ^ 2)) / N) *
      (1 + (stepNorm p : ℝ)) ^ 3 := by
  let d : ℝ := stepNorm p
  let A := (4 * r + 11) ^ 2 * (4 * B * θ)
  let E := 4 * (B + 2) ^ 2 * (2 * r + 3) ^ 2 + (4 * r + 11) ^ 2 * (2 * B ^ 2)
  change _ ≤ (A + E / N) * (1 + d) ^ 3
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hB := Q.derivative_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  by_cases hs : d ≤ N
  · have hds : h * d ≤ h * N := mul_le_mul_of_nonneg_left hs Q.window.spacing.le
    have ht := Q.short_row (hds.trans hhN) hθ
      (fun a ha b hb hab => hm a ha b hb (hab.trans hds))
    change |chordRow q q' p - linearRow o r h v w p| ≤ A * d ^ 2 at ht
    refine ht.trans (mul_le_mul (le_add_of_nonneg_right (div_nonneg hE hN.le)) ?_ (sq_nonneg _) ?_)
    · nlinarith only [sq_nonneg d, pow_nonneg hd 3]
    · positivity
  · have h₁ := Q.chord_row_bound p
    have h₂ := Q.linear_row_bound p
    have h₃ : |chordRow q q' p - linearRow o r h v w p| ≤ E * d ^ 2 :=
      (abs_sub _ _).trans (by dsimp [E, d]; linarith only [h₁, h₂])
    have hNd : N * d ^ 2 ≤ (1 + d) ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hs) (sq_nonneg d), sq_nonneg d, hd]
    have he : d ^ 2 ≤ (1 + d) ^ 3 / N := (le_div_iff₀ hN).mpr (by simpa [mul_comm] using hNd)
    calc
      _ ≤ E * d ^ 2 := h₃
      _ ≤ E * ((1 + d) ^ 3 / N) := mul_le_mul_of_nonneg_left he hE
      _ = (E / N) * (1 + d) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)

end
end SigmaModel.DelSmoothIncrement
