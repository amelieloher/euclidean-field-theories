module

public import SigmaModel.Proofs.Del.SmoothIncrement.RowBudget
public import SigmaModel.Proofs.Geom.Sampling.Moment
public import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# Homogeneous kernel comparison for DelSmoothIncrement
P2:L4486–4488. The folded kernel is summed in displacement order. Its
second moment identifies the linearized sum with the sampled Dirichlet energy.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact Del Sampling
open SigmaModel.Pred

noncomputable section

variable {R : ℕ} [NeZero R]

/-- Unfolding each folded row pairs a lattice displacement with its projected endpoint. -/
theorem sum_planeFold_mul {κ : Lattice → ℝ} (hκ : Summable fun p => |κ p|)
    (f : Site R R → Site R R → ℝ) :
    (∑ x, ∑ y, planeFold R (convKer κ) x y * f x y) =
      ∑' p, κ p * ∑ x, f x (x + (Periods.square R R).proj p) := by
  classical
  let T := Periods.square R R
  have hsum (x : Site R R) : Summable (fun p => κ p * f x (x + T.proj p)) := by
    have hF (y : Site R R) : |f x y| ≤ ∑ z, |f x z| :=
      Finset.single_le_sum (fun z _ => abs_nonneg (f x z)) (Finset.mem_univ y)
    refine (hκ.mul_right (∑ z, |f x z|)).of_norm_bounded fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)
  rw [show (fun p => κ p * ∑ x, f x (x + T.proj p)) =
    fun p => ∑ x, κ p * f x (x + T.proj p) by funext p; rw [Finset.mul_sum]]
  rw [Summable.tsum_finsetSum (fun x _ => hsum x)]
  apply Finset.sum_congr rfl
  intro x _
  have h := ((hsum x).hasSum.tsum_fiberwise (fun p => x + T.proj p)).tsum_eq
  rw [← h, tsum_fintype]
  apply Finset.sum_congr rfl
  intro y _
  let e : {p : Lattice // x + T.proj p = y} ≃ {p : Lattice // T.proj p = y - x} :=
    Equiv.subtypeEquivRight (fun p => by rw [add_comm x, ← eq_sub_iff_add_eq])
  rw [planeFold, LiftChartBounds.fold_conv_displacement, ← e.tsum_eq]
  have he (p : {p : Lattice // x + T.proj p = y}) : x + T.proj p = y := p.property
  rw [← tsum_mul_right]
  apply tsum_congr
  intro p
  rw [he p]
  rfl

variable {r h B : ℝ} {o : Site R R}

theorem summable_momentWeight {κ : Lattice → ℝ}
    (hκ : Summable (fun p => |κ p| * (1 + (stepNorm p : ℝ)) ^ 3)) :
    Summable (momentWeight κ) :=
  hκ.of_nonneg_of_le (momentWeight_nonneg κ) (fun p =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [DelCompactProfileEnergy.latticeVector_norm_le_stepNorm p]) 3)
      (abs_nonneg _))

theorem SamplePair.fold_linear_error {v w : JoinContField} {q q' : Spins R 3}
    (Q : SamplePair r h B o v w q q') {N θ : ℝ}
    (hN : 0 < N) (hhN : h * N ≤ 1) (hθ : 0 ≤ θ)
    (hm : ∀ a ∈ joinContRegion (200 * (r + 10)), ∀ b ∈ joinContRegion (200 * (r + 10)),
      ‖a - b‖ ≤ h * N →
        ‖fderiv ℝ v a - fderiv ℝ v b‖ + ‖fderiv ℝ w a - fderiv ℝ w b‖ ≤ θ)
    {κ : Lattice → ℝ} {M : ℝ}
    (hs : Summable (fun p => |κ p| * (1 + (stepNorm p : ℝ)) ^ 3))
    (hM : (∑' p, |κ p| * (1 + (stepNorm p : ℝ)) ^ 3) ≤ M) :
    |(∑ x, ∑ y, planeFold R (convKer κ) x y * chordIncrement q q' x y) -
      (∑' p, κ p * linearRow o r h v w p)| ≤
      ((4 * r + 11) ^ 2 * (4 * B * θ) +
        (4 * (B + 2) ^ 2 * (2 * r + 3) ^ 2 + (4 * r + 11) ^ 2 * (2 * B ^ 2)) / N) * M := by
  let A := (4 * r + 11) ^ 2 * (4 * B * θ) +
    (4 * (B + 2) ^ 2 * (2 * r + 3) ^ 2 + (4 * r + 11) ^ 2 * (2 * B ^ 2)) / N
  have hB := Q.derivative_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hκ : Summable (fun p => |κ p|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ stepNorm p))))
  have hsummable {f : Lattice → ℝ} {C : ℝ}
      (hf : ∀ p, |f p| ≤ C * (stepNorm p : ℝ) ^ 2) (hC : 0 ≤ C) :
      Summable (fun p => κ p * f p) := by
    refine (hs.mul_left C).of_norm_bounded fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hp : (0 : ℝ) ≤ stepNorm p := by positivity
    have hh : (stepNorm p : ℝ) ^ 2 ≤ (1 + (stepNorm p : ℝ)) ^ 3 := by
      nlinarith only [hp, sq_nonneg (stepNorm p : ℝ), pow_nonneg hp 3]
    calc
      _ ≤ |κ p| * (C * (stepNorm p : ℝ) ^ 2) := by gcongr; apply hf
      _ ≤ |κ p| * (C * (1 + (stepNorm p : ℝ)) ^ 3) := by gcongr
      _ = _ := by ring
  have hch := hsummable (Q.chord_row_bound) (by positivity)
  have hlin := hsummable (Q.linear_row_bound) (by positivity)
  rw [sum_planeFold_mul hκ]
  change |(∑' p, κ p * chordRow q q' p) - (∑' p, κ p * linearRow o r h v w p)| ≤ A * M
  rw [← hch.tsum_sub hlin]
  let f (p : Lattice) := κ p * chordRow q q' p - κ p * linearRow o r h v w p
  have hf (p : Lattice) : ‖f p‖ ≤ A * (|κ p| * (1 + (stepNorm p : ℝ)) ^ 3) := by
    simp only [f, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Q.row_error hN hhN hθ hm p) (abs_nonneg _)).trans_eq (by ring)
  have hf' := (hs.mul_left A).of_nonneg_of_le (fun p => norm_nonneg (f p)) hf
  calc
    _ ≤ ∑' p, ‖f p‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf'
    _ ≤ ∑' p, A * (|κ p| * (1 + (stepNorm p : ℝ)) ^ 3) := hf'.tsum_le_tsum hf (hs.mul_left A)
    _ ≤ A * M := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hM hA

private theorem linear_action_summable {κ : Lattice → ℝ} (hs : Summable (momentWeight κ))
    (L : E2 →L[ℝ] Amb 3) :
    Summable fun p => κ p * ‖L (latticeVector p)‖ ^ 2 := by
  refine (hs.mul_left (‖L‖ ^ 2)).of_norm_bounded fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖L (latticeVector p)‖)]
  calc
    _ ≤ |κ p| * (‖L‖ * ‖latticeVector p‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2) (abs_nonneg _)
    _ = ‖L‖ ^ 2 * (|κ p| * ‖latticeVector p‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (momentWeight_le κ p).1 (sq_nonneg _)

private theorem moment_density_error {κ : Lattice → ℝ} (hs : Summable (momentWeight κ))
    {δ B : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ i j : Fin 2, |(∑' p : Lattice, κ p * (p i : ℝ) * (p j : ℝ)) +
      (if i = j then 2 else 0)| ≤ δ) {v : JoinContField} {z : E2}
    (_hB : 0 ≤ B) (hb : ‖fderiv ℝ v z‖ ≤ B) :
    |(∑' p, κ p * ‖fderiv ℝ v z (latticeVector p)‖ ^ 2) + 4 * insertionEnergyDensity v z| ≤
      4 * δ * B ^ 2 := by
  have h := linear_moment_error hs hδ hm (fderiv ℝ v z)
  rw [show 4 * insertionEnergyDensity v z =
    2 * ∑ i : Fin 2, ‖fderiv ℝ v z (EuclideanSpace.single i 1)‖ ^ 2 by
    unfold insertionEnergyDensity; ring]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity))

/-- Contract the linearized chord with the normalized second moment of the kernel. -/
theorem SamplePair.linear_moment_comparison {v w : JoinContField} {q q' : Spins R 3}
    (Q : SamplePair r h B o v w q q') {κ : Lattice → ℝ}
    (hs : Summable (momentWeight κ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ i j : Fin 2, |(∑' p : Lattice, κ p * (p i : ℝ) * (p j : ℝ)) +
      (if i = j then 2 else 0)| ≤ δ) :
    |(∑' p, κ p * linearRow o r h v w p) + 4 * h ^ 2 *
      (∑' z : Lattice, (insertionEnergyDensity w (h • latticeVector z) -
        insertionEnergyDensity v (h • latticeVector z)))| ≤ (4 * r + 11) ^ 2 * (8 * δ * B ^ 2) := by
  let f (z : E2) := insertionEnergyDensity w z - insertionEnergyDensity v z
  let S := sampleSquare o r h
  have hz (z : Lattice) (hz : z ∉ sampleLift o r h) : f (h • latticeVector z) = 0 := by
    have hx : r < ‖h • latticeVector z‖ :=
      lt_of_not_ge (fun H => hz (Q.window.sampleLift_covers H))
    unfold f insertionEnergyDensity
    rw [fderiv_eq_of_agreesOutsideDisk Q.agrees_continuum hx, sub_self]
  have hsum : (∑' z : Lattice, f (h • latticeVector z)) = ∑ x ∈ S, f (nodePoint h o x) := by
    rw [tsum_eq_sum hz, sum_sampleLift]
    simp only [nodePoint_eq, S]
  have hlin (x : Site R R) : Summable (fun p => κ p *
      linearIncrement v w (nodePoint h o x) (latticeVector p)) := by
    simp only [linearIncrement, mul_sub]
    exact (linear_action_summable hs (fderiv ℝ w (nodePoint h o x))).sub
      (linear_action_summable hs (fderiv ℝ v (nodePoint h o x)))
  have hsumlin : (∑' p, κ p * linearRow o r h v w p) =
      h ^ 2 * ∑ x ∈ S, ∑' p, κ p * linearIncrement v w (nodePoint h o x) (latticeVector p) := by
    calc
      _ = ∑' p, h ^ 2 * ∑ x ∈ S, κ p *
          linearIncrement v w (nodePoint h o x) (latticeVector p) := by
        exact tsum_congr fun p => by simp only [linearRow, S, Finset.mul_sum, mul_left_comm]
      _ = _ := by rw [tsum_mul_left, Summable.tsum_finsetSum (fun x _ => hlin x)]
  have hB := Q.derivative_nonneg
  have herr (x : Site R R) (hx : x ∈ S) :
      |(∑' p, κ p * linearIncrement v w (nodePoint h o x) (latticeVector p)) +
        4 * f (nodePoint h o x)| ≤ 8 * δ * B ^ 2 := by
    let z := nodePoint h o x
    have hzn := Q.window.regular_mem (show h * siteDist x o ≤ 10 * (r + 5) by
      linarith [Q.window.sample_square_bound hx, Q.window.radius])
    have hv := moment_density_error hs hδ hm hB (Q.first.derivative z hzn)
    have hw := moment_density_error hs hδ hm hB (Q.second.derivative z hzn)
    simp only [linearIncrement, mul_sub, (linear_action_summable hs _).tsum_sub
      (linear_action_summable hs _)]
    dsimp [f]
    rw [mul_sub, sub_add_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  change |(∑' p, κ p * linearRow o r h v w p) + 4 * h ^ 2 * (∑' z, f (h • latticeVector z))| ≤ _
  rw [hsumlin, hsum, show 4 * h ^ 2 = h ^ 2 * 4 by ring, mul_assoc, ← mul_add, abs_mul,
    abs_of_nonneg (sq_nonneg h), Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ h ^ 2 * ∑ _x ∈ S, 8 * δ * B ^ 2 :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr))
        (sq_nonneg h)
    _ = ((S.card : ℝ) * h ^ 2) * (8 * δ * B ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Q.window.sample_square_card o) (by positivity)

end
end SigmaModel.DelSmoothIncrement
