module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Proofs.Stiff.GridStrip.Change
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Pred.Prediction.FibreDecay
import SigmaModel.Proofs.Pred.Prediction.RowProduct
import SigmaModel.Proofs.Pred.ReferenceForm.StripBounds
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Folding the reference Schur correction onto the output grid (towards `GridStrip`)

P2:L2933–2938. The Schur kernel of the equal grid is a convolution. Its fold is compared with the
finite Schur kernel of the cut grid and with the fold of the output reference form.
-/

public section

namespace SigmaModel.GridStrip

open Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix ENNReal

/-- Exponential mass of the fibres of a torus of side at least one. -/
@[expose] def FibreSum (c M : ℝ) : Prop :=
  ∀ (R : ℕ) [NeZero R], 1 ≤ R → ∀ (x : Lattice) (Y : Site R R),
    Summable (fun y : {y // (Periods.square R R).proj y = Y} =>
      Real.exp (-c * stepNorm (x - y.val))) ∧
    (∑' y : {y // (Periods.square R R).proj y = Y}, Real.exp (-c * stepNorm (x - y.val))) ≤
      M * Real.exp (-(c / 2) * siteDist ((Periods.square R R).proj x) Y)

theorem exists_fibreSum {c : ℝ} (hc : 0 < c) : ∃ M : ℝ, 0 < M ∧ FibreSum c M := by
  obtain ⟨M, hM, h⟩ := Pred.Prediction.fiber_exp_bound hc
  refine ⟨M, hM, fun R _ hR x Y => ?_⟩
  have h' := h R 1 one_pos (by exact_mod_cast hR) x Y
  simpa only [div_one] using h'

/-- The finite Schur kernel inherits the block decay of the prediction. -/
theorem schur_entry {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 10 ≤ g.L) {K : Matrix g.X g.X ℝ} {r D : ℝ}
    (hp : g.PredictionBound φ K r D) (y z : g.Y) :
    |GridSchur g φ K y z| ≤ (1 + D) * Real.exp (-r * siteDist y z) := by
  have hone : |(1 : Matrix g.Y g.Y ℝ) y z| ≤ Real.exp (-r * siteDist y z) := by
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      simp [siteDist]
    · rw [abs_zero]
      positivity
  have hmul : |(g.Q φ * g.P φ K) y z| ≤ D * Real.exp (-r * siteDist y z) := by
    have hle (x : g.X) : |g.Q φ y x * g.P φ K x z| ≤
        g.Q φ y x * (D * Real.exp (-r * siteDist y z)) := by
      rw [abs_mul, abs_of_nonneg (CompactGridFacts.Q_nonneg hφ g y x)]
      by_cases h : g.index x = y
      · refine mul_le_mul_of_nonneg_left ?_ (CompactGridFacts.Q_nonneg hφ g y x)
        have h' := hp x z 0
        rw [h] at h'
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) g.L)
          (abs_nonneg (g.P φ K (x + step g.fine g.fine 0) z - g.P φ K x z))
        linarith
      · have : g.Q φ y x = 0 := by simp [Grid.Q, Grid.raw, h]
        simp [this]
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => hle x).trans_eq ?_)
    rw [← Finset.sum_mul, CompactGridFacts.Q_sum hφ hg hL, one_mul]
  unfold GridSchur
  rw [Matrix.sub_apply]
  refine (abs_sub _ _).trans ?_
  linarith

private theorem lattice_summable {a : ℝ} (ha : 0 < a) (x : Lattice) :
    Summable (fun y : Lattice => Real.exp (-a * stepNorm (x - y))) := by
  have h := (Equiv.subLeft x).summable_iff.mpr (Pred.Prediction.step_exp_summable ha)
  exact h

/-- The fold of a plane convolution with exponential entries. -/
private theorem fold_entry {a B C : ℝ} {R : ℕ} [NeZero R] {f : Lattice → ℝ}
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B * Real.exp (-a * stepNorm x))
    (hfib : FibreSum a C) (hR : 1 ≤ R) (y z : Site R R) :
    Summable (fun w : {w // (Periods.square R R).proj w = z} =>
      f (w.val - (Periods.square R R).lift y)) ∧
    |∑' w : {w // (Periods.square R R).proj w = z},
      f (w.val - (Periods.square R R).lift y)| ≤
        B * C * Real.exp (-(a / 2) * siteDist y z) := by
  have h := hfib R hR ((Periods.square R R).lift y) z
  rw [(Periods.square R R).proj_lift] at h
  have hle (w : {w // (Periods.square R R).proj w = z}) :
      ‖f (w.val - (Periods.square R R).lift y)‖ ≤
        B * Real.exp (-a * stepNorm ((Periods.square R R).lift y - w.val)) := by
    refine (hf _).trans_eq ?_
    rw [← ObsLoads.stepNorm_neg, neg_sub]
  have hs := Summable.of_norm_bounded (h.1.mul_left B) hle
  refine ⟨hs, ?_⟩
  have hb := tsum_of_norm_bounded (h.1.mul_left B).hasSum hle
  rw [Real.norm_eq_abs, tsum_mul_left] at hb
  refine hb.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 hB

/-- A folded difference whose columns decay from the cuts. -/
private theorem fold_difference {R L : ℕ} [NeZero R] {N N' : Lattice → Lattice → ℝ}
    {K c β C : ℝ} (hK : 0 ≤ K) (hfib : FibreSum c C) (hR : 1 ≤ R)
    (hcol : ∀ W Y : Lattice, |N W Y - N' W Y| ≤
      K * Real.exp (-β * cutDistance ((Periods.square R R).proj Y) / L) *
        Real.exp (-c * stepNorm (W - Y)))
    (y z : Site R R)
    (hs : Summable (fun w : {w // (Periods.square R R).proj w = y} =>
      N' ((Periods.square R R).lift z) w.val)) :
    |planeFold R N z y - planeFold R N' z y| ≤
      K * C * Real.exp (-β * cutDistance y / L) * Real.exp (-(c / 2) * siteDist y z) := by
  have h := hfib R hR ((Periods.square R R).lift z) y
  rw [(Periods.square R R).proj_lift] at h
  have hle (w : {w // (Periods.square R R).proj w = y}) :
      ‖N ((Periods.square R R).lift z) w.val - N' ((Periods.square R R).lift z) w.val‖ ≤
        K * Real.exp (-β * cutDistance y / L) *
          Real.exp (-c * stepNorm ((Periods.square R R).lift z - w.val)) := by
    have hc := hcol ((Periods.square R R).lift z) w.val
    rw [w.property] at hc
    exact hc
  have hd := Summable.of_norm_bounded
    (h.1.mul_left (K * Real.exp (-β * cutDistance y / L))) hle
  have hN : Summable (fun w : {w // (Periods.square R R).proj w = y} =>
      N ((Periods.square R R).lift z) w.val) :=
    (hd.add hs).congr fun w => sub_add_cancel _ _
  have he : planeFold R N z y - planeFold R N' z y =
      ∑' w : {w // (Periods.square R R).proj w = y},
        (N ((Periods.square R R).lift z) w.val - N' ((Periods.square R R).lift z) w.val) :=
    (hN.tsum_sub hs).symm
  have hb := tsum_of_norm_bounded
    (h.1.mul_left (K * Real.exp (-β * cutDistance y / L))).hasSum hle
  rw [Real.norm_eq_abs, tsum_mul_left] at hb
  rw [he]
  refine hb.trans ?_
  have hd' : siteDist z y = siteDist y z := Bg.PathGeometry.dist_comm _ _
  have h2 := h.2
  rw [hd'] at h2
  refine (mul_le_mul_of_nonneg_left h2
    (show 0 ≤ K * Real.exp (-β * cutDistance y / L) by positivity)).trans_eq ?_
  ring

namespace Reference

variable {φ : ℝ → ℝ} {g : Grid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {a B : ℝ}

/-- The convolution kernel of the reference Schur correction. -/
theorem schur_conv (h : Reference φ g κ C a B) :
    LiftSchur g φ C = convKer (LiftSchur g φ C 0) := by
  funext Y Z
  have hs := h.schur_shift (-Y) Y Z
  rw [add_neg_cancel, ← sub_eq_add_neg] at hs
  exact hs.symm

theorem kernel_even (h : Reference φ g κ C a B) (z : Lattice) :
    LiftSchur g φ C 0 (-z) = LiftSchur g φ C 0 z := by
  have hs := h.schur_shift z 0 (-z)
  rw [zero_add, neg_add_cancel] at hs
  rw [← hs]
  exact h.schur_symm _ _

theorem kernel_bound (h : Reference φ g κ C a B) (x : Lattice) :
    |LiftSchur g φ C 0 x| ≤ (1 + B) * Real.exp (-a * stepNorm x) := by
  have hs := h.schur_decay 0 x
  rwa [zero_sub, ObsLoads.stepNorm_neg] at hs

private theorem fibre_summable (h : Reference φ g κ C a B) {R : ℕ} [NeZero R]
    (w w' : Site R R) :
    Summable (fun q : {q // (Periods.square R R).proj q = w} =>
      LiftSchur g φ C ((Periods.square R R).lift w') q.val) := by
  have hs := (lattice_summable h.a_pos ((Periods.square R R).lift w')).mul_left (1 + B)
  refine Summable.of_norm_bounded
    (hs.subtype {q | (Periods.square R R).proj q = w}) fun q => ?_
  exact h.schur_decay _ _

end Reference

/-- The output form against the reference correction: entries of the difference and of the
output form. -/
theorem output_form {φ : ℝ → ℝ} {g : Grid} {κ κ' : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} {a B h h' C_L b θ cK : ℝ}
    (href : Reference φ g κ C a B) (hh'0 : 0 < h') (hh'h : h' ≤ h) (hh'a : h' ≤ a / 2)
    (hCL : 0 ≤ C_L) (hb : 1 ≤ b) (hθ1 : 1 / 2 ≤ θ) (hcK : 2 * cK ≤ h' / 2)
    (hsum : Summable (fun x => |κ' x| * Real.exp (h * stepNorm x)))
    (hsym : ∀ x, κ' (quarterTurn x) = κ' x ∧ κ' (swapAxes x) = κ' x)
    (hdrift : driftStripNorm (fun y => θ * κ' y - LiftSchur g φ C 0 y) h ≤
      ENNReal.ofReal (C_L / b)) :
    (∀ x, |θ * κ' x - LiftSchur g φ C 0 x| ≤
      C_L / b * Real.exp (-(h' / 2) * stepNorm x)) ∧
    ∀ x, |κ' x| ≤ 2 * (C_L + 1 + B) * Real.exp (-2 * cK * stepNorm x) := by
  have hθ0 : 0 < θ := by linarith
  have hb0 : 0 < b := by linarith
  have hB := href.B_pos
  have ha := href.a_pos
  have hκ'even (x : Lattice) : κ' (-x) = κ' x := by
    have h2 : quarterTurn (quarterTurn x) = -x := by
      funext j
      fin_cases j <;> simp [quarterTurn]
    rw [← h2, (hsym _).1, (hsym _).1]
  have hfsum : Summable (fun x => |θ * κ' x - LiftSchur g φ C 0 x| *
      Real.exp (h' * stepNorm x)) := by
    have h1 : Summable (fun x => θ * (|κ' x| * Real.exp (h * stepNorm x)) +
        (1 + B) * Real.exp (-(a / 2) * stepNorm x)) :=
      (hsum.mul_left θ).add
        ((Pred.Prediction.step_exp_summable (show 0 < a / 2 by positivity)).mul_left _)
    refine h1.of_nonneg_of_le (fun x => by positivity) fun x => ?_
    have hx : (0 : ℝ) ≤ stepNorm x := Nat.cast_nonneg _
    have hfx : |θ * κ' x - LiftSchur g φ C 0 x| ≤
        θ * |κ' x| + |LiftSchur g φ C 0 x| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos hθ0]
    refine (mul_le_mul_of_nonneg_right hfx (Real.exp_nonneg _)).trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh'h hx)) (abs_nonneg _)) hθ0.le) ?_
    refine (mul_le_mul_of_nonneg_right (href.kernel_bound x) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hh'a hx]
  have hfb (x : Lattice) : |θ * κ' x - LiftSchur g φ C 0 x| ≤
      C_L / b * Real.exp (-(h' / 2) * stepNorm x) := by
    have hdn : driftStripNorm (fun y => θ * κ' y - LiftSchur g φ C 0 y) h' ≤
        ENNReal.ofReal (C_L / b) :=
      le_trans (iSup_mono fun q => iSup_le fun hq =>
        le_iSup_of_le (fun j => (hq j).trans_le hh'h) le_rfl) hdrift
    have hs : Summable (fun x => |θ * κ' x - LiftSchur g φ C 0 x| *
        Real.exp (h' * FreeStep.latticeSize x)) :=
      hfsum.congr fun x => by rw [PredReference.latticeSize_eq_stepNorm]
    have h := DriftSchur.stripKernelDecay hh'0 (div_nonneg hCL hb0.le) hs
      (fun x => by rw [hκ'even, href.kernel_even]) hdn x
    rwa [PredReference.latticeSize_eq_stepNorm] at h
  refine ⟨hfb, fun x => ?_⟩
  have hx : (0 : ℝ) ≤ stepNorm x := Nat.cast_nonneg _
  have hfx : |θ * κ' x - LiftSchur g φ C 0 x| ≤
      C_L * Real.exp (-2 * cK * stepNorm x) := by
    refine (hfb x).trans (mul_le_mul (div_le_self hCL hb) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) hCL)
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  have hNx : |LiftSchur g φ C 0 x| ≤ (1 + B) * Real.exp (-2 * cK * stepNorm x) := by
    refine (href.kernel_bound x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  have h1 : |θ * κ' x| ≤ (C_L + 1 + B) * Real.exp (-2 * cK * stepNorm x) := by
    have h := abs_add_le (θ * κ' x - LiftSchur g φ C 0 x) (LiftSchur g φ C 0 x)
    rw [sub_add_cancel] at h
    refine h.trans ((add_le_add hfx hNx).trans_eq ?_)
    ring
  rw [abs_mul, abs_of_pos hθ0] at h1
  have h2 := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg (κ' x))
  linarith

/-- The fold of the output form minus the fold of the reference correction. -/
theorem reference_error {φ : ℝ → ℝ} {g : Grid} {κ κ' : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} {a B e E θ Cs : ℝ} (href : Reference φ g κ C a B)
    (hfib : FibreSum e Cs) (hE : 0 ≤ E) (hθ : θ ≠ 0)
    (hf : ∀ x, |θ * κ' x - LiftSchur g φ C 0 x| ≤ E * Real.exp (-e * stepNorm x))
    {R : ℕ} [NeZero R] (hR : 1 ≤ R) (y z : Site R R) :
    |θ * planeFold R (convKer κ') y z - planeFold R (LiftSchur g φ C) y z| ≤
      E * Cs * Real.exp (-(e / 2) * siteDist y z) := by
  have h := fold_entry (R := R) hE hf hfib hR y z
  have hN : Summable (fun w : {w // (Periods.square R R).proj w = z} =>
      LiftSchur g φ C 0 (w.val - (Periods.square R R).lift y)) := by
    have hn := href.fibre_summable (R := R) z y
    rw [href.schur_conv] at hn
    exact hn
  have hκ : Summable (fun w : {w // (Periods.square R R).proj w = z} =>
      κ' (w.val - (Periods.square R R).lift y)) := by
    refine ((h.1.add hN).div_const θ).congr fun w => ?_
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hθ]
  have heq : (∑' w : {w // (Periods.square R R).proj w = z},
      (θ * κ' (w.val - (Periods.square R R).lift y) -
        LiftSchur g φ C 0 (w.val - (Periods.square R R).lift y))) =
      θ * planeFold R (convKer κ') y z - planeFold R (LiftSchur g φ C) y z := by
    rw [(hκ.mul_left θ).tsum_sub hN, tsum_mul_left]
    have h2 : planeFold R (LiftSchur g φ C) y z =
        ∑' w : {w // (Periods.square R R).proj w = z},
          LiftSchur g φ C 0 (w.val - (Periods.square R R).lift y) := by
      conv_lhs => rw [href.schur_conv]
      rfl
    rw [h2]
    rfl
  rw [← heq]
  exact h.2

/-- The finite reference Schur kernel against the fold of the reference correction. -/
theorem reference_change {φ : ℝ → ℝ} {g gbar : Grid} {κ : Lattice → ℝ}
    {Cbar G : Lattice → Lattice → ℝ} {a B K c β Cf : ℝ} (href : Reference φ gbar κ Cbar a B)
    (hfib : FibreSum c Cf) (hK : 0 ≤ K) {K₀ : Matrix g.X g.X ℝ} (hK₀ : K₀.transpose = K₀)
    (hG : planeFold g.coarse (LiftSchur g φ G) = GridSchur g φ K₀)
    (hcol : ∀ W Y : Lattice, |LiftSchur g φ G W Y - LiftSchur gbar φ Cbar W Y| ≤
      K * Real.exp (-β * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) *
        Real.exp (-c * stepNorm (W - Y))) (y z : g.Y) :
    |GridSchur g φ K₀ y z - planeFold g.coarse (LiftSchur gbar φ Cbar) y z| ≤
      K * Cf * Real.exp (-β * cutDistance y / g.L) * Real.exp (-(c / 2) * siteDist y z) := by
  have h := fold_difference (R := g.coarse) (L := g.L) (N := LiftSchur g φ G)
    (N' := LiftSchur gbar φ Cbar) hK hfib NeZero.one_le hcol y z (href.fibre_summable y z)
  rw [hG] at h
  have hsym1 : GridSchur g φ K₀ z y = GridSchur g φ K₀ y z := by
    have ht : (GridSchur g φ K₀).transpose = GridSchur g φ K₀ := by
      have hC : (g.C φ K₀).transpose = g.C φ K₀ := by
        unfold Grid.C Grid.A
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_transpose, hK₀]
      unfold GridSchur Grid.P
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hC, Matrix.mul_assoc]
    exact congrFun (congrFun ht y) z
  have hsym2 : planeFold g.coarse (LiftSchur gbar φ Cbar) z y =
      planeFold g.coarse (LiftSchur gbar φ Cbar) y z := by
    rw [href.schur_conv]
    exact LiftChartBounds.fold_conv_symmetric (Periods.square g.coarse g.coarse)
      href.kernel_even z y
  rwa [hsym1, hsym2] at h

end SigmaModel.GridStrip
