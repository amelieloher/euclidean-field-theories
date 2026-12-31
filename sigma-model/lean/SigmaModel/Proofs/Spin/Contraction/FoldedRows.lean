module

public import SigmaModel.Proofs.Spin.Contraction.PredictionRows
public import SigmaModel.Proofs.Drift.HighPrediction.Rows
public import SigmaModel.Statements.Obs.Scalar

/-!
# Folding the prediction rows for SpinCentredContraction

L3439–L3444. The uniform planar estimates yield central and displacement
bounds on any compatible pair of periods.
-/

public section

namespace SigmaModel.SpinContraction

open DriftHighPrediction ObsTorus
open scoped Matrix

private theorem centreDist_index {g : StepGrid} (hg : g.IsLawful) (x y : Lattice) :
    euclNorm (g.index x - y) ≤ 1 + g.centreDist x y / g.side := by
  have hL : (0 : ℝ) < g.side := Nat.cast_pos.mpr hg.side_pos
  obtain ⟨_, hnear, hcentre⟩ := IndexSpread.proof g hg x x
  have h := norm_sub_le ((⟨g.centre (g.index x) 0 - x 0,
      g.centre (g.index x) 1 - x 1⟩ : ℂ))
    (⟨g.centre y 0 - x 0, g.centre y 1 - x 1⟩ : ℂ)
  have ht : g.side * euclNorm (g.index x - y) ≤
      g.centreDist x (g.index x) + g.centreDist x y := by
    rw [← hcentre]
    unfold StepGrid.centreDist
    simp only [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    convert h using 3 <;> ring
  apply le_of_mul_le_mul_left _ hL
  rw [mul_add, mul_one, mul_div_cancel₀ _ hL.ne']
  linarith

private theorem kernel_pointwise {X Y : Type} {d : X → Y → ℝ} {r B C : ℝ}
    {p : X → Y → ℝ} (h : KernelLe d r p B C) (x : X) (y : Y) :
    |p x y| ≤ B * Real.exp (-r * d x y) := by
  obtain ⟨hs, hb⟩ := h.1 x
  have h₁ := (hs.le_tsum y fun z _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans hb
  rw [Real.norm_eq_abs, mul_comm] at h₁
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 h₁

/-- Recenter the two planar estimates at the block index before folding. -/
theorem prediction_index_rows (hPred : Prediction.Stmt) (A : ℕ → ℝ) (F : FormClass) :
    ∃ (r M : ℝ) (L₀ : ℕ), 0 < r ∧ 0 < M ∧ ∀ g : StepGrid,
      g.IsRegular A → L₀ ≤ g.side →
      ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ), IsForm F κ → g.IsCovariance κ C →
      (∀ x Y, |g.pred C x Y| ≤ M * Real.exp (-r * euclNorm (g.index x - Y))) ∧
      (∀ x Y i, |g.pred C (x + unitStep i) Y - g.pred C x Y| ≤
        M / g.side * Real.exp (-r * euclNorm (g.index x - Y))) := by
  obtain ⟨r, B, L₀, hr, hB, H⟩ := hPred A F
  refine ⟨r, B * Real.exp r, L₀, hr, by positivity, fun g hg hL κ C hκ hC => ?_⟩
  have h := (H g hg hL κ C hκ hC).1
  have hexp (x Y : Lattice) :
      Real.exp (-r * (g.centreDist x Y / g.side)) ≤
        Real.exp r * Real.exp (-r * euclNorm (g.index x - Y)) := by
    rw [← Real.exp_add]
    have hm := mul_le_mul_of_nonneg_left (centreDist_index hg.1 x Y) hr.le
    exact Real.exp_le_exp.mpr (by linarith only [hm])
  constructor
  · intro x Y
    have hpt := kernel_pointwise (h [] (by simp)) x Y
    simp only [latticeDiff, List.length_nil, pow_zero, div_one] at hpt
    exact hpt.trans ((mul_le_mul_of_nonneg_left (hexp x Y) hB.le).trans_eq (by ring))
  · intro x Y i
    have hpt := kernel_pointwise (h [i] (by simp)) x Y
    simp only [latticeDiff, List.length_cons, List.length_nil, zero_add, pow_one] at hpt
    exact hpt.trans ((mul_le_mul_of_nonneg_left (hexp x Y)
      (div_nonneg hB.le (Nat.cast_nonneg _))).trans_eq (by ring))

/-- Unit quadratic input weights give uniform central and displacement bounds. -/
theorem folded_quadratic_rows {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
      (g : StepGrid), g.IsLawful →
      ∀ (P : Periods X) (Q : Periods Y), P.IsCoarse g Q →
      ∀ (p : Lattice → Lattice → ℝ),
        (∀ x Y Z, p (x + g.mat *ᵥ Z) (Y + Z) = p x Y) →
        (∀ x Y, |p x Y| ≤ M * Real.exp (-r * euclNorm (g.index x - Y))) →
        (∀ x Y i, |p (x + unitStep i) Y - p x Y| ≤
          M / g.side * Real.exp (-r * euclNorm (g.index x - Y))) →
        ∀ (o : X) (w : Y → E),
          (∀ y, ‖w y‖ ≤ Q.dist (P.blockOf g Q o) y ^ 2) →
          let u := fun x => ∑ y, foldKernel P.lift Q.proj p x y • w y
          ‖u o‖ ≤ B ∧
          (∀ x, P.dist o x ≤ g.side → ‖u x - u o‖ ≤ B / g.side * P.dist o x) ∧
          (∀ x, g.side ≤ P.dist o x → ‖u x - u o‖ ≤ B / g.side * P.dist o x ^ 2) := by
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let b := 2 * M * latticeExpSum a * Real.exp (4 * r)
  have hb : 0 < b := mul_pos (mul_pos (by positivity) (latticeExpSum_pos ha)) (Real.exp_pos _)
  let C := 4 / (a / 2) ^ 2
  let S := latticeExpSum (a / 2)
  have hS := latticeExpSum_pos (half_pos ha)
  let B := max (b * Real.exp (8 * r) * C * S) (b * (3 * C + 128) * S)
  have hB₁ : b * Real.exp (8 * r) * C * S ≤ B := le_max_left _ _
  have hB₂ : b * (3 * C + 128) * S ≤ B := le_max_right _ _
  have hC : 0 < C := by dsimp only [C]; positivity
  have hB : 0 < B := (show 0 < b * Real.exp (8 * r) * C * S by positivity).trans_le hB₁
  refine ⟨B, hB, ?_⟩
  intro X Y _ _ _ g hg P Q hP p ht hv hd o w hw
  obtain ⟨hv', hd'⟩ := folded_rows hg P Q hP ht hr hM hv hd
  let L := (g.side : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr hg.side_pos
  have hL₁ : 1 ≤ L := by
    change (1 : ℝ) ≤ (g.side : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hg.side_pos)
  let k := foldKernel P.lift Q.proj p
  let block := P.blockOf g Q
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hh := weighted_prediction_row Q (block o) (s := 0) ha hb.le (k o) w (hv' o)
      (fun y => by simpa only [add_zero] using hw y)
    refine hh.trans ?_
    have h := le_mul_of_one_le_right (show 0 ≤ b * C * S by positivity)
      (Real.one_le_exp (by positivity : 0 ≤ 8 * r))
    apply le_trans _ hB₁
    simpa only [C, S, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero,
      mul_assoc, mul_left_comm, mul_comm] using h
  · intro x hx
    have hh := weighted_prediction_difference P Q o x (block o) ha hb.le hL
      (show 0 ≤ 8 * r by positivity) hx k w (hd' o x) hw
    refine hh.trans ?_
    calc
      _ = (b * Real.exp (8 * r) * C * S) / L * P.dist o x := by dsimp only [C, S]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB₁ hL.le)
        (dist_nonneg P o x)
  · intro x hx
    have hh := weighted_prediction_difference_far P Q o x block ha hb.le hL₁ hx
      (blockOf_dist hg hP o x) k w hv' hw
    refine hh.trans ?_
    calc
      _ = (b * (3 * C + 128) * S) / L * P.dist o x ^ 2 := by dsimp only [C, S]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB₂ hL.le) (sq_nonneg _)

end SigmaModel.SpinContraction
