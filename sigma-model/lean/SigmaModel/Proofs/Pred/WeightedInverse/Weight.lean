module

public import SigmaModel.Proofs.Pred.WeightedInverse.Energy
public import SigmaModel.Proofs.Obs.Loads.Distance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Truncated exponential weights and symmetric error, P2:L2409–2418.
The scalar cosh estimate follows the argument in this repository's
`SigmaModel/Proofs/Bg/Kernels/Resolvent/CombesThomas.lean`.
-/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold

private theorem dist_sub_le (x y z : Lattice) :
    |(stepNorm (x-z) : ℝ) - stepNorm (y-z)| ≤ stepNorm (x-y) := by
  have h₁ := ObsLoads.stepNorm_add_le (x-y) (y-z)
  rw [show x-y+(y-z) = x-z by abel] at h₁
  have h₂ := ObsLoads.stepNorm_add_le (y-x) (x-z)
  rw [show y-x+(x-z) = y-z by abel, ← neg_sub x y, ObsLoads.stepNorm_neg] at h₂
  have h₁' : (stepNorm (x-z) : ℝ) ≤ stepNorm (x-y) + stepNorm (y-z) := by
    exact_mod_cast h₁
  have h₂' : (stepNorm (y-z) : ℝ) ≤ stepNorm (x-y) + stepNorm (x-z) := by
    exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem weight_log_lipschitz (L : ℕ) (a H : ℝ) (z : Lattice) (ha : 0 ≤ a / L)
    (x y : Lattice) :
    |min H (a * stepNorm (x-z) / L) - min H (a * stepNorm (y-z) / L)| ≤
      a / L * stepNorm (x-y) := by
  have h : |a * stepNorm (x-z) / L - a * stepNorm (y-z) / L| ≤
      a / L * stepNorm (x-y) := by
    rw [show a * stepNorm (x-z) / L - a * stepNorm (y-z) / L =
      (a/L) * ((stepNorm (x-z) : ℝ) - stepNorm (y-z)) by ring,
      abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (dist_sub_le x y z) ha
  rcases le_total H (a * stepNorm (x-z) / L) with hx | hx <;>
    rcases le_total H (a * stepNorm (y-z) / L) with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
    positivity
  · rw [min_eq_left hx, min_eq_right hy]
    rw [abs_of_nonneg (sub_nonneg.mpr hy)] 
    exact (sub_le_sub_right hx _).trans ((le_abs_self _).trans h)
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx)]
    exact (neg_le_neg (sub_le_sub_left hy _)).trans ((neg_le_abs _).trans h)
  · rwa [min_eq_right hx, min_eq_right hy]

private theorem cosh_error (s : ℝ) :
    0 ≤ Real.cosh s - 1 ∧ Real.cosh s - 1 ≤ |s| ^ 2 * Real.exp |s| := by
  have hn := Real.one_le_cosh s
  refine ⟨sub_nonneg.mpr hn, ?_⟩
  rw [← Real.cosh_abs s, Real.cosh_eq, Real.exp_neg]
  set u := |s|
  have hu : 0 ≤ u := abs_nonneg _
  have hp := Real.exp_pos u
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have hmul : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hfirst : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := Real.add_one_le_exp (-u)
    rw [Real.exp_neg] at h
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  refine le_of_not_gt fun hgt => ?_
  have hgt' := mul_lt_mul_of_pos_right hgt hp
  have hs := mul_le_mul hfirst hfirst (sub_nonneg.mpr he) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (Real.exp u))]

private theorem exp_error (s : ℝ) :
    |Real.exp s - 1| ≤ |s| * Real.exp |s| := by
  have hp := Real.exp_pos s
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hs))]
    have h := Real.add_one_le_exp (-s)
    rw [Real.exp_neg] at h
    have hh := mul_le_mul_of_nonneg_right h hp.le
    rw [add_mul, inv_mul_cancel₀ hp.ne'] at hh
    nlinarith
  · have hs' : s ≤ 0 := le_of_not_ge hs
    rw [abs_of_nonpos hs', abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hs'))]
    have h := Real.add_one_le_exp s
    have h₁ := Real.one_le_exp (neg_nonneg.mpr hs')
    calc
      _ ≤ -s := by linarith
      _ ≤ _ := le_mul_of_one_le_right (neg_nonneg.mpr hs') h₁

/-- Comparing a conjugated form to its symmetric part costs a second moment. -/
theorem conjugate_error {L : ℕ} {A : Lattice → Lattice → ℝ} {c B rate : ℝ}
    (hA : PlanePrecision L c B rate A) {a : ℝ} (_ha : 0 ≤ a / L)
    (har : a / L ≤ rate / L) {w v : Lattice → ℝ}
    (hw : ∀ x y, |w x - w y| ≤ a/L * stepNorm (x-y))
    (hv : Summable (fun x => v x^2)) :
    let E x y := A x y * (Real.cosh (w x - w y) - 1)
    Summable (fun p : Lattice × Lattice => |v p.1 * E p.1 p.2 * v p.2|) ∧
      (∑' p : Lattice × Lattice, |v p.1 * E p.1 p.2 * v p.2|) ≤
        (a / L)^2 * B * ∑' x, v x^2 := by
  intro E
  let K (x y : Lattice) := (a/L)^2 *
    (|A x y| * (stepNorm (x-y) : ℝ)^2 * Real.exp (rate/L * stepNorm (x-y)))
  have hK (x y : Lattice) : 0 ≤ K x y := by dsimp [K]; positivity
  have hsym (x y : Lattice) : K x y = K y x := by
    dsimp [K]
    rw [hA.1 x y, ← neg_sub x y, ObsLoads.stepNorm_neg]
  have hrow (x : Lattice) : Summable (K x) ∧ (∑' y, K x y) ≤ (a/L)^2*B := by
    obtain ⟨h₁, h₂⟩ := hA.2.2.1 x
    exact ⟨h₁.mul_left _, by
      dsimp [K]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩
  apply quadratic_majorant hv hK hsym hrow
  intro x y
  obtain ⟨h₀, h₁⟩ := cosh_error (w x - w y)
  have he : Real.exp |w x - w y| ≤ Real.exp (rate/L * stepNorm (x-y)) :=
    Real.exp_le_exp.mpr ((hw x y).trans (mul_le_mul_of_nonneg_right har (by positivity)))
  have hd : |w x - w y|^2 ≤ (a/L * stepNorm (x-y))^2 := by
    gcongr
    exact hw x y
  simp only [E, abs_mul, abs_of_nonneg h₀]
  calc
    _ ≤ |A x y| * ((a/L * stepNorm (x-y))^2 *
        Real.exp (rate/L * stepNorm (x-y))) :=
      mul_le_mul_of_nonneg_left (h₁.trans
        (mul_le_mul hd he (Real.exp_pos _).le (sq_nonneg _))) (abs_nonneg _)
    _ = K x y := by dsimp [K]; ring

/-- Pointwise edge ratio bounds for the truncated weight. -/
theorem weight_edge_ratio {L : ℕ} {a H : ℝ} {z : Lattice}
    (ha : 0 ≤ a/L) (ha' : a/L ≤ 1) (e : Edge) :
    let χ := weight L a z H
    (χ (e.1 + unitStep e.2) / χ e.1 ≤ Real.exp 1 ∧
      |χ (e.1 + unitStep e.2) / χ e.1 - 1| ≤ (a/L) * Real.exp 1) ∧
    (χ e.1 / χ (e.1 + unitStep e.2) ≤ Real.exp 1 ∧
      |χ e.1 / χ (e.1 + unitStep e.2) - 1| ≤ (a/L) * Real.exp 1) := by
  intro χ
  let w (x : Lattice) := min H (a * stepNorm (x-z) / L)
  let s := w (e.1 + unitStep e.2) - w e.1
  have hs : |s| ≤ a/L := by
    have h := weight_log_lipschitz L a H z ha (e.1 + unitStep e.2) e.1
    simpa [s, w, add_sub_cancel_left, ObsLoads.stepNorm_unit] using h
  have he : χ (e.1 + unitStep e.2) / χ e.1 = Real.exp s := by
    exact (Real.exp_sub _ _).symm
  have he' : χ e.1 / χ (e.1 + unitStep e.2) = Real.exp (-s) := by
    change Real.exp (w e.1) / Real.exp (w (e.1+unitStep e.2)) = Real.exp (-s)
    rw [← Real.exp_sub]
    congr 1
    dsimp [s]
    ring
  rw [he, he']
  have h₁ := Real.exp_le_exp.mpr (hs.trans ha')
  refine ⟨⟨Real.exp_le_exp.mpr ((le_abs_self s).trans (hs.trans ha')),
    (exp_error s).trans (mul_le_mul hs h₁ (Real.exp_pos _).le ha)⟩, ?_⟩
  rw [← abs_neg s] at hs h₁
  exact ⟨Real.exp_le_exp.mpr ((le_abs_self (-s)).trans (hs.trans ha')),
    (exp_error (-s)).trans (mul_le_mul hs h₁ (Real.exp_pos _).le ha)⟩

end SigmaModel.CutInverse

