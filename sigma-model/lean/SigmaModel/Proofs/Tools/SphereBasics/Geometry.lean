module

public import SigmaModel.Proofs.Loc.Chords.ChartChord
public import SigmaModel.Proofs.Loc.Score.GoodCharts

/-!
Sphere projection and chord estimates (L3040–L3064, L3439–L3470).
Use these for dimension-independent chart comparisons. Further chart velocity and
height estimates are in `LocScore.Chart` and `LocChordWindow`.
-/

public section

namespace SigmaModel.Tools

open Bg

/-- Every spin has unit ambient norm. -/
theorem spin_norm {n : ℕ} (q : Sph n) : ‖(q : Amb n)‖ = 1 :=
  LocChordWindow.spinNorm q

/-- Tangential projection at a spin is a contraction. -/
theorem spinProj_norm_le {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖spinProj e v‖ ≤ ‖v‖ :=
  LocChordWindow.proj_norm e v

/-- A chord of length at most one stays in the positive chart. -/
theorem inner_ge_half_of_chord {n : ℕ} (e q : Sph n) (h : ‖(q : Amb n) - e‖ ≤ 1) :
    1 / 2 ≤ inner ℝ (e : Amb n) q :=
  LocScore.inner_ge_of_chord e q h

/-- The scaled tangential coordinate is bounded by the scaled chord. -/
theorem chartCoord_norm_le_chord {n : ℕ} (b : ℝ) (e q : Sph n) :
    ‖LocScore.chartCoord b e q‖ ≤ Real.sqrt b * ‖(q : Amb n) - e‖ :=
  LocScore.chartCoord_le_chord b e q

/-- The chord between two unit spins has length at most two. -/
theorem chord_norm_le_two {n : ℕ} (e q : Sph n) : ‖(q : Amb n) - e‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans_eq (by rw [spin_norm, spin_norm]; norm_num)

/-- The projected difference of two spins is bounded by their chord. -/
theorem spinProj_sub_norm_le_chord {n : ℕ} (e q r : Sph n) :
    ‖spinProj e (q : Amb n) - spinProj e (r : Amb n)‖ ≤ ‖(q : Amb n) - r‖ := by
  rw [← LocChordWindow.proj_sub]
  exact spinProj_norm_le e _

/-- The height difference in a uniformly positive chart is Lipschitz in the projected chord. -/
theorem height_sub_abs_le_projected_chord {n : ℕ} {a : ℝ} (ha : 0 < a)
    (e q r : Sph n) (hq : a ≤ inner ℝ (e : Amb n) q) (hr : a ≤ inner ℝ (e : Amb n) r) :
    |inner ℝ (e : Amb n) q - inner ℝ (e : Amb n) r| ≤
      ‖spinProj e (q : Amb n) - spinProj e (r : Amb n)‖ / a := by
  let p := spinProj e (q : Amb n)
  let s := spinProj e (r : Amb n)
  let x := inner ℝ (e : Amb n) q
  let y := inner ℝ (e : Amb n) r
  change |x - y| ≤ ‖p - s‖ / a
  have hp : ‖p‖ ≤ 1 := (spinProj_norm_le e q).trans_eq (spin_norm q)
  have hs : ‖s‖ ≤ 1 := (spinProj_norm_le e r).trans_eq (spin_norm r)
  have hp' : ‖p‖ ^ 2 = 1 - x ^ 2 := by
    dsimp only [p, x]
    rw [LocChordWindow.proj_norm_sq, spin_norm, one_pow]
  have hs' : ‖s‖ ^ 2 = 1 - y ^ 2 := by
    dsimp only [s, y]
    rw [LocChordWindow.proj_norm_sq, spin_norm, one_pow]
  have hxy : 0 ≤ x + y := by dsimp [x, y]; linarith
  have hfactor : |x - y| * (x + y) = |‖s‖ - ‖p‖| * (‖s‖ + ‖p‖) := by
    rw [← abs_of_nonneg hxy, ← abs_mul,
      show (x - y) * (x + y) = ‖s‖ ^ 2 - ‖p‖ ^ 2 by linarith only [hp', hs'],
      show ‖s‖ ^ 2 - ‖p‖ ^ 2 = (‖s‖ - ‖p‖) * (‖s‖ + ‖p‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg s) (norm_nonneg p))]
  have hdiff : |‖s‖ - ‖p‖| ≤ ‖p - s‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le p s
  have h1 : 2 * a ≤ x + y := by dsimp [x, y]; linarith
  have h2 : ‖s‖ + ‖p‖ ≤ 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x - y))
  have h4 := mul_le_mul hdiff h2 (add_nonneg (norm_nonneg s) (norm_nonneg p))
    (norm_nonneg (p - s))
  apply (le_div_iff₀ ha).mpr
  linarith only [h3, h4, hfactor]

/-- Chords in a uniformly positive chart are controlled by differences of projected coordinates. -/
theorem chord_le_projected_chord {n : ℕ} {a : ℝ} (ha : 0 < a)
    (e q r : Sph n) (hq : a ≤ inner ℝ (e : Amb n) q) (hr : a ≤ inner ℝ (e : Amb n) r) :
    ‖(q : Amb n) - r‖ ≤ (1 + a⁻¹) *
      ‖spinProj e (q : Amb n) - spinProj e (r : Amb n)‖ := by
  let d := spinProj e (q : Amb n) - spinProj e (r : Amb n)
  let x := inner ℝ (e : Amb n) q - inner ℝ (e : Amb n) r
  have h : (q : Amb n) - r = d + x • (e : Amb n) := by
    simp only [d, x, spinProj, sub_smul]
    abel
  rw [h]
  change ‖d + x • (e : Amb n)‖ ≤ (1 + a⁻¹) * ‖d‖
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, spin_norm, mul_one]
  have hx : |x| ≤ ‖d‖ / a := height_sub_abs_le_projected_chord ha e q r hq hr
  calc
    _ ≤ ‖d‖ + ‖d‖ / a := add_le_add_right hx _
    _ = _ := by ring

end SigmaModel.Tools
