module

public import YMFlow.M1.Proofs.Analytic.Periodic
public import Mathlib.Analysis.Complex.Schwarz
public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import YMFlow.Lib.Misc.Misc01

/-!
# The sets `A_a` and Lipschitz bounds from the Schwarz lemma (helper of Analytic)

`d(x) = |x - 2π round(x/2π)|` is the distance of `x` to `2πℤ`; `A_a` is open and `2π`-periodic,
`|h(x)|² ≥ 4a²/π²` at real `x ∈ A_a`, and a function holomorphic and bounded by `M` along a disc
`t ↦ x + t v`, `|t| < R`, moves by at most `2M|t|/R`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- The distance to `2πℤ`. -/
def d2 (x : ℝ) : ℝ := |x - 2 * Real.pi * (round (x / (2 * Real.pi)) : ℤ)|

theorem d2_eq (x : ℝ) : d2 x = 2 * Real.pi * |x / (2 * Real.pi) - round (x / (2 * Real.pi))| := by
  have hpi := Real.pi_pos
  unfold d2
  rw [show x - 2 * Real.pi * ((round (x / (2 * Real.pi)) : ℤ) : ℝ) =
    2 * Real.pi * (x / (2 * Real.pi) - round (x / (2 * Real.pi))) by field_simp,
    abs_mul, abs_of_pos (by positivity)]

theorem d2_le (x : ℝ) (n : ℤ) : d2 x ≤ |x - 2 * Real.pi * n| := by
  have hpi := Real.pi_pos
  rw [d2_eq, show x - 2 * Real.pi * n = 2 * Real.pi * (x / (2 * Real.pi) - n) by field_simp,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (round_le _ n) (by positivity)

theorem d2_le_pi (x : ℝ) : d2 x ≤ Real.pi := by
  have hpi := Real.pi_pos
  rw [d2_eq]
  have := abs_sub_round (x / (2 * Real.pi))
  nlinarith

theorem d2_lip (x y : ℝ) : d2 x ≤ d2 y + |x - y| := by
  refine (d2_le x (round (y / (2 * Real.pi)))).trans ?_
  unfold d2
  rw [add_comm]
  refine (abs_sub_le _ y _).trans (le_of_eq ?_)
  rfl

theorem d2_add_int (x : ℝ) (n : ℤ) : d2 (x + 2 * Real.pi * n) = d2 x := by
  refine le_antisymm ?_ ?_
  · refine (d2_le _ (round (x / (2 * Real.pi)) + n)).trans (le_of_eq ?_)
    unfold d2; congr 1; push_cast; ring
  · refine (d2_le _ (round ((x + 2 * Real.pi * n) / (2 * Real.pi)) - n)).trans (le_of_eq ?_)
    unfold d2; congr 1; push_cast; ring

theorem mem_awayA_iff {a : ℝ} {k : Dir → ℂ} : k ∈ awayA a ↔ ∃ α, a < d2 (k α).re := by
  constructor
  · rintro ⟨α, hα⟩; exact ⟨α, hα _⟩
  · rintro ⟨α, hα⟩; exact ⟨α, fun n => hα.trans_le (d2_le _ n)⟩

theorem awayA_shift {a : ℝ} (k : Dir → ℂ) (n : Pt ℤ) : k + shc n ∈ awayA a ↔ k ∈ awayA a := by
  simp only [mem_awayA_iff, Pi.add_apply, shc, Complex.add_re]
  have e : ∀ α, (2 * (Real.pi : ℂ) * ((n α : ℤ) : ℂ)).re = 2 * Real.pi * (n α : ℝ) := fun α => by
    simp
  simp only [e, d2_add_int]

theorem isOpen_awayA (a : ℝ) : IsOpen (awayA a) := by
  rw [Metric.isOpen_iff]
  intro k hk
  obtain ⟨α, hα⟩ := mem_awayA_iff.1 hk
  refine ⟨d2 (k α).re - a, by linarith, fun k' hk' => mem_awayA_iff.2 ⟨α, ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hk'
  have h1 : |(k' α).re - (k α).re| < d2 (k α).re - a := by
    have := norm_le_pi_norm (k' - k) α
    have h2 := Complex.abs_re_le_norm ((k' - k) α)
    simp only [Pi.sub_apply, Complex.sub_re] at h2 this
    linarith
  have := d2_lip (k α).re (k' α).re
  rw [abs_sub_comm] at h1
  linarith

theorem sin_sq_d2 (x : ℝ) : d2 x ^ 2 / Real.pi ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
  set n : ℤ := round (x / (2 * Real.pi))
  have h := Lib.Misc.sin_sq_lower (t := x - 2 * Real.pi * n) (d2_le_pi x)
  have e : Real.sin ((x - 2 * Real.pi * n) / 2) ^ 2 = Real.sin (x / 2) ^ 2 := by
    rw [show (x - 2 * Real.pi * n) / 2 = x / 2 - (n : ℤ) * Real.pi by ring, Real.sin_sub_int_mul_pi]
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; norm_num
    rw [mul_pow, h1]; ring
  rw [e] at h
  unfold d2 at *
  rwa [sq_abs] at *

theorem hsq_awayA {a : ℝ} (ha : 0 ≤ a) {x : Dir → ℝ} (hx : realK x ∈ awayA a) :
    4 * a ^ 2 / Real.pi ^ 2 ≤ hsq x := by
  obtain ⟨α, hα⟩ := mem_awayA_iff.1 hx
  simp only [realK, Complex.ofReal_re] at hα
  rw [Lib.Misc.hsq_eq]
  have h1 := sin_sq_d2 (x α)
  have h2 : a ^ 2 ≤ d2 (x α) ^ 2 := pow_le_pow_left₀ ha hα.le 2
  have h3 : 4 * Real.sin (x α / 2) ^ 2 ≤ ∑ i, 4 * Real.sin (x i / 2) ^ 2 :=
    Finset.single_le_sum (f := fun i => 4 * Real.sin (x i / 2) ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ α)
  have hpi := Real.pi_pos
  have h4 : a ^ 2 / Real.pi ^ 2 ≤ d2 (x α) ^ 2 / Real.pi ^ 2 := by gcongr
  have e : 4 * a ^ 2 / Real.pi ^ 2 = 4 * (a ^ 2 / Real.pi ^ 2) := by ring
  linarith

/-! ## The Schwarz lemma along a complex line -/

theorem lip_line {f : (Dir → ℂ) → ℂ} {x v : Dir → ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : ∀ t : ℂ, ‖t‖ < R → DifferentiableAt ℂ f (x + t • v))
    (hM : ∀ t : ℂ, ‖t‖ < R → ‖f (x + t • v)‖ ≤ M) {t : ℂ} (ht : ‖t‖ < R) :
    ‖f (x + t • v) - f x‖ ≤ 2 * M / R * ‖t‖ := by
  set g : ℂ → ℂ := fun t => f (x + t • v) with hgd
  have hg : DifferentiableOn ℂ g (Metric.ball 0 R) := fun s hs => by
    have hs' : ‖s‖ < R := by simpa using hs
    exact ((hd s hs').comp s
      ((differentiableAt_const x).add (differentiableAt_id.smul_const v))).differentiableWithinAt
  have h0 : g 0 = f x := by simp [g]
  have hmaps : Set.MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) (2 * M)) := fun s hs => by
    have hs' : ‖s‖ < R := by simpa using hs
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖g s‖ ≤ M := hM s hs'
    have h2 : ‖g 0‖ ≤ M := by rw [h0]; simpa using hM 0 (by simpa using hR)
    calc ‖g s - g 0‖ ≤ ‖g s‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmaps (by simpa using ht)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, h0] at this
  exact this

/-- The line through `realK x` in the direction `i·y/s`, `|y_α| < s`. -/
def lineDir (y : Dir → ℝ) (s : ℝ) : Dir → ℂ := fun α => Complex.I * ((y α / s : ℝ) : ℂ)

theorem line_at (x y : Dir → ℝ) {s : ℝ} (hs : 0 < s) :
    realK x + (s : ℂ) • lineDir y s = fun α => ((x α : ℂ) + (y α : ℂ) * Complex.I) := by
  funext α
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realK, lineDir]
  push_cast
  field_simp

theorem line_bounds (x y : Dir → ℝ) {s : ℝ} (hs : 0 < s) (hy : ∀ α, |y α| ≤ s) (t : ℂ)
    (α : Dir) : |((realK x + t • lineDir y s) α).re - x α| ≤ ‖t‖ ∧
      |((realK x + t • lineDir y s) α).im| ≤ ‖t‖ := by
  have hu : ‖Complex.I * ((y α / s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hs, div_le_one hs]
    exact hy α
  have hw : ‖t * (Complex.I * ((y α / s : ℝ) : ℂ))‖ ≤ ‖t‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hu
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realK, lineDir, Complex.add_re,
    Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, add_sub_cancel_left]
  exact ⟨(Complex.abs_re_le_norm _).trans hw, (Complex.abs_im_le_norm _).trans hw⟩

end YMFlow.M1.Analytic
