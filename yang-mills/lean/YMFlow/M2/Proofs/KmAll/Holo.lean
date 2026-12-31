module

public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Topology
public import YMFlow.M1.Defs.Forms
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor11

/-!
# KmAll: the analytic extension of the symbol of a kernel with exponential decay

If `|Y((0,i),(z,i'))| ≤ A e^{-3μ|z|}` and `8ν ≤ μ`, the series `Σ_z Y((0,i),(z,i')) e^{ik·z}` converges
on the strip `|Im k_α| < 4ν` with terms at most `A e^{-μ|z|}` (`|e^{ik·z}| ≤ e^{16ν|z|}`), and its
derivatives are summable, so it is holomorphic (`hasFDerivAt_tsum_of_isPreconnected`), `2π`-periodic,
bounded, and equal to `Ŷ` at real `k`. This replaces the contour argument of 06:256 for `K_∞`; it is
used for every `K_m` too, so that the constants do not depend on `m`. `isOpen_strip` is copied from M1
`Proofs/KmStrip/Shift.lean`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow
open scoped ENNReal

/-! ## The lattice sum `Σ_z e^{-μ|z|}` -/

/-- A bound of `Σ_z e^{-μ|z|}`. -/
def geoT (μ : ℝ) : ℝ := (Lib.Series.sgeo (μ / 2) ^ 4).toReal

theorem sum_natAbs_pdist (x : Pt ℤ) : ∑ α, (x α - (0 : Pt ℤ) α).natAbs ≤ 4 * pdist 0 x :=
  Lib.Series.sum_natAbs_le _ _ fun α => Lib.Series.natAbs_le_pdist 0 x α

theorem tsum_expd_ennreal {μ : ℝ} (hμ : 0 < μ) :
    ∑' z : Pt ℤ, ENNReal.ofReal (Real.exp (-(μ * (pdist 0 z : ℝ)))) ≤ Lib.Series.sgeo (μ / 2) ^ 4 := by
  have h := Lib.Series.tsum_le_sgeo (half_pos hμ) 0 (fun x => pdist 0 x) sum_natAbs_pdist
  have e : ∀ z : Pt ℤ, -(2 * (μ / 2)) * (pdist 0 z : ℝ) = -(μ * (pdist 0 z : ℝ)) := fun z => by ring
  simp only [e] at h
  exact h

theorem summable_expd {μ : ℝ} (hμ : 0 < μ) :
    Summable fun z : Pt ℤ => Real.exp (-(μ * (pdist 0 z : ℝ))) := by
  have hne : ∑' z : Pt ℤ, ENNReal.ofReal (Real.exp (-(μ * (pdist 0 z : ℝ)))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top (Lib.Series.sgeo_lt_top (half_pos hμ)).ne) (tsum_expd_ennreal hμ)
  refine (ENNReal.summable_toReal hne).congr fun z => ?_
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

theorem tsum_expd_le {μ : ℝ} (hμ : 0 < μ) :
    ∑' z : Pt ℤ, Real.exp (-(μ * (pdist 0 z : ℝ))) ≤ geoT μ := by
  have hne : ∑' z : Pt ℤ, ENNReal.ofReal (Real.exp (-(μ * (pdist 0 z : ℝ)))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top (Lib.Series.sgeo_lt_top (half_pos hμ)).ne) (tsum_expd_ennreal hμ)
  have e := ENNReal.tsum_toReal_eq (f := fun z : Pt ℤ => ENNReal.ofReal (Real.exp (-(μ * (pdist 0 z : ℝ)))))
    fun _ => ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at e
  rw [← e]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top (Lib.Series.sgeo_lt_top (half_pos hμ)).ne)
    (tsum_expd_ennreal hμ)

theorem geoT_nonneg (μ : ℝ) : 0 ≤ geoT μ := ENNReal.toReal_nonneg

theorem summable_d_expd {μ : ℝ} (hμ : 0 < μ) :
    Summable fun z : Pt ℤ => (pdist 0 z : ℝ) * Real.exp (-(μ * (pdist 0 z : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
    ((summable_expd (half_pos hμ)).mul_left (2 / μ))
  set d : ℝ := (pdist 0 z : ℝ)
  have hd : 0 ≤ d := by positivity
  have h2 : Real.exp (-(μ * d)) = Real.exp (-(μ / 2 * d)) * Real.exp (-(μ / 2 * d)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : μ / 2 * d * Real.exp (-(μ / 2 * d)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (μ / 2 * d)]
  have h4 : d * Real.exp (-(μ / 2 * d)) ≤ 2 / μ := by
    rw [le_div_iff₀ hμ]; nlinarith [h3]
  calc d * Real.exp (-(μ * d)) = (d * Real.exp (-(μ / 2 * d))) * Real.exp (-(μ / 2 * d)) := by
        rw [h2]; ring
    _ ≤ 2 / μ * Real.exp (-(μ / 2 * d)) := by gcongr

/-! ## The strip -/

/-- `|e^{ik·z}| ≤ e^{16ν|z|}` on the strip `|Im k_α| < 4ν`. -/
theorem norm_wave_le {ν : ℝ} {k : Dir → ℂ} (hk : k ∈ stripS (4 * ν)) (z : Pt ℤ) :
    ‖Complex.exp (Complex.I * ∑ a, k a * (z a : ℂ))‖ ≤ Real.exp (16 * ν * (pdist 0 z : ℝ)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have e : (Complex.I * ∑ a, k a * (z a : ℂ)).re = ∑ a, -((k a).im * ((z a : ℤ) : ℝ)) := by
    simp [Complex.mul_re, Complex.re_sum, Complex.im_sum]
  rw [e]
  have hb : ∀ a ∈ (Finset.univ : Finset Dir), -((k a).im * ((z a : ℤ) : ℝ)) ≤
      4 * ν * (pdist 0 z : ℝ) := fun a _ => by
    have h1 := hk a
    have h2 := Lib.Taylor.abs_coord_le_QuadEven z a
    have h3 : -((k a).im * ((z a : ℤ) : ℝ)) ≤ |(k a).im| * |((z a : ℤ) : ℝ)| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h4 : 0 ≤ |((z a : ℤ) : ℝ)| := abs_nonneg _
    nlinarith [abs_nonneg (k a).im]
  calc _ ≤ ∑ _a : Dir, 4 * ν * (pdist 0 z : ℝ) := Finset.sum_le_sum hb
    _ = _ := by simp; ring

/-! ## The series -/

/-- The term `Y((0,i),(z,i')) e^{ik·z}` at complex `k`. -/
def kterm (Y : Kern) (i i' : Dir) (z : Pt ℤ) (k : Dir → ℂ) : ℂ :=
  (Y (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, k a * (z a : ℂ))

/-- The extension `Σ_z Y((0,i),(z,i')) e^{ik·z}` of the symbol. -/
def khol (Y : Kern) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => ∑' z, kterm Y i i' z k

theorem khol_real (Y : Kern) (k : Dir → ℝ) : khol Y (realK k) = Y.symbolK k := rfl

/-- The hypothesis of decay of the rows. -/
def RowDecay (Y : Kern) (A μ : ℝ) : Prop :=
  ∀ (i i' : Dir) (z : Pt ℤ), |Y (0, i) (z, i')| ≤ A * Real.exp (-(3 * μ * (pdist 0 z : ℝ)))

theorem norm_kterm_le {Y : Kern} {A μ ν : ℝ} (hY : RowDecay Y A μ) (hνμ : 8 * ν ≤ μ)
    {k : Dir → ℂ} (hk : k ∈ stripS (4 * ν)) (i i' : Dir) (z : Pt ℤ) :
    ‖kterm Y i i' z k‖ ≤ A * Real.exp (-(μ * (pdist 0 z : ℝ))) := by
  unfold kterm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hY i i' z
  have h2 := norm_wave_le hk z
  have hd : (0 : ℝ) ≤ pdist 0 z := by positivity
  have h3 : Real.exp (-(3 * μ * (pdist 0 z : ℝ))) * Real.exp (16 * ν * (pdist 0 z : ℝ)) ≤
      Real.exp (-(μ * (pdist 0 z : ℝ))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hA : 0 ≤ A * Real.exp (-(3 * μ * (pdist 0 z : ℝ))) := (abs_nonneg _).trans h1
  have hA' : 0 ≤ A := by
    by_contra h; push Not at h
    exact absurd hA (not_le.2 (mul_neg_of_neg_of_pos h (Real.exp_pos _)))
  calc |Y (0, i) (z, i')| * ‖Complex.exp (Complex.I * ∑ a, k a * (z a : ℂ))‖
      ≤ A * Real.exp (-(3 * μ * (pdist 0 z : ℝ))) * Real.exp (16 * ν * (pdist 0 z : ℝ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) hA
    _ = A * (Real.exp (-(3 * μ * (pdist 0 z : ℝ))) * Real.exp (16 * ν * (pdist 0 z : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hA'

theorem mem_strip_zero {ν : ℝ} (hν : 0 < ν) : (0 : Dir → ℂ) ∈ stripS (4 * ν) := fun α => by
  simp; linarith

theorem summable_kterm {Y : Kern} {A μ ν : ℝ} (hY : RowDecay Y A μ) (hμ : 0 < μ) (hνμ : 8 * ν ≤ μ)
    {k : Dir → ℂ} (hk : k ∈ stripS (4 * ν)) (i i' : Dir) :
    Summable fun z => kterm Y i i' z k :=
  Summable.of_norm_bounded ((summable_expd hμ).mul_left A) fun z => norm_kterm_le hY hνμ hk i i' z

theorem norm_khol_le {Y : Kern} {A μ ν : ℝ} (hY : RowDecay Y A μ) (hμ : 0 < μ) (hνμ : 8 * ν ≤ μ)
    (hA : 0 ≤ A) {k : Dir → ℂ} (hk : k ∈ stripS (4 * ν)) : mnorm (khol Y k) ≤ A * geoT μ := by
  refine Lib.Misc.mnorm_le (mul_nonneg hA (geoT_nonneg μ)) fun i i' => ?_
  simp only [khol, Matrix.of_apply]
  have hs : Summable fun z => ‖kterm Y i i' z k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_kterm_le hY hνμ hk i i' z)
      ((summable_expd hμ).mul_left A)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (fun z => norm_kterm_le hY hνμ hk i i' z)
    ((summable_expd hμ).mul_left A)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_expd_le hμ) hA

/-! ## Holomorphy -/

/-- `v ↦ Σ_a z_a v_a`. -/
def linZ (z : Pt ℤ) : (Dir → ℂ) →L[ℂ] ℂ := ∑ a, ((z a : ℤ) : ℂ) • ContinuousLinearMap.proj a

theorem linZ_apply (z : Pt ℤ) (v : Dir → ℂ) : linZ z v = ∑ a, v a * (z a : ℂ) := by
  simp [linZ, mul_comm]

theorem norm_linZ_le (z : Pt ℤ) : ‖linZ z‖ ≤ 4 * (pdist 0 z : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [linZ_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖v a * (z a : ℂ)‖ ≤ ∑ _a : Dir, (pdist 0 z : ℝ) * ‖v‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, mul_comm]
        have h1 : ‖((z a : ℤ) : ℂ)‖ ≤ (pdist 0 z : ℝ) := by
          rw [Complex.norm_intCast]; exact Lib.Taylor.abs_coord_le_QuadEven z a
        exact mul_le_mul h1 (norm_le_pi_norm v a) (norm_nonneg _) (by positivity)
    _ = 4 * (pdist 0 z : ℝ) * ‖v‖ := by simp; ring

theorem hasFDerivAt_kterm (Y : Kern) (i i' : Dir) (z : Pt ℤ) (k : Dir → ℂ) :
    HasFDerivAt (kterm Y i i' z)
      ((Y (0, i) (z, i') : ℂ) • (Complex.exp (Complex.I * ∑ a, k a * (z a : ℂ)) •
        (Complex.I • linZ z))) k := by
  have hg : HasFDerivAt (fun y : Dir → ℂ => Complex.I * ∑ a, y a * (z a : ℂ))
      (Complex.I • linZ z) k := by
    have e : (fun y : Dir → ℂ => Complex.I * ∑ a, y a * (z a : ℂ)) = ⇑(Complex.I • linZ z) := by
      funext y; simp [linZ_apply]
    rw [e]
    exact (Complex.I • linZ z).hasFDerivAt
  exact hg.cexp.const_mul _

theorem holo_khol {Y : Kern} {A μ ν : ℝ} (hY : RowDecay Y A μ) (hμ : 0 < μ) (hν : 0 < ν)
    (hνμ : 8 * ν ≤ μ) (hA : 0 ≤ A) : Analytic.HoloOn (khol Y) (stripS (4 * ν)) := by
  intro i i' k hk
  have hD := hasFDerivAt_tsum_of_isPreconnected (f := fun z => kterm Y i i' z)
    (u := fun z => A * 4 * ((pdist 0 z : ℝ) * Real.exp (-(μ * (pdist 0 z : ℝ)))))
    ((summable_d_expd hμ).mul_left (A * 4)) (Lib.Misc.isOpen_stripS _) (Lib.Misc.convex_strip _).isPreconnected
    (fun z y _ => hasFDerivAt_kterm Y i i' z y) (fun z y hy => ?_) (mem_strip_zero hν)
    (summable_kterm hY hμ hνμ (mem_strip_zero hν) i i') hk
  · exact hD.differentiableAt.differentiableWithinAt
  · rw [norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul]
    have h1 := norm_kterm_le hY hνμ hy i i' z
    unfold kterm at h1
    rw [norm_mul] at h1
    have h2 := norm_linZ_le z
    calc ‖(Y (0, i) (z, i') : ℂ)‖ * (‖Complex.exp (Complex.I * ∑ a, y a * (z a : ℂ))‖ * ‖linZ z‖)
        = (‖(Y (0, i) (z, i') : ℂ)‖ * ‖Complex.exp (Complex.I * ∑ a, y a * (z a : ℂ))‖) *
          ‖linZ z‖ := by ring
      _ ≤ (A * Real.exp (-(μ * (pdist 0 z : ℝ)))) * (4 * (pdist 0 z : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-! ## Periodicity and the checked symbol -/

theorem khol_shift (Y : Kern) (α : Dir) (k : Dir → ℂ) :
    khol Y (Analytic.shift2pi α k) = khol Y k := by
  ext i i'
  simp only [khol, Matrix.of_apply, kterm]
  refine tsum_congr fun z => ?_
  congr 1
  have e : Complex.I * ∑ a, Analytic.shift2pi α k a * (z a : ℂ) =
      Complex.I * ∑ a, k a * (z a : ℂ) + (z α : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Analytic.shift2pi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_eq_single α]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_check_factor {ν : ℝ} {k : Dir → ℂ} (hk : k ∈ stripS (4 * ν)) (i i' : Dir) :
    ‖Complex.exp (-(Complex.I * (k i - k i') / 2))‖ ≤ Real.exp (4 * ν) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have e : (-(Complex.I * (k i - k i') / 2)).re = ((k i).im - (k i').im) / 2 := by
    simp [Complex.mul_re]; ring
  rw [e]
  have h1 := hk i
  have h2 := hk i'
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The analytic extensions** `Kc`, `Kh` of Body (ii), from the decay of the rows. -/
theorem analytic_ext {Y : Kern} {A μ ν : ℝ} (hY : RowDecay Y A μ) (hμ : 0 < μ) (hν : 0 < ν)
    (hνμ : 8 * ν ≤ μ) (hA : 0 ≤ A) :
    ∃ Kc Kh : (Dir → ℂ) → Matrix Dir Dir ℂ,
      Analytic.HoloOn Kc (stripS (4 * ν)) ∧ Analytic.HoloOn Kh (stripS (4 * ν)) ∧
      (∀ k ∈ stripS (4 * ν), mnorm (Kc k) ≤ Real.exp (4 * ν) * (A * geoT μ) ∧
        mnorm (Kh k) ≤ A * geoT μ) ∧
      (∀ α : Dir, ∀ k ∈ stripS (4 * ν), Kh (Analytic.shift2pi α k) = Kh k) ∧
      ∀ k : Dir → ℝ, Kh (realK k) = Y.symbolK k ∧
        Kc (realK k) = checkMat (Y.symbolK k) (realK k) := by
  have hh := holo_khol hY hμ hν hνμ hA
  refine ⟨fun k => checkMat (khol Y k) k, khol Y, fun i i' => ?_, hh,
    fun k hk => ⟨?_, norm_khol_le hY hμ hνμ hA hk⟩, fun α k _ => khol_shift Y α k,
    fun k => ⟨rfl, rfl⟩⟩
  · simp only [checkMat, Matrix.of_apply]
    exact (Differentiable.differentiableOn (by fun_prop)).mul (hh i i')
  · refine Lib.Misc.mnorm_le (by have := geoT_nonneg μ; positivity) fun i i' => ?_
    simp only [checkMat, Matrix.of_apply, norm_mul]
    exact mul_le_mul (norm_check_factor hk i i') (Lib.Misc.norm_entry_le_mnorm _ i i' |>.trans
      (norm_khol_le hY hμ hνμ hA hk)) (norm_nonneg _) (Real.exp_pos _).le

end YMFlow.M2.Proofs.KmAll
