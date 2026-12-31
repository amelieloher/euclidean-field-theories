module

public import YMFlow.M1.Proofs.KmStrip.Inversion
public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus06

/-!
# KmStrip: the decay of the kernel by the shift of the contour

`K_m(e,e') = (2π)^{-4} ∫_{[-π,π]⁴} K̂_m(k)_{ii'} e^{ik·(x-x')} dk` (Fact 2.1); the integrand
`f(k) = Ǩ(k)_{ii'} e^{ik·w}` extends holomorphically to the strip `|Im k_α| < 4ν` and is `2π`-periodic
there (Statement 4.11(d)); shifting the contour to `k + ia`, `a_α = ±3ν`, gives
`|K_m(e,e')| ≤ C e^{-3ν Σ_α |w_α|} ≤ C e^{-3ν|e-e'|}` (Fact 2.2(c)).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KmStrip

open YMFlow MeasureTheory

/-- The integrand `f(k) = Ǩ(k)_{ij} e^{i k·w}`. -/
def fw (Kh : (Dir → ℂ) → Matrix Dir Dir ℂ) (i j : Dir) (w : Pt ℤ) : (Dir → ℂ) → ℂ :=
  fun k => Kh k i j * Complex.exp (Complex.I * ∑ α, k α * ((w α : ℤ) : ℂ))

theorem isSepHolo_fw {Kh : (Dir → ℂ) → Matrix Dir Dir ℂ} {w : ℝ}
    (hhol : Analytic.HoloOn Kh (stripS w)) (i j : Dir) (z : Pt ℤ) :
    Facts.IsSepHolo (fw Kh i j z) (stripS w) := by
  have hd : DifferentiableOn ℂ (fw Kh i j z) (stripS w) :=
    (hhol i j).mul (Differentiable.differentiableOn (by fun_prop))
  refine ⟨hd.continuousOn, fun k hk l => ?_⟩
  have h1 : DifferentiableAt ℂ (fw Kh i j z) k :=
    hd.differentiableAt ((Lib.Misc.isOpen_stripS w).mem_nhds hk)
  have h2 : DifferentiableAt ℂ (Function.update k l) (k l) := (hasFDerivAt_update k (k l)).differentiableAt
  have h3 : DifferentiableAt ℂ (fw Kh i j z) (Function.update k l (k l)) := by
    simpa using h1
  exact h3.comp (k l) h2

theorem fw_periodic {Kh : (Dir → ℂ) → Matrix Dir Dir ℂ} {w : ℝ}
    (hper : ∀ α, ∀ k ∈ stripS w, Kh (Analytic.shift2pi α k) = Kh k) (i j : Dir) (z : Pt ℤ)
    (k : Dir → ℂ) (hk : k ∈ stripS w) (α : Dir) :
    fw Kh i j z (k + Pi.single α (2 * Real.pi : ℂ)) = fw Kh i j z k := by
  have h1 : k + Pi.single α (2 * Real.pi : ℂ) = Analytic.shift2pi α k := by
    unfold Analytic.shift2pi
    congr 1
    ext β
    by_cases h : β = α <;> simp [h]
  have h2 : Complex.exp (Complex.I * ∑ β, (k + Pi.single α (2 * Real.pi : ℂ) : Dir → ℂ) β * ((z β : ℤ) : ℂ)) =
      Complex.exp (Complex.I * ∑ β, k β * ((z β : ℤ) : ℂ)) := by
    have : ∑ β, (k + Pi.single α (2 * Real.pi : ℂ) : Dir → ℂ) β * ((z β : ℤ) : ℂ) =
        ∑ β, k β * ((z β : ℤ) : ℂ) + (z α : ℂ) * (2 * Real.pi) := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single α]
      · simp [mul_comm]
      · intro β _ hβ
        simp [hβ]
      · simp
    rw [this, mul_add, Complex.exp_add]
    have h3 : Complex.exp (Complex.I * ((z α : ℂ) * (2 * Real.pi))) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I (z α)]
      congr 1
      ring
    rw [h3, mul_one]
  unfold fw
  rw [h1, hper α k hk, ← h1, h2]

theorem ldist_le_sum (e e' : Link ℤ) :
    (ldist e e' : ℝ) ≤ ∑ α, |((e.1 α - e'.1 α : ℤ) : ℝ)| := by
  have h : ldist e e' ≤ ∑ α, (e.1 α - e'.1 α).natAbs := by
    unfold ldist pdist
    refine Finset.sup_le fun α _ => ?_
    exact Finset.single_le_sum (f := fun α => (e.1 α - e'.1 α).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ α)
  have h2 : ((∑ α, (e.1 α - e'.1 α).natAbs : ℕ) : ℝ) = ∑ α, |((e.1 α - e'.1 α : ℤ) : ℝ)| := by
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    simp
  exact_mod_cast (Nat.cast_le (α := ℝ)).2 h |>.trans_eq h2

theorem norm_fw_shift {Kh : (Dir → ℂ) → Matrix Dir Dir ℂ} {ν C : ℝ} (hν : 0 < ν)
    (hb : ∀ k ∈ stripS (4 * ν), mnorm (Kh k) ≤ C) (i j : Dir) (w : Pt ℤ) (k : Dir → ℝ) :
    ‖fw Kh i j w (fun α => (k α : ℂ) +
      ((if 0 ≤ ((w α : ℤ) : ℝ) then 3 * ν else -(3 * ν) : ℝ) : ℂ) * Complex.I)‖ ≤
      C * Real.exp (-(3 * ν * ∑ α, |((w α : ℤ) : ℝ)|)) := by
  set a : Dir → ℝ := fun α => if 0 ≤ ((w α : ℤ) : ℝ) then 3 * ν else -(3 * ν) with ha
  have hmem : (fun α => (k α : ℂ) + (a α : ℂ) * Complex.I) ∈ stripS (4 * ν) := by
    intro α
    simp only [ha, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    split_ifs
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have h1 : ∀ α, Complex.I * (((k α : ℂ) + (a α : ℂ) * Complex.I) * ((w α : ℤ) : ℂ)) =
      ((-(a α * ((w α : ℤ) : ℝ)) : ℝ) : ℂ) + ((k α * ((w α : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I :=
    fun α => by
      push_cast
      linear_combination (a α : ℂ) * ((w α : ℤ) : ℂ) * Complex.I_sq
  have h2 : Complex.I * ∑ α, ((k α : ℂ) + (a α : ℂ) * Complex.I) * ((w α : ℤ) : ℂ) =
      ((-(∑ α, a α * ((w α : ℤ) : ℝ)) : ℝ) : ℂ) + ((∑ α, k α * ((w α : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [Finset.mul_sum]
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    simp [Finset.sum_neg_distrib]
  have h3 : ∑ α, a α * ((w α : ℤ) : ℝ) = 3 * ν * ∑ α, |((w α : ℤ) : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [ha]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  unfold fw
  rw [norm_mul, h2, Complex.norm_exp]
  have h4 : (((-(∑ α, a α * ((w α : ℤ) : ℝ)) : ℝ) : ℂ) +
      ((∑ α, k α * ((w α : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I).re = -(3 * ν * ∑ α, |((w α : ℤ) : ℝ)|) := by
    simp [h3]
  rw [h4]
  exact mul_le_mul_of_nonneg_right ((Lib.Misc.norm_entry_le_mnorm _ i j).trans (hb _ hmem)) (Real.exp_pos _).le

/-- The decay of `K_m` from the holomorphic extension of its symbol (note:885). -/
theorem decay (hF : Facts.Fourier.Stmt) (hS : Facts.Holo.ShiftStmt) {Y : Kern} (hT : Y.TransInv)
    (hrow : ∀ i, Summable fun f => |Y (0, i) f|) {ν C : ℝ} (hν : 0 < ν)
    {Kh : (Dir → ℂ) → Matrix Dir Dir ℂ} (hhol : Analytic.HoloOn Kh (stripS (4 * ν)))
    (hb : ∀ k ∈ stripS (4 * ν), mnorm (Kh k) ≤ C)
    (hper : ∀ α, ∀ k ∈ stripS (4 * ν), Kh (Analytic.shift2pi α k) = Kh k)
    (hK : ∀ k : Dir → ℝ, Kh (realK k) = Y.symbolK k) (e e' : Link ℤ) :
    |Y e e'| ≤ C * Real.exp (-(3 * ν * (ldist e e' : ℝ))) := by
  set w : Pt ℤ := e.1 - e'.1 with hw
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 (fun α => by simpa using by positivity))
  have hE : ((Y e e' : ℝ) : ℂ) = ((2 * Real.pi) ^ 4)⁻¹ •
      ∫ k in kbox, fw Kh e.2 e'.2 w (fun i => (k i : ℂ)) := by
    have h := inversion hF hT hrow e e'
    unfold fourierMeasure at h
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
    rw [h]
    congr 2
    funext k
    have := hK k
    unfold realK at this
    simp only [fw, exp_I_sum_eq_ewave, this]
    rfl
  set a : Dir → ℝ := fun α => if 0 ≤ ((w α : ℤ) : ℝ) then 3 * ν else -(3 * ν) with ha
  have ha' : ∀ i, |a i| < 4 * ν := fun α => by
    simp only [ha]
    split_ifs
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have hshift := hS (4 * ν) (fw Kh e.2 e'.2 w) (by positivity)
    (isSepHolo_fw hhol _ _ _) (fun k hk α => fw_periodic hper _ _ _ k hk α) a ha'
  have hn : ‖∫ k in kbox, fw Kh e.2 e'.2 w (fun i => (k i : ℂ) + (a i : ℂ) * Complex.I)‖ ≤
      C * Real.exp (-(3 * ν * ∑ α, |((w α : ℤ) : ℝ)|)) * (2 * Real.pi) ^ 4 := by
    rw [← Lib.Torus.volume_real_kbox]
    refine norm_setIntegral_le_of_norm_le_const (by simp [kbox, Real.volume_Icc_pi]) fun k _ => ?_
    exact norm_fw_shift hν hb _ _ w k
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ 4 := by positivity
  have h1 : |Y e e'| ≤ C * Real.exp (-(3 * ν * ∑ α, |((w α : ℤ) : ℝ)|)) := by
    have h2 := congrArg norm hE
    rw [Complex.norm_real, Real.norm_eq_abs, norm_smul, ← hshift,
      Real.norm_of_nonneg (by positivity)] at h2
    rw [h2]
    calc ((2 * Real.pi) ^ 4)⁻¹ * _ ≤ ((2 * Real.pi) ^ 4)⁻¹ *
          (C * Real.exp (-(3 * ν * ∑ α, |((w α : ℤ) : ℝ)|)) * (2 * Real.pi) ^ 4) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by field_simp
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have h4 : (ldist e e' : ℝ) ≤ ∑ α, |((w α : ℤ) : ℝ)| := ldist_le_sum e e'
  have h3 : 0 ≤ 3 * ν := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h3]

end YMFlow.M1.KmStrip
