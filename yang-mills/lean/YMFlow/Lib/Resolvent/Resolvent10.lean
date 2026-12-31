module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Torus.Torus15

/-!
# YMFlow.Lib.Resolvent.Resolvent10

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LaplaceRadius.Class`
- `YMFlow.M2.Proofs.GaussEquation.Kernel`
- `YMFlow.M1.Proofs.Kcompare.Kernel`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem kernel_symm (W : LocalTerms N c Cj) : W.kernel.IsSymm := by
  intro e e'
  unfold LocalTerms.kernel scalarPart
  congr 1
  exact Finset.sum_congr rfl fun a _ => YMFlow.Lib.OneStep.hessian_swap W e' e _ _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c ν : ℝ} {Cj : ℕ → ℝ}

theorem kernel_wnorm_le (W : LocalTerms N c Cj) :
    W.kernel.wnorm (c / 2) ≤
      ENNReal.ofReal (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2) := by
  have hc := W.c_pos
  set Kc : ℝ := 16 * (1 + 32 / c) ^ 8 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  clear_value Kc
  have hX : ∀ X : Finset (Link ℤ), (X.card : ℝ≥0∞) * ((X.card : ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp (c / 2 * sdiam X)) * cNorm (W.a X) X 2)) ≤
        ENNReal.ofReal Kc * (ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X 2) := by
    intro X
    have : (X.card : ℝ≥0∞) * X.card = ENNReal.ofReal ((X.card : ℝ) ^ 2) := by
      rw [sq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    calc (X.card : ℝ≥0∞) * ((X.card : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (c / 2 * sdiam X)) * cNorm (W.a X) X 2))
        = (ENNReal.ofReal ((X.card : ℝ) ^ 2) * ENNReal.ofReal (Real.exp (c / 2 * sdiam X))) *
            cNorm (W.a X) X 2 := by rw [← this]; ring
      _ ≤ (ENNReal.ofReal Kc * ENNReal.ofReal (Real.exp (c * dOrigin X))) * cNorm (W.a X) X 2 := by
          gcongr ?_ * _
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          rw [hKc]
          exact ENNReal.ofReal_le_ofReal (card_exp_le hc X)
      _ = _ := by ring
  have hrow : ∀ e, ∑' e', ENNReal.ofReal (Real.exp (c / 2 * ldist e e')) *
      (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal (Module.finrank ℝ (Lie N) * Kc * Cj 2) := by
    intro e
    refine (YMFlow.Lib.Resolvent.row_le_GaussEquation W (by positivity) e).trans ?_
    refine (mul_le_mul_right (ENNReal.tsum_le_tsum hX) _).trans ?_
    rw [ENNReal.tsum_mul_left, ← mul_assoc]
    refine (mul_le_mul_right (W.summable 2) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (p := (Module.finrank ℝ (Lie N) : ℝ) * Kc) (by positivity),
      ENNReal.ofReal_mul (p := (Module.finrank ℝ (Lie N) : ℝ)) (by positivity), ENNReal.ofReal_natCast]
  unfold Kern.wnorm
  refine iSup_le fun e => max_le (hrow e) ?_
  have : ∀ e', ENNReal.ofReal (Real.exp (c / 2 * ldist e' e)) * (‖W.kernel e' e‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (c / 2 * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞) := fun e' => by
    rw [ldist_comm, YMFlow.Lib.Resolvent.kernel_symm W e' e]
  simp_rw [this]
  exact hrow e

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal

/-- The periodic kernel of a translation invariant kernel at the projections of two links. -/
theorem perKern_proj_of_transInv {K : Kern} (hT : K.TransInv) (L : ℕ+) (e f : Link ℤ) :
    perKern L L K (projLink L e) (projLink L f) = ∑' v : Pt ℤ, K e (f.1 + (L : ℤ) • v, f.2) := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  rw [perKern_eq_tsum_translates]
  simp only [liftLink, projLink]
  set qe : Pt ℤ := fun α => e1 α / (L : ℤ)
  set qf : Pt ℤ := fun α => f1 α / (L : ℤ)
  have he : liftPt (proj L e1) = e1 + (L : ℤ) • -qe := by
    have := YMFlow.Lib.Torus.eq_lift_add L e1
    rw [smul_neg]; exact eq_add_neg_of_add_eq this.symm
  have hf : liftPt (proj L f1) = f1 + (L : ℤ) • -qf := by
    have := YMFlow.Lib.Torus.eq_lift_add L f1
    rw [smul_neg]; exact eq_add_neg_of_add_eq this.symm
  rw [he, hf, ← (Equiv.addRight (qf - qe)).tsum_eq]
  refine tsum_congr fun v => ?_
  have h := hT ((L : ℤ) • qe) (e1 + (L : ℤ) • -qe, e2)
    (f1 + (L : ℤ) • -qf + (L : ℤ) • (v + (qf - qe)), f2)
  simp only [Equiv.coe_addRight]
  rw [← h]
  congr 2
  · simp only [smul_neg]; abel
  · simp only [smul_add, smul_sub, smul_neg]; abel

/-- **The periodic kernel is close to the kernel** for links at distance at most `L/2`. -/
theorem perKern_approx {K : Kern} (hT : K.TransInv) {ν W : ℝ} (hν : 0 ≤ ν) (hR : YMFlow.Lib.OneStep.WRow K ν W)
    (L : ℕ+) (e e' : Link ℤ) (hd : 2 * ldist e e' ≤ (L : ℕ)) :
    |perKern L L K (projLink L e) (projLink L e') - K e e'| ≤
      Real.exp (-(ν * (L : ℕ) / 2)) * W := by
  rw [perKern_proj_of_transInv hT]
  set φ : Pt ℤ → Link ℤ := fun v => (e'.1 + (L : ℤ) • v, e'.2) with hφ
  have hinj : Function.Injective φ := by
    intro v w h
    simp only [hφ, Prod.mk.injEq, add_right_inj] at h
    funext α
    have := congrFun h.1 α
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast (PNat.ne_zero L)) this
  obtain ⟨hs, hsum⟩ := hR e
  have hw : ∀ e'', |K e e''| ≤ Real.exp (ν * ldist e e'') * |K e e''| := fun e'' =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hs1 : Summable fun v => Real.exp (ν * ldist e (φ v)) * |K e (φ v)| := hs.comp_injective hinj
  have hs0 : Summable fun v => K e (φ v) :=
    (hs1.of_nonneg_of_le (fun v => abs_nonneg _) fun v => hw (φ v)).of_abs
  have h0 : φ 0 = e' := by simp [hφ]
  rw [hs0.tsum_eq_add_tsum_ite 0, h0, add_sub_cancel_left]
  have hsi : Summable fun v => if v = 0 then (0 : ℝ) else K e (φ v) :=
    hs0.abs.of_norm_bounded fun v => by
      by_cases h : v = 0
      · simp only [h, if_true, norm_zero]; exact abs_nonneg _
      · simp only [h, if_false, Real.norm_eq_abs]; exact le_rfl
  have hbd : ∀ v, |if v = 0 then (0 : ℝ) else K e (φ v)| ≤
      Real.exp (-(ν * (L : ℕ) / 2)) * (Real.exp (ν * ldist e (φ v)) * |K e (φ v)|) := by
    intro v
    by_cases h : v = 0
    · simp only [h, if_true, abs_zero]; positivity
    · simp only [h, if_false]
      have hp := pdist_translate_ge L e.1 e'.1 v h
      have hd' : ((L : ℕ) : ℝ) / 2 ≤ (ldist e (φ v) : ℝ) := by
        have : (L : ℕ) ≤ 2 * ldist e (φ v) := by
          have h2 : ldist e (φ v) = pdist e.1 (e'.1 + (L : ℤ) • v) := rfl
          have h3 : ldist e e' = pdist e.1 e'.1 := rfl
          omega
        have : ((L : ℕ) : ℝ) ≤ 2 * (ldist e (φ v) : ℝ) := by exact_mod_cast this
        linarith
      calc |K e (φ v)| = Real.exp (-(ν * (L : ℕ) / 2)) * (Real.exp (ν * (L : ℕ) / 2) * |K e (φ v)|) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := by
          gcongr
          have := mul_le_mul_of_nonneg_left hd' hν
          linarith
  calc |∑' v, if v = 0 then (0 : ℝ) else K e (φ v)| = ‖∑' v, if v = 0 then (0 : ℝ) else K e (φ v)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' v, ‖if v = 0 then (0 : ℝ) else K e (φ v)‖ := norm_tsum_le_tsum_norm hsi.norm
    _ = ∑' v, |if v = 0 then (0 : ℝ) else K e (φ v)| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' v, Real.exp (-(ν * (L : ℕ) / 2)) * (Real.exp (ν * ldist e (φ v)) * |K e (φ v)|) :=
        hsi.abs.tsum_le_tsum hbd (hs1.mul_left _)
    _ = Real.exp (-(ν * (L : ℕ) / 2)) * ∑' v, Real.exp (ν * ldist e (φ v)) * |K e (φ v)| :=
        tsum_mul_left
    _ ≤ Real.exp (-(ν * (L : ℕ) / 2)) * W := by
        gcongr
        exact (tsum_comp_le_tsum_of_inj hs (fun _ => by positivity) hinj).trans hsum

end YMFlow.Lib.Resolvent
