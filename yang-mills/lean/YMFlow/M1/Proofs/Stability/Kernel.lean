module

public import YMFlow.M1.Proofs.Stability.Symb2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# Stability: the kernel of a symbol is bounded by the sup of the symbol (Fourier inversion)
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix MeasureTheory

theorem summable_link_of_rows {f : Link ℤ → ℝ} (hf : ∀ i : Dir, Summable fun z : Pt ℤ => |f (z, i)|) :
    Summable fun e : Link ℤ => |f e| := by
  refine (summable_prod_of_nonneg (f := fun e : Pt ℤ × Dir => |f e|) (fun _ => abs_nonneg _)).2
    ⟨fun x => Summable.of_finite, ?_⟩
  simp only [tsum_fintype]
  exact summable_sum fun i _ => hf i

theorem star_ewave (k : Dir → ℝ) (x : Pt ℤ) : star (ewave k x) = ewave (-k) x := by
  unfold ewave kdot
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_sum]

theorem kernel_le_of_symbol (hL1 : Facts.Fourier.L1Stmt) (F : Kern) (ht : F.TransInv)
    (hs : ∀ i i' : Dir, Summable fun z : Pt ℤ => |F (0, i) (z, i')|) (B : ℝ)
    (hB : ∀ k ∈ kbox, mnorm (F.symbolK k) ≤ B) (e e' : Link ℤ) : |F e e'| ≤ B := by
  set A : Field ℤ ℝ := fun f => F (0, e.2) f with hAdef
  have hA : Summable fun f => |A f| := summable_link_of_rows fun i' => hs e.2 i'
  set e'' : Link ℤ := (e'.1 - e.1, e'.2) with he''
  have hFe : F e e' = A e'' := by
    have := ht e.1 (0, e.2) (e'.1 - e.1, e'.2)
    simp only [zero_add, sub_add_cancel] at this
    simpa [hAdef, he''] using this
  have hinv := (hL1 A hA).2.1 e''
  have hpt : ∀ k ∈ kbox, ‖fourierField A k e''.2 * ewave k e''.1‖ ≤ B := by
    intro k hk
    rw [norm_mul, norm_ewave, mul_one]
    have : fourierField A k e''.2 = F.symbolK (-k) e.2 e'.2 := by
      unfold fourierField
      rw [Lib.Torus.symbolK_apply]
      refine tsum_congr fun x => ?_
      simp [hAdef, he'', star_ewave]
    rw [this]
    refine (Lib.Misc.norm_entry_le_mnorm _ _ _).trans (hB (-k) ?_)
    rw [Lib.Misc.mem_kbox_iff] at hk ⊢
    intro a
    have := hk a
    simp only [Pi.neg_apply]
    constructor <;> linarith [this.1, this.2]
  have hB0 : 0 ≤ B := by
    have := (hB 0 (by rw [Lib.Misc.mem_kbox_iff]; intro a; simp [Real.pi_pos.le]))
    exact (Lib.Torus.mnorm_nonneg _).trans this
  have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := kbox)
    (f := fun k => fourierField A k e''.2 * ewave k e''.1) (C := B)
    (by
      unfold kbox
      rw [Real.volume_Icc_pi]
      exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top) hpt
  rw [measureReal_def, Lib.Resolvent.volume_kbox] at hint
  rw [hFe, hinv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * Real.pi) ^ 4)⁻¹)]
  calc ((2 * Real.pi) ^ 4)⁻¹ * |(∫ k in kbox, fourierField A k e''.2 * ewave k e''.1).re|
      ≤ ((2 * Real.pi) ^ 4)⁻¹ * ‖∫ k in kbox, fourierField A k e''.2 * ewave k e''.1‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ ((2 * Real.pi) ^ 4)⁻¹ * (B * (2 * Real.pi) ^ 4) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = B := by field_simp

end YMFlow.M1.Stability
