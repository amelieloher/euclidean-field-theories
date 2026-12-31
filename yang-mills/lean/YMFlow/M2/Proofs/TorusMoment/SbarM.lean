module

public import YMFlow.M2.Proofs.TorusMoment.Sbar
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Torus.Torus11

/-!
# The Maxwell coefficient of `S̄_m` on `ℤ⁴` is `β_m`

`K̂ - β K̂₀ = β (K̂' - K̂₀) + K̂^E`, both `O(|k|³)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem kEtot_row (F : Flow K) (m : ℕ) (hm : F.Def m) (i i' : Dir) (z : Pt ℤ) :
    kEtot F m hm ((0 : Pt ℤ), i) (z, i') =
      rowE (F.adm m hm) (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1)
        (κR F m) i i' z :=
  tsum_kq_row _ _ _ i i' z

theorem summable_row_abs (F : Flow K) (m : ℕ) (hm : F.Def m) (i i' : Dir) :
    Summable fun z : Pt ℤ => |kEtot F m hm ((0 : Pt ℤ), i) (z, i')| := by
  simp only [kEtot_row]
  exact summable_rowE _ _ _ i i' _ fun z h h' => h (by rw [h', abs_zero])

theorem summable_row_wave (F : Flow K) (m : ℕ) (hm : F.Def m) (i i' : Dir) (k : Dir → ℝ) :
    Summable fun z : Pt ℤ => ((kEtot F m hm ((0 : Pt ℤ), i) (z, i') : ℝ) : ℂ) * ewave k z := by
  refine Summable.of_norm ((summable_row_abs F m hm i i').congr fun z => ?_)
  rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem summable_W_wave {c : ℝ} {Bj : ℕ → ℝ} (W : LocalTerms N c Bj) (i i' : Dir) (k : Dir → ℝ) :
    Summable fun z : Pt ℤ => ((W.kernel ((0 : Pt ℤ), i) (z, i') : ℝ) : ℂ) * ewave k z := by
  refine Summable.of_norm ((Lib.Torus.kernel_row_summable W i i').congr fun z => ?_)
  rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem symbol_sTot (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ} (W : LocalTerms N K.c Bj)
    (k : Dir → ℝ) (i i' : Dir) :
    (Kern.symbolK (sTot F m hm W) k - ((F.βs m : ℝ) : ℂ) • symbolK0 k) i i' =
      ((F.βs m : ℝ) : ℂ) * (W.kernel.symbolK k - symbolK0 k) i i' +
        symbE (F.adm m hm) (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1)
          (κR F m) i i' k := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave,
    smul_eq_mul]
  rw [← symbol_rowE]
  simp only [← kEtot_row F m hm]
  have e1 : ∀ z : Pt ℤ, ((sTot F m hm W ((0 : Pt ℤ), i) (z, i') : ℝ) : ℂ) * ewave k z =
      ((F.βs m : ℝ) : ℂ) * (((W.kernel ((0 : Pt ℤ), i) (z, i') : ℝ) : ℂ) * ewave k z) +
        ((kEtot F m hm ((0 : Pt ℤ), i) (z, i') : ℝ) : ℂ) * ewave k z := by
    intro z
    unfold sTot
    push_cast
    ring
  rw [tsum_congr e1, Summable.tsum_add ((summable_W_wave W i i' k).mul_left _)
    (summable_row_wave F m hm i i' k), tsum_mul_left]
  ring

/-- **The Maxwell coefficient.** -/
theorem hasMaxwell_sTot (hN : 2 ≤ N) (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ}
    (W : LocalTerms N K.c Bj) {Cw : ℝ} (hWb : ∀ k, mnorm (W.kernel.symbolK k - symbolK0 k) ≤ Cw * ‖k‖ ^ 3) :
    (sTot F m hm W).HasMaxwell (F.βs m) := by
  have hβ : 0 ≤ F.βs m := by linarith [(F.adm m hm).three_le]
  refine ⟨fun i i' => ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (((Lib.Torus.kernel_row_summable W i i').mul_left (F.βs m)).add (summable_row_abs F m hm i i'))
    unfold sTot
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hβ]
  · obtain ⟨Cst, hCst⟩ := symbE_le (F.adm m hm)
      (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1) (κR F m) hN
      (Lib.Misc.side_ge_four F m) (fun X => X.2.2)
    refine ⟨F.βs m * |Cw| + |Cst|, fun k => ?_⟩
    have hk := Lib.Resolvent.norm_le_kEuc k
    have hk3 : ‖k‖ ^ 3 ≤ kEuc k ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hk 3
    have hB : 0 ≤ F.βs m * |Cw| + |Cst| := add_nonneg (mul_nonneg hβ (abs_nonneg _)) (abs_nonneg _)
    refine (Lib.Misc.mnorm_le (mul_nonneg hB (pow_nonneg (Real.sqrt_nonneg _) 3)) fun i i' => ?_)
    rw [symbol_sTot]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
    have h1 := (Lib.Misc.norm_entry_le_mnorm (W.kernel.symbolK k - symbolK0 k) i i').trans (hWb k)
    have h2 := hCst k i i'
    have h0 : 0 ≤ ‖k‖ ^ 3 := by positivity
    have h3 : Cw * ‖k‖ ^ 3 ≤ |Cw| * ‖k‖ ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) h0
    have h4 : Cst * ‖k‖ ^ 3 ≤ |Cst| * ‖k‖ ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) h0
    calc F.βs m * ‖(W.kernel.symbolK k - symbolK0 k) i i'‖ + ‖symbE (F.adm m hm)
          (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1) (κR F m) i i' k‖
        ≤ F.βs m * (|Cw| * ‖k‖ ^ 3) + |Cst| * ‖k‖ ^ 3 := by
          gcongr
          · exact h1.trans h3
          · exact h2.trans h4
      _ = (F.βs m * |Cw| + |Cst|) * ‖k‖ ^ 3 := by ring
      _ ≤ (F.βs m * |Cw| + |Cst|) * kEuc k ^ 3 := mul_le_mul_of_nonneg_left hk3 hB

/-- **Clause 4, the part on `ℤ⁴`.** -/
theorem sbar_clause (hN : 2 ≤ N) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    (∀ i, SmoothSlicesAt 2 (F.sbarTerm m hm 1 i) 0) ∧
    (∀ (e e' : Link ℤ) (X Y : Lie N),
      Summable fun i => |dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y]|) ∧
    (∀ (e e' : Link ℤ) (X Y : Lie N),
      ∑' i, dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y] =
        _root_.YMFlow.M2.TorusMoment.sbarKernel F m hm e e' * inner ℝ X Y) ∧
    (_root_.YMFlow.M2.TorusMoment.sbarKernel F m hm).HasMaxwell (F.βs m) := by
  obtain ⟨Bj, W, Cw, hW, hWb⟩ := wpart hN F m hm
  rw [sbarKernel_eq hN F m hm W hW]
  exact ⟨smoothSlices_sbar F m hm W hW, summable_sbar F m hm W hW, tsum_sbar F m hm W hW,
    hasMaxwell_sTot hN F m hm W hWb⟩

end YMFlow.M2.Proofs.TorusMoment
