module

public import YMFlow.M1.Proofs.Fluctuation.TorC
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc03
import YMFlow.Lib.SUChart.SUChart11
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor07

/-!
# Tails of exponentially decaying kernels outside a box (helper of Fluctuation)

For `|X(e,e')| ≤ C₀e^{-a|e-e'|}` and `|A| ≤ m`, the part of `Σ_{e'} X(e,e')A(e')` from the links
outside the box `[0,M)⁴`, summed over the links of the box, is at most `m C₀ (512/a) S(a/2) M³`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- The links of the box `[0,M)⁴`. -/
def boxL (M : ℕ) : Finset (Link ℤ) := Lib.Misc.boxN M ×ˢ Finset.univ

theorem mem_boxL {M : ℕ} {e : Link ℤ} : e ∈ boxL M ↔ e.1 ∈ Lib.Misc.boxN M := by
  simp [boxL]

theorem pdist_add_left' (x w : Pt ℤ) : pdist x (x + w) = pdist w 0 := by
  rw [Lib.LatticeSym.pdist_comm', ← Lib.LatticeSym.pdist_sub_zero, add_sub_cancel_left]

theorem tsum_split {f : Link ℤ → ℝ} (hf : Summable fun e => |f e|) (S : Finset (Link ℤ)) :
    ∑' e, f e = ∑ e ∈ S, f e + ∑' e, (if e ∈ S then 0 else f e) := by
  have h1 : ∀ e, f e = (if e ∈ S then f e else 0) + (if e ∈ S then 0 else f e) := fun e => by
    split_ifs <;> simp
  have hs1 : Summable fun e => (if e ∈ S then f e else 0) :=
    summable_of_ne_finset_zero (s := S) fun e he => if_neg he
  have hs2 : Summable fun e => (if e ∈ S then 0 else f e) :=
    hf.of_norm_bounded fun e => by split_ifs <;> simp
  rw [tsum_congr h1, hs1.tsum_add hs2, tsum_eq_sum (s := S) fun e he => if_neg he]
  congr 1
  exact Finset.sum_congr rfl fun e he => if_pos he

/-- The weight `C₀ e^{-a|w|}`. -/
def gw (C₀ a : ℝ) (w : Pt ℤ) : ℝ := C₀ * Real.exp (-a * (pdist w 0 : ℝ))

theorem gw_nonneg {C₀ : ℝ} (hC : 0 ≤ C₀) (a : ℝ) (w : Pt ℤ) : 0 ≤ gw C₀ a w :=
  mul_nonneg hC (Real.exp_pos _).le

theorem summable_gw (C₀ : ℝ) {a : ℝ} (ha : 0 < a) : Summable (gw C₀ a) :=
  (Lib.Series.summable_decay a ha).mul_left C₀

section Tail

variable {X : Kern} {C₀ a : ℝ} (hC : 0 ≤ C₀) (ha : 0 < a)
  (hD : ∀ e e', |X e e'| ≤ C₀ * Real.exp (-a * ldist e e'))

include hC ha hD

theorem tail_le (M : ℕ) {A : Field ℤ ℝ} {m : ℝ} (hA : ∀ e, |A e| ≤ m) (e : Link ℤ) :
    |∑' e', X e e' * A e' - ∑ e' ∈ boxL M, X e e' * A e'| ≤
      m * (4 * ∑' w, (if e.1 + w ∈ Lib.Misc.boxN M then 0 else gw C₀ a w)) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hA e)
  have hrow := (rowB_of_decay ha hD) e
  have hXA : Summable fun e' => |X e e' * A e'| :=
    (hrow.1.mul_left m).of_nonneg_of_le (fun _ => abs_nonneg _) fun e' => by
      rw [abs_mul, mul_comm m]; exact mul_le_mul_of_nonneg_left (hA e') (abs_nonneg _)
  rw [tsum_split hXA (boxL M), add_sub_cancel_left]
  set h : Link ℤ → ℝ := fun e' => if e'.1 ∈ Lib.Misc.boxN M then 0 else m * (C₀ * Real.exp (-a * ldist e e'))
  have hh : Summable h := by
    refine ((Lib.SUChart.link_exp_sum a ha e).1.mul_left (m * C₀)).of_nonneg_of_le (fun e' => ?_) fun e' => ?_
    · simp only [h]; split_ifs
      · exact le_rfl
      · exact mul_nonneg hm (mul_nonneg hC (Real.exp_pos _).le)
    · simp only [h]; split_ifs
      · exact mul_nonneg (mul_nonneg hm hC) (Real.exp_pos _).le
      · rw [mul_assoc]
  have hle : ∀ e', |(if e' ∈ boxL M then 0 else X e e' * A e')| ≤ h e' := fun e' => by
    simp only [h, mem_boxL]
    split_ifs
    · simp
    · rw [abs_mul, mul_comm]
      exact mul_le_mul (hA e') (hD e e') (abs_nonneg _) hm
  have hs : Summable fun e' => |(if e' ∈ boxL M then 0 else X e e' * A e')| :=
    hh.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine (Lib.Series.abs_tsum_le hs).trans ((Summable.tsum_le_tsum hle hs hh).trans (le_of_eq ?_))
  rw [Lib.Taylor.tsum_link h hh]
  have hw : ∀ i : Dir, ∑' y : Pt ℤ, h (y, i) =
      m * ∑' w, (if e.1 + w ∈ Lib.Misc.boxN M then 0 else gw C₀ a w) := fun i => by
    rw [← (Equiv.addLeft e.1).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [h, Equiv.coe_addLeft, ldist, pdist_add_left']
    split_ifs <;> simp [gw]
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end Tail

theorem sum_out (M : ℕ) {C₀ a : ℝ} (hC : 0 ≤ C₀) (ha : 0 < a) :
    ∑ x ∈ Lib.Misc.boxN M, ∑' w, (if x + w ∈ Lib.Misc.boxN M then 0 else gw C₀ a w) ≤
      (∑' w, gw C₀ a w * ∑ α, ((w α).natAbs : ℝ)) * (M : ℝ) ^ 3 := by
  classical
  have hs : ∀ x : Pt ℤ, Summable fun w => (if x + w ∈ Lib.Misc.boxN M then 0 else gw C₀ a w) := fun x =>
    (summable_gw C₀ ha).of_nonneg_of_le (fun w => by split_ifs; exacts [le_rfl, gw_nonneg hC a w])
      fun w => by split_ifs; exacts [gw_nonneg hC a w, le_rfl]
  have hc : ∀ w : Pt ℤ, ∑ x ∈ Lib.Misc.boxN M, (if x + w ∈ Lib.Misc.boxN M then 0 else gw C₀ a w) ≤
      gw C₀ a w * (∑ α, ((w α).natAbs : ℝ)) * (M : ℝ) ^ 3 := fun w => by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have := card_out M w
    have h2 : (((Lib.Misc.boxN M).filter fun x => x + w ∉ Lib.Misc.boxN M).card : ℝ) ≤
        (∑ α, ((w α).natAbs : ℝ)) * (M : ℝ) ^ 3 := by exact_mod_cast this
    nlinarith [gw_nonneg hC a w]
  have hsum : Summable fun w => gw C₀ a w * ∑ α, ((w α).natAbs : ℝ) := by
    have : Summable fun w : Pt ℤ => gw C₀ a w * (4 * (2 / a) * Real.exp ((a / 2) * pdist w 0)) := by
      refine ((Lib.Series.summable_decay (a / 2) (by positivity)).mul_left (C₀ * (4 * (2 / a)))).congr
        fun w => ?_
      simp only [gw]
      rw [show C₀ * Real.exp (-a * (pdist w 0 : ℝ)) * (4 * (2 / a) * Real.exp (a / 2 * pdist w 0)) =
        C₀ * (4 * (2 / a)) * (Real.exp (-a * (pdist w 0 : ℝ)) * Real.exp (a / 2 * pdist w 0)) by
          ring, ← Real.exp_add]
      congr 2; ring
    refine this.of_nonneg_of_le (fun w => mul_nonneg (gw_nonneg hC a w)
      (Finset.sum_nonneg fun _ _ => by positivity)) fun w => ?_
    refine mul_le_mul_of_nonneg_left ?_ (gw_nonneg hC a w)
    have h1 : ∑ α, ((w α).natAbs : ℝ) ≤ 4 * (pdist w 0 : ℝ) := by
      calc _ ≤ ∑ _α : Dir, (pdist w 0 : ℝ) := Finset.sum_le_sum fun α _ => Lib.LatticeSym.natAbs_le_pdist_Fluctuation w α
        _ = 4 * (pdist w 0 : ℝ) := by simp
    have h2 : (pdist w 0 : ℝ) ≤ 2 / a * Real.exp (a / 2 * pdist w 0) := by
      have := Real.add_one_le_exp (a / 2 * pdist w 0)
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [Real.exp_pos (a / 2 * pdist w 0)]
    nlinarith
  rw [← Summable.tsum_finsetSum fun x _ => hs x, ← tsum_mul_right]
  exact Summable.tsum_le_tsum hc (summable_sum (fun x _ => hs x))
    (hsum.mul_right _)

end YMFlow.M1.Fluctuation
