module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Abel

/-!
# Convolutions in `ℓ¹(ℤ³)` with polynomial weights

Paper `paper/phi44eps.tex`, lines 2529–2535: the norms `∑ₓ |v(x)| (1+|x|/R)^k` of e.crit.etabound. The weight is submultiplicative, so the norm of a convolution is at most the product of the norms.
-/

@[expose] public section

namespace Phi44Eps.Proofs.Comparison

/-- The weight `(1+|x|/t)^k`. -/
noncomputable def wt (t : ℝ) (k : ℕ) (x : Site) : ℝ := (1 + siteNorm x / t) ^ k

/-- `∑ₓ |f(x)| (1+|x|/t)^k ≤ A`, with convergence. -/
structure NormLE (t : ℝ) (k : ℕ) (f : Site → ℝ) (A : ℝ) : Prop where
  summable : Summable fun x => |f x| * wt t k x
  le : ∑' x, |f x| * wt t k x ≤ A

variable {t R A B : ℝ} {k l : ℕ} {f h q ψ : Site → ℝ}

theorem ratio_nonneg (ht : 0 < t) (x : Site) : 0 ≤ siteNorm x / t := div_nonneg (norm_nonneg _) ht.le

theorem one_le_wt (ht : 0 < t) (k : ℕ) (x : Site) : 1 ≤ wt t k x := one_le_pow₀ (by linarith [ratio_nonneg ht x])

theorem wt_pos (ht : 0 < t) (k : ℕ) (x : Site) : 0 < wt t k x := one_pos.trans_le (one_le_wt ht k x)

theorem wt_neg (t : ℝ) (k : ℕ) (x : Site) : wt t k (-x) = wt t k x := by rw [wt, wt, Present.siteNorm_neg]

theorem wt_add (ht : 0 < t) (k : ℕ) (x y : Site) : wt t k (x + y) ≤ wt t k x * wt t k y := by
  have h1 := ratio_nonneg ht x
  have h2 := ratio_nonneg ht y
  rw [wt, wt, wt, ← mul_pow]
  refine pow_le_pow_left₀ (by linarith [ratio_nonneg ht (x + y)]) ?_ k
  have h3 := div_le_div_of_nonneg_right (Present.siteNorm_add x y) ht.le
  rw [add_div] at h3
  nlinarith [mul_nonneg h1 h2]

theorem wt_mono (ht : 0 < t) (hkl : k ≤ l) (x : Site) : wt t k x ≤ wt t l x :=
  pow_le_pow_right₀ (by linarith [ratio_nonneg ht x]) hkl

theorem wt_length (ht : 0 < t) (hR : t ≤ R) (k : ℕ) (x : Site) : wt R k x ≤ wt t k x := by
  have h1 := ratio_nonneg (ht.trans_le hR) x
  exact pow_le_pow_left₀ (by linarith) (by gcongr; exact norm_nonneg _) k

theorem wt_mul (t : ℝ) (k l : ℕ) (x : Site) : wt t k x * wt t l x = wt t (k + l) x := (pow_add _ _ _).symm

theorem NormLE.nonneg (ht : 0 < t) (hf : NormLE t k f A) : 0 ≤ A :=
  (tsum_nonneg fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le).trans hf.le

theorem NormLE.mono (hf : NormLE t k f A) (hAB : A ≤ B) : NormLE t k f B := ⟨hf.summable, hf.le.trans hAB⟩

theorem normLE_of_le {F : Site → ℝ} (ht : 0 < t) (hF : Summable F) (hA : ∑' x, F x ≤ A) (h : ∀ x, |f x| * wt t k x ≤ F x) : NormLE t k f A := by
  have hs : Summable fun x => |f x| * wt t k x := .of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le) h hF
  exact ⟨hs, (hs.tsum_le_tsum h hF).trans hA⟩

theorem NormLE.weight (ht : 0 < t) (hf : NormLE t l f A) (hkl : k ≤ l) : NormLE t k f A :=
  normLE_of_le ht hf.summable hf.le fun x => mul_le_mul_of_nonneg_left (wt_mono ht hkl x) (abs_nonneg _)

theorem NormLE.summable_abs (ht : 0 < t) (hf : NormLE t k f A) : Summable fun x => |f x| :=
  .of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt ht k x)) hf.summable

theorem NormLE.summable' (ht : 0 < t) (hf : NormLE t k f A) : Summable f := (hf.summable_abs ht).of_abs

theorem NormLE.add (ht : 0 < t) (hf : NormLE t k f A) (hh : NormLE t k h B) : NormLE t k (fun x => f x + h x) (A + B) :=
  normLE_of_le ht (hf.summable.add hh.summable) ((hf.summable.tsum_add hh.summable).trans_le (add_le_add hf.le hh.le)) fun x => by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (wt_pos ht k x).le

theorem NormLE.const_mul (hf : NormLE t k f A) (c : ℝ) : NormLE t k (fun x => c * f x) (|c| * A) := by
  have h1 (x : Site) : |c * f x| * wt t k x = |c| * (|f x| * wt t k x) := by rw [abs_mul, mul_assoc]
  refine ⟨by simpa only [h1] using hf.summable.mul_left |c|, ?_⟩
  simp only [h1, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.le (abs_nonneg _)

theorem NormLE.sub (ht : 0 < t) (hf : NormLE t k f A) (hh : NormLE t k h B) : NormLE t k (fun x => f x - h x) (A + B) := by
  have h1 := hf.add ht (hh.const_mul (-1))
  simpa only [abs_neg, abs_one, one_mul, neg_mul, ← sub_eq_add_neg] using h1

/-- A function bounded by the weight is summable against `f`. -/
theorem NormLE.summable_mul (hf : NormLE t k f A) (hψ : ∀ x, |ψ x| ≤ B * wt t k x) : Summable fun x => ψ x * f x := by
  refine Summable.of_norm_bounded (hf.summable.mul_left B) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (hψ x) (abs_nonneg _)).trans_eq (by ring)

theorem NormLE.abs_tsum_le (hf : NormLE t k f A) (hB : 0 ≤ B) (hψ : ∀ x, |ψ x| ≤ B * wt t k x) : |∑' x, ψ x * f x| ≤ B * A := by
  have h1 (x : Site) : ‖ψ x * f x‖ ≤ B * (|f x| * wt t k x) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hψ x) (abs_nonneg _)).trans_eq (by ring)
  have h2 := tsum_of_norm_bounded (hf.summable.mul_left B).hasSum h1
  rw [tsum_mul_left, Real.norm_eq_abs] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hf.le hB)

/-! ### Convolutions -/

/-- `(y,z) ↦ (y+z,y)`. -/
def sumFirst : Site × Site ≃ Site × Site where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The sum of a convolution against a function that is bounded by the weight, as an absolutely convergent double series. -/
theorem pairing (ht : 0 < t) (hf : NormLE t k f A) (hh : NormLE t k h B) {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C * wt t k x) :
    (Summable fun p : Site × Site => f p.1 * h p.2 * ψ (p.1 + p.2)) ∧ (Summable fun x => ψ x * siteConv f h x) ∧
      ∑' x, ψ x * siteConv f h x = ∑' p : Site × Site, f p.1 * h p.2 * ψ (p.1 + p.2) := by
  have hs : Summable fun p : Site × Site => f p.1 * h p.2 * ψ (p.1 + p.2) := by
    have h1 : Summable fun p : Site × Site => C * ((|f p.1| * wt t k p.1) * (|h p.2| * wt t k p.2)) :=
      (hf.summable.mul_of_nonneg hh.summable (fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le) (fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le)).mul_left C
    refine Summable.of_norm_bounded h1 fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f p.1| * |h p.2| * |ψ (p.1 + p.2)| ≤ |f p.1| * |h p.2| * (C * (wt t k p.1 * wt t k p.2)) :=
          mul_le_mul_of_nonneg_left ((hψ _).trans (mul_le_mul_of_nonneg_left (wt_add ht k _ _) hC)) (by positivity)
      _ = _ := by ring
  have hs' : Summable fun p : Site × Site => ψ p.1 * (f p.2 * h (p.1 - p.2)) := by
    rw [← sumFirst.summable_iff]
    refine hs.congr fun p => ?_
    simp only [sumFirst, Equiv.coe_fn_mk, Function.comp_apply, add_sub_cancel_left]
    ring
  have he (x : Site) : ∑' y, ψ x * (f y * h (x - y)) = ψ x * siteConv f h x := tsum_mul_left
  refine ⟨hs, by simpa only [he] using hs'.prod, ?_⟩
  simp only [← he]
  rw [← hs'.tsum_prod, ← sumFirst.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [sumFirst, Equiv.coe_fn_mk, add_sub_cancel_left]
  ring

theorem NormLE.conv (ht : 0 < t) (hf : NormLE t k f A) (hh : NormLE t k h B) : NormLE t k (siteConv f h) (A * B) := by
  have hf' : NormLE t k (fun x => |f x|) A := ⟨by simpa only [abs_abs] using hf.summable, by simpa only [abs_abs] using hf.le⟩
  have hh' : NormLE t k (fun x => |h x|) B := ⟨by simpa only [abs_abs] using hh.summable, by simpa only [abs_abs] using hh.le⟩
  have hψ (x : Site) : |wt t k x| ≤ 1 * wt t k x := by rw [abs_of_pos (wt_pos ht k x), one_mul]
  obtain ⟨h1, h2, h3⟩ := pairing ht hf' hh' zero_le_one hψ
  have h4 : Summable fun p : Site × Site => (|f p.1| * wt t k p.1) * (|h p.2| * wt t k p.2) :=
    hf.summable.mul_of_nonneg hh.summable (fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le) (fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le)
  refine normLE_of_le ht h2 ?_ fun x => ?_
  · rw [h3]
    refine (h1.tsum_le_tsum (fun p => ?_) h4).trans ?_
    · refine (mul_le_mul_of_nonneg_left (wt_add ht k p.1 p.2) (by positivity)).trans_eq (by ring)
    · rw [← hf.summable.tsum_mul_tsum hh.summable h4]
      exact mul_le_mul hf.le hh.le (tsum_nonneg fun x => mul_nonneg (abs_nonneg _) (wt_pos ht k x).le) (hf.nonneg ht)
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos ht k x).le
    have h5 : Summable fun y => |f y| * |h (x - y)| := by
      refine Summable.of_nonneg_of_le (fun y => by positivity) (fun y => ?_) ((hf.summable_abs ht).mul_right (∑' z, |h z|))
      exact mul_le_mul_of_nonneg_left ((hh.summable_abs ht).le_tsum _ fun _ _ => abs_nonneg _) (abs_nonneg _)
    have h6 : Summable fun y => ‖f y * h (x - y)‖ := h5.congr fun y => by rw [Real.norm_eq_abs, abs_mul]
    refine (norm_tsum_le_tsum_norm h6).trans_eq (tsum_congr fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]

theorem normLE_zero_of_summable (hf : Summable f) : NormLE 1 0 f (∑' x, |f x|) := by
  have h (x : Site) : |f x| * wt 1 0 x = |f x| := by rw [wt, pow_zero, mul_one]
  exact ⟨by simpa only [h] using hf.abs, by simp only [h]; exact le_rfl⟩

theorem hasSum_siteConv {a b : ℝ} (hf : HasSum f a) (hh : HasSum h b) : HasSum (siteConv f h) (a * b) := by
  have h1 := normLE_zero_of_summable hf.summable
  have h2 := normLE_zero_of_summable hh.summable
  obtain ⟨h3, h4, h5⟩ := pairing (ψ := fun _ => 1) one_pos h1 h2 zero_le_one fun x => by simp [wt]
  simp only [one_mul, mul_one] at h3 h4 h5
  have h6 := h4.hasSum
  rwa [h5, ← hf.summable.tsum_mul_tsum hh.summable h3, hf.tsum_eq, hh.tsum_eq] at h6

theorem siteConv_comm (f h : Site → ℝ) : siteConv f h = siteConv h f := by
  funext x
  rw [siteConv, ← (Equiv.subLeft x).tsum_eq, siteConv]
  exact tsum_congr fun y => by rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem siteConv_neg (hf : ∀ x, f (-x) = f x) (hh : ∀ x, h (-x) = h x) (x : Site) : siteConv f h (-x) = siteConv f h x := by
  rw [siteConv, ← (Equiv.neg Site).tsum_eq, siteConv]
  refine tsum_congr fun y => ?_
  rw [Equiv.neg_apply, hf, ← hh, neg_sub, sub_eq_add_neg, neg_neg, neg_add_eq_sub]

theorem siteConv_nonneg (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (x : Site) : 0 ≤ siteConv f h x := tsum_nonneg fun _ => mul_nonneg (hf _) (hh _)

theorem summable_conv_term (hf : Summable f) (hh : Summable h) (x : Site) : Summable fun y => f y * h (x - y) := by
  refine Summable.of_norm_bounded (hf.abs.mul_right (∑' z, |h z|)) fun y => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hh.abs.le_tsum _ fun _ _ => abs_nonneg _) (abs_nonneg _)

/-- The double convolution as a double series. -/
theorem siteConv_siteConv (hf : Summable f) (hh : Summable h) (hq : Summable q) (x : Site) :
    (Summable fun p : Site × Site => f p.1 * h p.2 * q (x - p.1 - p.2)) ∧
      siteConv (siteConv f h) q x = ∑' p : Site × Site, f p.1 * h p.2 * q (x - p.1 - p.2) ∧
      siteConv f (siteConv h q) x = ∑' p : Site × Site, f p.1 * h p.2 * q (x - p.1 - p.2) := by
  have h1 (z : Site) : |q (x - z)| ≤ (∑' y, |q y|) * wt 1 0 z := by
    rw [wt, pow_zero, mul_one]
    exact hq.abs.le_tsum (x - z) fun _ _ => abs_nonneg _
  obtain ⟨h2, h3, h4⟩ := pairing (ψ := fun z => q (x - z)) one_pos (normLE_zero_of_summable hf) (normLE_zero_of_summable hh) (tsum_nonneg fun _ => abs_nonneg _) h1
  simp only [← sub_sub] at h2 h4
  refine ⟨h2, ?_, ?_⟩
  · rw [← h4, siteConv]
    exact tsum_congr fun z => mul_comm _ _
  · rw [h2.tsum_prod, siteConv]
    refine tsum_congr fun y => ?_
    rw [siteConv, ← tsum_mul_left]
    exact tsum_congr fun z => (mul_assoc _ _ _).symm

theorem summable_siteConv (hf : Summable f) (hh : Summable h) : Summable (siteConv f h) := (hasSum_siteConv hf.hasSum hh.hasSum).summable

theorem siteConv_assoc (hf : Summable f) (hh : Summable h) (hq : Summable q) : siteConv (siteConv f h) q = siteConv f (siteConv h q) := by
  funext x
  obtain ⟨-, h1, h2⟩ := siteConv_siteConv hf hh hq x
  rw [h1, h2]

theorem siteConv_add_left (hf : Summable f) (hh : Summable h) (hq : Summable q) : siteConv (fun x => f x + h x) q = fun x => siteConv f q x + siteConv h q x := by
  funext x
  simp only [siteConv, add_mul]
  exact (summable_conv_term hf hq x).tsum_add (summable_conv_term hh hq x)

theorem siteConv_const_mul_left (c : ℝ) (f q : Site → ℝ) : siteConv (fun x => c * f x) q = fun x => c * siteConv f q x := by
  funext x
  simp only [siteConv, mul_assoc, tsum_mul_left]

theorem siteConv_sub_right (hf : Summable f) (hh : Summable h) (hq : Summable q) : siteConv q (fun x => f x - h x) = fun x => siteConv q f x - siteConv q h x := by
  funext x
  simp only [siteConv, mul_sub]
  exact (summable_conv_term hq hf x).tsum_sub (summable_conv_term hq hh x)

theorem siteConv_const_mul_right (c : ℝ) (f q : Site → ℝ) : siteConv q (fun x => c * f x) = fun x => c * siteConv q f x := by
  rw [siteConv_comm, siteConv_const_mul_left, siteConv_comm]

end Phi44Eps.Proofs.Comparison
