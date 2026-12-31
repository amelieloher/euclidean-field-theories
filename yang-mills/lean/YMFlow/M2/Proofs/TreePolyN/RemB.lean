module

public import YMFlow.M2.Proofs.TreePolyN.RemA
public import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor13

/-!
# TreePolyN: the remainder of the Taylor expansion on the cube, (iii) (12:89-93)

`P(1_Y 𝒲^s A) = P_Y(𝒲^s A) = Σ_K s^K a_K(P_Y)` for `|s| ≤ t = 2c/(R r₀)`, with
`|a_K(P_Y)| t^K ≤ M`, so the remainder after order `n` is `≤ 2M (s/t)^{n+1}` for `s ≤ t/2`; and
`|a_k(P) - a_k(P_Y)| ≤ C r₀^{k+d} e^{-νR/2} ‖P‖°_ν` (`far_l`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped ENNReal

variable {N : ℕ}

/-- The tail of a power series with geometric coefficient bounds. -/
theorem tail_bound {a : ℕ → ℝ} {s t x M : ℝ} (hx : HasSum (fun K => s ^ K * a K) x)
    (hM : ∀ K, |a K| * t ^ K ≤ M) (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t / 2) (n : ℕ) :
    |x - ∑ k ∈ range (n + 1), s ^ k * a k| ≤ 2 * M * (s / t) ^ (n + 1) := by
  have hq0 : 0 ≤ s / t := div_nonneg hs ht.le
  have hq1 : s / t ≤ 1 / 2 := by rw [div_le_iff₀ ht]; linarith
  have hM0 : 0 ≤ M := (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le 0)).trans (hM 0)
  have e := hx.summable.sum_add_tsum_nat_add (n + 1)
  rw [hx.tsum_eq] at e
  rw [← e, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hg : HasSum (fun K => M * (s / t) ^ (n + 1) * (s / t) ^ K)
      (M * (s / t) ^ (n + 1) * (1 - s / t)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  refine (tsum_of_norm_bounded hg fun K => ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
    have h1 := hM (K + (n + 1))
    have htK : 0 < t ^ (K + (n + 1)) := pow_pos ht _
    calc s ^ (K + (n + 1)) * |a (K + (n + 1))|
        = (s / t) ^ (K + (n + 1)) * (|a (K + (n + 1))| * t ^ (K + (n + 1))) := by
          rw [div_pow]; field_simp
      _ ≤ (s / t) ^ (K + (n + 1)) * M := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0 _)
      _ = M * (s / t) ^ (n + 1) * (s / t) ^ K := by ring
  · have : (1 - s / t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc M * (s / t) ^ (n + 1) * (1 - s / t)⁻¹ ≤ M * (s / t) ^ (n + 1) * 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * M * (s / t) ^ (n + 1) := by ring

/-- The remainder for a polynomial with all links in the cube. -/
theorem box_remainder (hN : 2 ≤ N) {Q : ZPoly N} {d : ℕ} (hd : Q.DegLE d)
    (hQ : ∀ l, Summable fun y : Fin l → Lib.Taylor.Slot N => |Q l y|) {R : ℕ}
    (hbox : ∀ l (y : Fin l → Lib.Taylor.Slot N), Q l y ≠ 0 → ∀ i, InBox R (y i).1) {r₀ : ℝ} (hR : 1 ≤ R)
    (hr : 1 ≤ r₀) {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ r₀) {s : ℝ} (hs : 0 < s)
    (hsc : s ≤ cst N / (R * r₀)) (n : ℕ) :
    |Q.eval (Wfill s A) - ∑ k ∈ range (n + 1), s ^ k * aK Q A k| ≤
      2 * (∑ l ∈ range (d + 1), (∑' y : Fin l → Lib.Taylor.Slot N, |Q l y|) *
        (CL N / (2 * cst N / (R * r₀))) ^ l) * (s / (2 * cst N / (R * r₀))) ^ (n + 1) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hX : 0 < (R : ℝ) * r₀ := by positivity
  have hc := cst_pos hN
  set t := 2 * cst N / (R * r₀) with htd
  have ht : 0 < t := by positivity
  have hφr : ∀ x, |Lib.Taylor.coord A x| ≤ r₀ := fun x => (Lib.Taylor.abs_coord_le A x).trans (hA _)
  have hσ : ∀ l (y : Fin l → Lib.Taylor.Slot N), Q l y ≠ 0 → ∀ i,
      sigL (fun x => t * |Lib.Taylor.coord A x|) (y i).1.1 (y i).1.2 ≤ 1 / 4 := fun l y hy i =>
    (sigL_box hN hR hr ht.le le_rfl (fun _ => abs_nonneg _) hφr (hbox l y hy i)).trans (small_N hN)
  have hst : s ≤ t / 2 := by
    rw [htd, mul_div_assoc, mul_div_cancel_left₀ _ (two_ne_zero)]
    exact hsc
  have hx := series hd hQ A (fun _ => abs_nonneg _) (fun _ => le_rfl) ht hσ s
    (by rw [abs_of_pos hs]; linarith)
  exact tail_bound hx (aK_bound hd hQ A (fun _ => abs_nonneg _) (fun _ => le_rfl) ht hσ) ht hs.le
    hst n

/-- Summability of the terms of `a_k`. -/
theorem summable_term {ν : ℝ} (hν : 0 < ν) {P Q : ZPoly N} {l : ℕ}
    (hs : Summable fun y : Fin l → Lib.Taylor.Slot N => Real.exp (ν * rad y) * |P l y|)
    (hQ : ∀ y, |Q l y| ≤ |P l y|) {A : Field ℤ (Lie N)} {r₀ : ℝ} (hr : 1 ≤ r₀)
    (hA : ∀ e, ‖A e‖ ≤ r₀) (k : ℕ) :
    Summable fun y : Fin l → Lib.Taylor.Slot N => Q l y * ev (Lib.Taylor.coord A) (Th y k) := by
  have hr0 : 0 ≤ r₀ := by linarith
  have hC := Cfar_nonneg (N := N) hν k l
  refine Summable.of_norm_bounded (hs.mul_left (r₀ ^ (k + l) * Cfar N ν k l)) fun y => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_ev_le_lam hr0 hA y k
  have h2 := lam_pow_le (N := N) hν (k + l) (rad y)
  have h3 : Real.exp (ν / 2 * rad y) ≤ Real.exp (ν * rad y) :=
    Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ rad y := Nat.cast_nonneg _; nlinarith)
  have := pexp_nonneg (half_pos hν) (k + l)
  have := K0_nonneg (N := N)
  have := CL_nonneg (N := N)
  calc |Q l y| * |ev (Lib.Taylor.coord A) (Th y k)|
      ≤ |P l y| * (r₀ ^ (k + l) * (CL N ^ l * ((4 * (K0 N + 1)) ^ (k + l) * pexp (ν / 2) (k + l) *
          Real.exp (ν * rad y)))) :=
        mul_le_mul (hQ y) (h1.trans (by gcongr; exact h2.trans (by gcongr))) (abs_nonneg _)
          (abs_nonneg _)
    _ = r₀ ^ (k + l) * Cfar N ν k l * (Real.exp (ν * rad y) * |P l y|) := by unfold Cfar; ring

/-- The far part of `a_k`. -/
theorem far_bound {ν : ℝ} (hν : 0 < ν) {P : ZPoly N} {d : ℕ} (hd : P.DegLE d)
    (hs : ∀ l, Summable fun y : Fin l → Lib.Taylor.Slot N => Real.exp (ν * rad y) * |P l y|)
    {A : Field ℤ (Lie N)} {r₀ : ℝ} (hr : 1 ≤ r₀) (hA : ∀ e, ‖A e‖ ≤ r₀) (R k : ℕ) :
    |aK P A k - aK (boxP R P) A k| ≤ ∑ l ∈ range (d + 1), r₀ ^ (k + l) * Cfar N ν k l *
      Real.exp (-(ν * R / 2)) * ∑' y : Fin l → Lib.Taylor.Slot N, Real.exp (ν * rad y) * |P l y| := by
  rw [aK_eq_sum hd, aK_eq_sum (boxP_degLE hd), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have h1 := summable_term hν (hs l) (fun _ => le_rfl) hr hA k
  have h2 := summable_term hν (hs l) (abs_boxP_le R P l) hr hA k
  obtain ⟨h3, h4⟩ := far_l hν (hs l) hr hA R k
  rw [← h1.tsum_sub h2, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ?_).trans ((Summable.tsum_le_tsum (fun y => ?_) ?_ h3).trans h4)
  · refine h3.congr fun y => ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  · rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  · refine h3.congr fun y => ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]

end YMFlow.M2.Proofs.TreePolyN
