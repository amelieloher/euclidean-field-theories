module

public import YMFlow.M3.Proofs.Insert.Nd

/-!
# l.insert, helper: Taylor polynomials in `d` and series of remainders

`f(z + d) = P(d) + Rem_Lf(-d)(z)` with `P` the Taylor polynomial at `z` (as a `pe`), and a series
`Σ_e w_e Rem_Lf_e(-d_e)` with `|w_e| ≤ B_e`, `Σ B_e(1 + |d_e|)^L < ∞` and `‖D^{m+L}f_e‖ ≤ b_m` is smooth with
`‖D^m‖ ≤ b_mΣB_e(1 + |d_e|)^L` (Mathlib `contDiff_tsum`, `iteratedFDeriv_tsum_apply`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3

theorem taylor_pe4 {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (z d : Dir → ℝ) :
    f (z + d) = pe (f z) (fun a => dd f (ev a) z) (fun a b => (1 / 2) * dd (dd f (ev b)) (ev a) z)
      (fun a b c => (1 / 6) * dd (dd (dd f (ev c)) (ev b)) (ev a) z) d + Rem 4 f (-d) z := by
  rw [taylor_eq 4 hf]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ddn_zero, ddn_one, ddn_two hf, ddn_three hf,
    smul_eq_mul, pe, Fin.sum_univ_four]
  norm_num [Nat.factorial]
  ring

theorem taylor_pe2 {f : (Dir → ℝ) → ℝ} (z d : Dir → ℝ) (hf : ContDiff ℝ ∞ f) :
    f (z + d) = pe (f z) (fun a => dd f (ev a) z) 0 0 d + Rem 2 f (-d) z := by
  rw [taylor_eq 2 hf]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ddn_zero, ddn_one, smul_eq_mul, pe, Fin.sum_univ_four,
    Pi.zero_apply]
  norm_num [Nat.factorial]
  ring

theorem taylor_peH {H : Dir → (Dir → ℝ) → ℝ} (hH : ∀ a, ContDiff ℝ ∞ (H a)) (z d : Dir → ℝ) :
    ∑ a, d a * H a (z + d) = pe 0 (fun a => H a z) (fun a b => dd (H a) (ev b) z)
      (fun a b c => (1 / 2) * dd (dd (H a) (ev c)) (ev b) z) d + ∑ a, d a * Rem 3 (H a) (-d) z := by
  simp only [fun a => taylor_eq 3 (hH a) z d]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ddn_zero, ddn_one, ddn_two (hH _), smul_eq_mul, pe,
    Fin.sum_univ_four]
  norm_num [Nat.factorial]
  ring

/-! ## Series of remainders -/

theorem remsum {ι : Type*} {L : ℕ} {f : ι → (Dir → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (b : ℕ → ℝ)
    (hbn : ∀ m, 0 ≤ b m) (hb : ∀ m i y, ‖iteratedFDeriv ℝ (m + L) (f i) y‖ ≤ b m) (d : ι → Dir → ℝ) (B w : ι → ℝ)
    (hs : Summable fun i => B i * (1 + ‖d i‖) ^ L) (hw : ∀ i, |w i| ≤ B i) :
    ContDiff ℝ ∞ (fun z => ∑' i, w i * Rem L (f i) (-d i) z) ∧
      ∀ m z, ‖iteratedFDeriv ℝ m (fun z => ∑' i, w i * Rem L (f i) (-d i) z) z‖ ≤
        b m * ∑' i, B i * (1 + ‖d i‖) ^ L := by
  have hc : ∀ i, ContDiff ℝ ∞ fun z => w i * Rem L (f i) (-d i) z := fun i =>
    contDiff_const.mul (contDiff_rem L (hf i) _)
  have hbound : ∀ (k : ℕ) (i : ι) (z : Dir → ℝ),
      ‖iteratedFDeriv ℝ k (fun z => w i * Rem L (f i) (-d i) z) z‖ ≤ b k * (B i * (1 + ‖d i‖) ^ L) := by
    intro k i z
    rw [norm_iter_const_mul (contDiff_rem L (hf i) _)]
    have h1 := rem_iter_bound L k (hf i) (hb k i) (-d i) z
    rw [norm_neg] at h1
    have h2 : ‖d i‖ ^ L ≤ (1 + ‖d i‖) ^ L := pow_le_pow_left₀ (norm_nonneg _) (by linarith) L
    have hB : 0 ≤ B i := (abs_nonneg _).trans (hw i)
    calc |w i| * ‖iteratedFDeriv ℝ k (Rem L (f i) (-d i)) z‖ ≤ B i * (b k * ‖d i‖ ^ L) :=
          mul_le_mul (hw i) h1 (norm_nonneg _) hB
      _ ≤ B i * (b k * (1 + ‖d i‖) ^ L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hbn k)) hB
      _ = b k * (B i * (1 + ‖d i‖) ^ L) := by ring
  have hsum : ∀ k : ℕ, Summable fun i => b k * (B i * (1 + ‖d i‖) ^ L) := fun k => hs.mul_left _
  refine ⟨contDiff_tsum hc (fun k _ => hs.mul_left (b k)) fun k i z _ => hbound k i z, fun m z => ?_⟩
  rw [iteratedFDeriv_tsum_apply hc (fun k _ => hs.mul_left (b k)) (fun k i z _ => hbound k i z)
    le_top z, ← tsum_mul_left]
  have hn : Summable fun i => ‖iteratedFDeriv ℝ m (fun z => w i * Rem L (f i) (-d i) z) z‖ :=
    (hsum m).of_nonneg_of_le (fun i => norm_nonneg _) fun i => hbound m i z
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun i => hbound m i z) (hsum m))

end YMFlow.M3.Proofs.Insert
