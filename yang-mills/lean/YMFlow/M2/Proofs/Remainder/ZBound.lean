module

public import YMFlow.M2.Proofs.Remainder.ZTerm
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Series.Series06

/-!
# The uniform bounds of the differences of a local term and their summability

`‖D^k(τ ↦ κ a_Y(θ_x exp(s(A + Στ_l X_l δ_{e_l}))) - κ a_Y(θ_x exp(sA)))‖ ≤ |κ| M_k ‖a_Y‖_{C^n} ι`, where
`ι` is the number of the links `e_l` in `Y + x` (the difference is `0` if there is none). Summed over
`(x, Y)` this is finite by `Σ_x [e ∈ Y + x] = |Y|` (M1 `swap_shift`) and the weighted bound of the
local terms.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ}

theorem cNorm_mono {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (Y : Finset (Link R)) {j n : ℕ} (h : j ≤ n) : cNorm f Y j ≤ cNorm f Y n :=
  iSup₂_le fun i hi => Lib.OneStep.supDeriv_le_cNorm f Y (by have := Finset.mem_range.1 hi; omega)

theorem Mk_nonneg (n : ℕ) {Cm r s : ℝ} (hCm : 0 ≤ Cm) (hr : 0 ≤ r) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ Mk n Cm r s k := by
  unfold Mk
  positivity

theorem locSlice_diff_bound0 {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ s : ℝ) (x : Pt ℤ)
    (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) {n : ℕ} (es : Fin n → Link ℤ) (Xs : Fin n → Lie N)
    (τ : Fin n → ℝ) :
    ‖locSlice W κ s x Y A es Xs τ - locSlice W κ s x Y A es Xs 0‖ ≤
      |κ| * 2 * (cNorm (W.a Y) Y n).toReal := by
  have hc : (cNorm (W.a Y) Y 0).toReal ≤ (cNorm (W.a Y) Y n).toReal :=
    ENNReal.toReal_mono (Lib.OneStep.cNorm_ne_top W Y n) (cNorm_mono _ Y (Nat.zero_le n))
  have h1 : ∀ τ', ‖locSlice W κ s x Y A es Xs τ'‖ ≤ |κ| * (cNorm (W.a Y) Y n).toReal := by
    intro τ'
    unfold locSlice
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((Lib.OneStep.norm_le_cNorm W Y _).trans hc) (abs_nonneg κ)
  refine (norm_sub_le _ _).trans ?_
  linarith [h1 τ, h1 0]

theorem locSlice_diff_bound (hS : Facts.SU.Stmt N) {n : ℕ} {Cm : ℝ} (hC : Lib.OneStep.CmProp N n Cm)
    {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2)
    (x : Pt ℤ) (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) (es : Fin n → Link ℤ)
    (Xs : Fin n → Lie N) {k : ℕ} (hk : k ≤ n) (τ : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (fun τ => locSlice W κ s x Y A es Xs τ - locSlice W κ s x Y A es Xs 0) τ‖ ≤
      |κ| * Mk n Cm (∑ l, ‖Xs l‖) s k * (cNorm (W.a Y) Y n).toReal * indS x Y es := by
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hr : 0 ≤ ∑ l, ‖Xs l‖ := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hM := Mk_nonneg n hCm hr hs0.le k
  by_cases hP : ∃ l, es l ∈ shiftLinks x Y
  swap
  · have h0 : (fun τ => locSlice W κ s x Y A es Xs τ - locSlice W κ s x Y A es Xs 0) =
        fun _ => (0 : ℝ) := funext fun τ => by rw [locSlice_const W κ s x Y A es Xs hP τ, sub_self]
    rw [h0, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg κ) hM) ENNReal.toReal_nonneg)
      (indS_nonneg x Y es)
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (abs_nonneg κ) hM)
    ENNReal.toReal_nonneg) (one_le_indS hP))
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [norm_iteratedFDeriv_zero]
    refine (locSlice_diff_bound0 W κ s x Y A es Xs τ).trans (le_of_eq ?_)
    simp [Mk]
  obtain ⟨hcd, hb⟩ := locSlice_contDiffAt hS hC W κ hs0 hs1 x Y A es Xs hk1 hk τ
  have e1 : iteratedFDeriv ℝ k
      (fun τ => locSlice W κ s x Y A es Xs τ - locSlice W κ s x Y A es Xs 0) τ =
      iteratedFDeriv ℝ k (locSlice W κ s x Y A es Xs) τ -
        iteratedFDeriv ℝ k (fun _ => locSlice W κ s x Y A es Xs 0) τ :=
    iteratedFDeriv_sub_apply hcd contDiffAt_const
  rw [e1, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  have hD := Dsum_le (W.a Y) Y hk
  have hne := Lib.OneStep.cNorm_ne_top W Y n
  set K0 := |κ| * (k.factorial * (Cm * (n * ∑ l, ‖Xs l‖) * s) ^ k)
  have hK0 : 0 ≤ K0 := by positivity
  have h2 : ENNReal.ofReal ‖iteratedFDeriv ℝ k (locSlice W κ s x Y A es Xs) τ‖ ≤
      ENNReal.ofReal (K0 * (k * (cNorm (W.a Y) Y n).toReal)) := by
    refine hb.trans ?_
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hne]
    exact mul_le_mul' le_rfl hD
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans ?_
  have hc := (ENNReal.toReal_nonneg : 0 ≤ (cNorm (W.a Y) Y n).toReal)
  have hle : K0 * k ≤ |κ| * Mk n Cm (∑ l, ‖Xs l‖) s k := by
    simp only [K0, Mk]
    have : 0 ≤ (k.factorial * (Cm * (n * ∑ l, ‖Xs l‖) * s) ^ k) := by positivity
    nlinarith [abs_nonneg κ]
  calc K0 * (k * (cNorm (W.a Y) Y n).toReal) = (K0 * k) * (cNorm (W.a Y) Y n).toReal := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hc

theorem summable_locBound {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (K0 : ℝ) (n : ℕ) {n' : ℕ}
    (es : Fin n' → Link ℤ) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      K0 * (cNorm (W.a t.2) t.2 n).toReal * indS t.1 t.2 es := by
  have h : (fun t : Pt ℤ × Finset (Link ℤ) => K0 * (cNorm (W.a t.2) t.2 n).toReal * indS t.1 t.2 es) =
      fun t => ∑ l, K0 * (if es l ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 n).toReal else 0) := by
    funext t
    simp only [indS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [h]
  exact summable_sum fun l _ => (Lib.Series.summable_mem_cNorm W (es l) n).mul_left K0

end YMFlow.M2.Proofs.Remainder
