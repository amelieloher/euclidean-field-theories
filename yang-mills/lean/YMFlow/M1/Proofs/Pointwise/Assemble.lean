module

public import YMFlow.M1.Proofs.Pointwise.Numeric
public import YMFlow.M1.Proofs.Pointwise.FlowUps
public import YMFlow.M1.Proofs.Pointwise.FlowRows
public import YMFlow.M1.Statements.Large
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The preamble claim `α < γ ≤ α + 2κ log b ≤ C α`. -/
theorem weak_part {α γ κb : ℝ} (h3 : 3 ≤ α) (h1 : α < γ) (h2 : γ ≤ α + 2 * κb) :
    γ ≤ (1 + |2 * κb| / 3) * α := by
  have h4 : 2 * κb ≤ |2 * κb| := le_abs_self _
  have h5 : 0 ≤ |2 * κb| := abs_nonneg _
  nlinarith

section Generic

variable {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N} {R : Type} [CommRing R] [DecidableEq R] [Fintype (Link R)]
  {I : Type} (d : RowData R N I) {T Ups H : Field R (SU N) → ℝ} {γ α : ℝ}

/-- The mixed derivative bound for `H` and `Υ`. -/
theorem generic_mixed (hL : LogOK N c₁ L) (hN : N ≠ 0)
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (hr : EnergyRep H γ)
    (hΥ : ∀ U, Ups U = T U - H U + H 1) {Cm : ℕ → ℝ} (hCm0 : ∀ k, 0 ≤ Cm k)
    (hCm : ∀ k, 1 ≤ k → Mixed.Bound N k (Cm k)) {Cmax DLmax CR Cw Bm C : ℝ}
    (hCmax : ∀ k, k ≤ 6 → Cm k ≤ Cmax) (hDL : ∀ k, k ≤ 6 → Dlog k Bm ≤ DLmax)
    (hCR : 0 ≤ CR) (hCw : 1 ≤ Cw) (hBm1 : 1 ≤ Bm)
    (hBm : ∀ (V : SU N) (n : ℕ), n ≤ 6 → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) (hγα : γ ≤ Cw * α)
    (hdB : ∀ l, d.B l = if l = 1 ∨ l = 2 then CR * α else CR * α ^ 2)
    (hC : Cmax * (DLmax * Cw ^ 6 + (6 * CR + DLmax * Cw ^ 6)) ≤ C) {k : ℕ} (hk1 : 1 ≤ k)
    (hk6 : k ≤ 6) (es : Fin k → Link R) (As : Fin k → Field R (Lie N))
    (hAs : ∀ i, IsUnitFieldAt (es i) (As i)) (U : Field R (SU N)) :
    |mixedDeriv H As U| + |mixedDeriv Ups As U| ≤ C * α ^ k := by
  have hB' : ∀ (V : SU N) (n : ℕ), n ≤ k → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm :=
    fun V n hn => hBm V n (hn.trans hk6)
  have hαk : 0 ≤ α ^ k := pow_nonneg (by linarith) k
  have hDk0 : 0 ≤ Dlog k Bm := Dlog_nonneg k (by linarith)
  have hγk : γ ^ k ≤ Cw ^ 6 * α ^ k := num_gamma hα (by linarith) hγα hCw hk6
  have hDγ : Dlog k Bm * γ ^ k ≤ DLmax * Cw ^ 6 * α ^ k := by
    calc Dlog k Bm * γ ^ k ≤ DLmax * (Cw ^ 6 * α ^ k) :=
          mul_le_mul (hDL k hk6) hγk (pow_nonneg (by linarith) k) ((hDk0.trans (hDL k hk6)))
      _ = _ := by ring
  have hM0 : ∀ i, 1 ≤ i → i ≤ k →
      (k : ℝ) * d.B i + Dlog k Bm * γ ^ k ≤ (6 * CR + DLmax * Cw ^ 6) * α ^ k := by
    intro i hi1 hik
    have h1 : d.B i ≤ CR * α ^ k := by rw [hdB i]; exact num_B hα hCR hi1 hik
    have h2 : (k : ℝ) * d.B i ≤ 6 * (CR * α ^ k) :=
      mul_le_mul (by exact_mod_cast hk6) h1 (d.B_nonneg i) (by norm_num)
    nlinarith
  have hHm := H_mixed (hCm k hk1) hk1 hr hγ hBm1 hB' es As hAs U
  have hUm := ups_mixed d (hCm k hk1) hk1 hk6 hL hN hT hr hΥ hγ hBm1 hB' hM0 es As hAs U
  have hCk := hCmax k hk6
  have hCk0 := hCm0 k
  have hq : 0 ≤ (6 * CR + DLmax * Cw ^ 6) := by
    have : 0 ≤ DLmax := hDk0.trans (hDL k hk6)
    positivity
  have e1 : Cm k * (Dlog k Bm * γ ^ k) ≤ Cmax * (DLmax * Cw ^ 6 * α ^ k) :=
    mul_le_mul hCk hDγ (mul_nonneg hDk0 (pow_nonneg (by linarith) k)) (hCk0.trans hCk)
  have e2 : Cm k * ((6 * CR + DLmax * Cw ^ 6) * α ^ k) ≤
      Cmax * ((6 * CR + DLmax * Cw ^ 6) * α ^ k) :=
    mul_le_mul_of_nonneg_right hCk (mul_nonneg hq hαk)
  have e3 : Cmax * (DLmax * Cw ^ 6 * α ^ k) + Cmax * ((6 * CR + DLmax * Cw ^ 6) * α ^ k) =
      Cmax * (DLmax * Cw ^ 6 + (6 * CR + DLmax * Cw ^ 6)) * α ^ k := by ring
  have e4 := mul_le_mul_of_nonneg_right hC hαk
  linarith

omit [CommRing R] in
/-- The curve clause. -/
theorem generic_curve (hL : LogOK N c₁ L) (hN : N ≠ 0)
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (hr : EnergyRep H γ)
    (hΥ : ∀ U, Ups U = T U - H U + H 1) {CR Cw Bm C : ℝ} (hBm1 : 1 ≤ Bm)
    (hB : ∀ V : SU N, ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (hα : 1 ≤ α) (hγ0 : 0 ≤ γ) (hγα : γ ≤ Cw * α)
    (hdB : ∀ l, d.B l = if l = 1 ∨ l = 2 then CR * α else CR * α ^ 2)
    (hC : CR + Cw * Bm ≤ C) (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ 2 (fun t : ℝ => Ups (expMul (t • A) U)) ∧
      ∀ s, -(C * α * ∑ e, ‖A e‖ ^ 2) ≤ iteratedDeriv 2 (fun t : ℝ => Ups (expMul (t • A) U)) s := by
  obtain ⟨hc, hb⟩ := ups_curve d hL hN hT hr hγ0 hB hΥ U A
  refine ⟨hc, fun s => le_trans ?_ (hb s)⟩
  have hS : 0 ≤ ∑ e, ‖A e‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : d.B 2 = CR * α := by rw [hdB 2]; simp
  have h3 : γ * Bm ≤ Cw * α * Bm := mul_le_mul_of_nonneg_right hγα (by linarith)
  rw [neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_right ?_ hS
  rw [h2]
  have h4 : (CR + Cw * Bm) * α ≤ C * α := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

end Generic

end YMFlow.M1.Pointwise
