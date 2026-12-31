module

public import KPZ.Statements.Sec09a.Tails
import KPZ.Proofs.Sec09a.Tails.ExpTailBasic
import KPZ.Proofs.Sec09a.Tails.GaussianFacts

/-!
# Lemma 9.2(b): the proof

Proof of `KPZ.ExponentialTail.partB.Stmt`: with `f = -log G`,
`G(z) = P[Y + E ≥ z]`, one has `f(m) ≤ log 2` (median, `E ≥ 0`) and `f(m + B + Q) ≥ Q - log 2`
(separating `{E ≥ Q}`); the secant of the concave `log G` through these two points gives
`f(m + z(B + Q)) ≥ z(Q - 2 log 2) ≥ zQ/2` for `z ≥ 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Tails

theorem exponentialTail_partB_aux : ExponentialTail.partB.Stmt := by
  intro Ω _ P _ Y hY hconc m hm1 hm2 B Q hB hQ hPB z hz
  set h : ℝ → ℝ := fun z => Real.log (tailG P Y z) with hh
  have hQ0 : 0 ≤ Q := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `h m ≥ -log 2`
  have hm : -Real.log 2 ≤ h m := by
    have h1 : (1 / 2 : ℝ) ≤ tailG P Y m := hm2.trans (tailG_ge m)
    have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this
    exact this
  -- `h (m + B + Q) ≤ log 2 - Q`
  have hc : h (m + B + Q) ≤ Real.log 2 - Q := by
    have h1 : tailG P Y (m + B + Q) ≤ P.real (Y ⁻¹' Ioi (m + B)) + Real.exp (-Q) :=
      tailG_le_add hQ0 (fun a e hae => by
        by_cases ha : m + B < a
        · exact Or.inl ha
        · exact Or.inr (by simp only [not_lt] at ha; linarith))
    have h2 : tailG P Y (m + B + Q) ≤ 2 * Real.exp (-Q) := by
      have : P.real (Y ⁻¹' Ioi (m + B)) = P.real {ω | m + B < Y ω} := rfl
      linarith
    have h3 := Real.log_le_log (tailG_pos _) h2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h3
    show Real.log (tailG P Y (m + B + Q)) ≤ _
    linarith
  have hD : 0 < B + Q := by linarith
  -- secant: `h w ≤ z h c - (z - 1) h m`
  have hsec0 := concave_secant hconc (x := m) (y := m + B + Q) (z := m + z * (B + Q))
    (by linarith) (by nlinarith)
  have e1 : m + B + Q - m = B + Q := by ring
  have e2 : m + z * (B + Q) - m = z * (B + Q) := by ring
  have e3 : m + z * (B + Q) - (m + B + Q) = (z - 1) * (B + Q) := by ring
  simp only [e1, e2, e3] at hsec0
  have hsec : (B + Q) * h (m + z * (B + Q)) ≤
      z * (B + Q) * h (m + B + Q) - (z - 1) * (B + Q) * h m := hsec0
  have hw : h (m + z * (B + Q)) ≤ z * h (m + B + Q) - (z - 1) * h m := by
    have : (B + Q) * h (m + z * (B + Q)) ≤ (B + Q) * (z * h (m + B + Q) - (z - 1) * h m) := by
      nlinarith
    exact le_of_mul_le_mul_left this hD
  have hw2 : h (m + z * (B + Q)) ≤ -(z * Q) / 2 := by
    have h1 : z * h (m + B + Q) ≤ z * (Real.log 2 - Q) := mul_le_mul_of_nonneg_left hc (by linarith)
    have h2 : (z - 1) * (-Real.log 2) ≤ (z - 1) * h m :=
      mul_le_mul_of_nonneg_left hm (by linarith)
    nlinarith
  calc P.real {ω | m + z * (B + Q) ≤ Y ω} ≤ tailG P Y (m + z * (B + Q)) := tailG_ge _
    _ = Real.exp (h (m + z * (B + Q))) := (Real.exp_log (tailG_pos _)).symm
    _ ≤ _ := Real.exp_le_exp.2 hw2

end KPZ.Tails
