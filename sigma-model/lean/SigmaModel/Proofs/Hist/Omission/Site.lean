module

public import SigmaModel.Proofs.Hist.Omission.Count
public import SigmaModel.Proofs.Hist.Omission.Split
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `HistorySiteOmission` (p.cpt.omit/noisy, P2:L1895–1914)

The reserved pass factors give `exp (-cReserve b m)`; the omitted cutoff and reserved labels
are then imposed by forced indices, whose number `K ^ |L ∪ B|` is at most half of this decay.
The statements `HistoryForcedLast` and `HistoryJointLaw` enter as hypotheses.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySiteOmission

/-- The logarithm of the index bound is below any multiple of `b` for large `b`. -/
theorem exists_log_le (B : ℝ) (Q : ℕ) (hB : 0 < B) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b, b₀ ≤ b → a * Real.log (logarithmic B Q b) ≤ e * b := by
  set A := |Real.log B| + 2 * Q with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max 1 ((a * A / e) ^ 2), le_max_left _ _, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  set s := Real.sqrt b with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hb1
  have hs2 : s ^ 2 = b := Real.sq_sqrt hb0
  have has : a * A / e ≤ s :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hb)
  have hlogb : Real.log b ≤ 2 * s := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    rw [hs, Real.log_sqrt hb0, ← hs] at h
    linarith
  have h1 : 0 < 1 + Real.log b := by
    have := Real.log_nonneg hb1
    linarith
  have hlog : Real.log (1 + Real.log b) ≤ 2 * s := by
    have h := Real.log_le_sub_one_of_pos h1
    linarith
  have hM : Real.log (logarithmic B Q b) ≤ A * s := by
    unfold logarithmic
    rw [Real.log_mul hB.ne' (pow_pos h1 Q).ne', Real.log_pow, hA]
    have h2 : Real.log B ≤ |Real.log B| * s :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1)
    have h3 : (Q : ℝ) * Real.log (1 + Real.log b) ≤ Q * (2 * s) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  have h4 : a * A ≤ e * s := by
    rw [mul_comm e]
    exact (div_le_iff₀ he).mp has
  calc a * Real.log (logarithmic B Q b) ≤ a * (A * s) := mul_le_mul_of_nonneg_left hM ha.le
    _ = a * A * s := by ring
    _ ≤ e * s * s := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ = e * b := by rw [← hs2]; ring

/-- `HistorySiteOmission` from the forced last successes and the joint law. -/
theorem _root_.SigmaModel.HistorySiteOmission.proof_of (hForced : HistoryForcedLast.Stmt)
    (hJoint : HistoryJointLaw.Stmt) : HistorySiteOmission.Stmt := by
  intro n hn C P c₀ cPath cr Com hC hc₀ hcPath hcr hCom
  obtain ⟨b₀, hb₀, hlarge⟩ := exists_log_le (84 * C ^ 5) (2 * P) (by positivity) Com (cr / 2)
    hCom (half_pos hcr)
  refine ⟨cr / 2, b₀, half_pos hcr, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs m L B hLB hcard E hE hm hpass
  have hLBm : (m = 0 → d.omittedJoint L E = (d.runLaw ∅).map (fun z => z.2.finish z.1) ∧
      d.restoredFine (d.omittedJoint L E) = d.input.map Prod.fst) := by
    intro h0
    have hU : L ∪ B = ∅ := by
      rw [h0, Nat.cast_zero, mul_zero] at hcard
      exact Finset.card_eq_zero.mp (by exact_mod_cast le_antisymm hcard (Nat.cast_nonneg _))
    rw [(Finset.union_eq_empty.mp hU).1, hm h0]
    exact empty_omission hJoint hn hC hc₀ hcPath hR hd hs
  obtain ⟨K, hK1, hKle, hK⟩ := exists_index_bound hd
  have hsplit := omittedJoint_le_reserved hd hLB (δ := Real.exp (-cr * d.b * m)) hpass
  obtain ⟨hint, hfine⟩ :=
    forced_bounds hForced hn hC hc₀ hcPath hR hd hs hK (L ∪ B) hE
  have harith : Real.exp (-cr * d.b * m) * (K : ℝ) ^ (L ∪ B).card ≤
      Real.exp (-(cr / 2) * d.b * m) := by
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1'
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1'
    have h1 : Com * Real.log K ≤ cr / 2 * d.b :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hK0 hKle) hCom.le).trans (hlarge _ hb)
    have h2 : ((L ∪ B).card : ℝ) * Real.log K ≤ cr / 2 * d.b * m := by
      calc _ ≤ Com * m * Real.log K := mul_le_mul_of_nonneg_right hcard hlogK
        _ = Com * Real.log K * m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have h3 : (K : ℝ) ^ (L ∪ B).card = Real.exp ((L ∪ B).card * Real.log K) := by
      rw [Real.exp_nat_mul, Real.exp_log hK0]
    rw [h3, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hconst : ENNReal.ofReal (Real.exp (-cr * d.b * m)) * (K : ℝ≥0∞) ^ (L ∪ B).card ≤
      ENNReal.ofReal (Real.exp (-(cr / 2) * d.b * m)) := by
    rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal harith
  refine ⟨fun G hG => ?_, ?_, hLBm⟩
  · exact ((bounds_of_le_smul hd hsplit (μ := d.input.map Prod.fst)).1 (hint G hG)).trans
      (mul_le_mul_left hconst _)
  · refine ((bounds_of_le_smul hd hsplit (G := fun _ => 0) (S := 0)).2 hfine).trans ?_
    refine Measure.le_iff.mpr fun A _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hconst _

end SigmaModel.HistorySiteOmission
