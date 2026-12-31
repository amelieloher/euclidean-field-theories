module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S10.Calculus.Tests
public import Phi44Eps.Proofs.S9.LinearLoss.Contract
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S9.LinearLoss.JetValues
import Phi44Eps.Proofs.S9.LinearLoss.Localise
import Phi44Eps.Proofs.S9.LinearLoss.Spread
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The derivatives at zero source along smooth functions

Paper `paper/phi44eps.tex`, lines 5209–5225. If the derivatives of `φ_i` of order at most two are at most `w_i(b)` in the unit ball around `b`, then a partition of unity writes `φ_i` as an integral of unit tests with the weight `w_i`, and `∂^ℓT(0)[φ_1^R,…,φ_ℓ^R]` is at
most the integral of `∏ w_i(b_i)` against the integrand of the norm (`exists_smear`). For `φ_1` in the unit ball and `φ_2` of quadratic growth the integral is at most a multiple of the norm (`exists_moment`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open LinearLoss KernelNorm

variable {l : ℕ}

private theorem amp_zero (b : Fin l → Space) : amp (0 : Space → ℝ) b = 1 := by
  have h0 (a : Space) : c2Amplitude (0 : Space → ℝ) a = 0 := by
    have h1 (k : ℕ) (i : Fin k → Fin 3) (z : Space) : coordDeriv i (0 : Space → ℝ) z = 0 := by
      have : (0 : Space → ℝ) = fun _ => 0 := rfl
      simp [coordDeriv, this]
    simp [c2Amplitude, h1]
  simp [amp, maxAmp, h0]

/-- A weight for one direction. -/
structure IsWeight (w : Space → ℝ) (φ : Space → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 φ
  compact : HasCompactSupport φ
  measurable : Measurable w
  jet : ∀ b z, ‖z - b‖ ≤ 1 → HasJet (w b) φ z
  decay : ∃ A c : ℝ, 0 < c ∧ ∀ b, |w b| ≤ A * Real.exp (-(c * ‖b‖))

theorem IsWeight.nonneg {w φ : Space → ℝ} (h : IsWeight w φ) (b : Space) : 0 ≤ w b := (h.jet b b (by simp)).nonneg

theorem exists_smear : ∃ P : ℝ, 0 < P ∧ ∀ {ε R : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → 1 ≤ R → ∀ {l : ℕ}, 1 ≤ l → ∀ {T : SourceJet}, IsSourceJet T → jetNorm ε R T l < ⊤ → ∀ {w φ : Fin l → Space → ℝ}, (∀ i, IsWeight (w i) (φ i)) →
    ENNReal.ofReal |T l 0 fun i => unitSource ε R (φ i)| ≤ ENNReal.ofReal (P ^ l) * ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal (w i (b i))) * formSup (jetForm ε R T l) b := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  have hP := hψ.pos
  refine ⟨4 * P, by positivity, fun {ε R} hε hR {l} hl {T} hT hfin {w φ} hw => ?_⟩
  have hR0 := one_pos.trans_le hR
  choose q hq1 hq2 hq3 using fun i => exists_tests hψ (hw i).contDiff (hw i).measurable (hw i).jet
  have hfam : IsFamily (fun i b => 4 * w i b * P) q := by
    refine ⟨?_, fun i => ((hw i).measurable.const_mul 4).mul_const P, hq1, hq2⟩
    choose A c hc hA using fun i => (hw i).decay
    have hl0 : (univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, mem_univ _⟩
    refine ⟨∑ i, 4 * |A i| * P, univ.inf' hl0 c, (lt_inf'_iff hl0).2 fun i _ => hc i, fun i b => ?_⟩
    have h1 : 4 * |A i| * P ≤ ∑ i, 4 * |A i| * P := single_le_sum (f := fun i => 4 * |A i| * P) (fun _ _ => by positivity) (mem_univ i)
    have h2 : Real.exp (-(c i * ‖b‖)) ≤ Real.exp (-(univ.inf' hl0 c * ‖b‖)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (inf'_le c (mem_univ i)) (norm_nonneg b)))
    calc |4 * w i b * P| = 4 * |w i b| * P := by rw [abs_mul, abs_mul, abs_of_pos hP]; norm_num
      _ ≤ 4 * (|A i| * Real.exp (-(c i * ‖b‖))) * P := by
        have := (hA i b).trans (mul_le_mul_of_nonneg_right (le_abs_self (A i)) (Real.exp_pos _).le)
        gcongr
      _ = 4 * |A i| * P * Real.exp (-(c i * ‖b‖)) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (sum_nonneg fun _ _ => by positivity)
  have h1 := jetSeries_bounded hε hR hl (fun h hh => hT.linear l hl h hh) hfin 0 ⟨contDiff_const, 0, fun k _ i z => by simp [coordDeriv, show (0 : Space → ℝ) = fun _ => 0 from rfl]⟩ _ _ hfam
  have e1 : unitSource ε R 0 = 0 := funext fun x => mul_zero _
  have e2 : latticeDirection ε R (fun i b => 4 * w i b * P) q = fun i => unitSource ε R (φ i) := by
    funext i x
    exact (congrFun (hq3 i ε R) (siteToSpace x)).symm
  rw [e1, e2, (Transfer.jetSeries_eq_of_linear (hT.linear l hl 0 isSource_zero) fun i => Transfer.finite_unitSource hR0 (hw i).compact).2] at h1
  refine h1.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ?_
  have h2 : ∏ i, ENNReal.ofReal |4 * w i (b i) * P| = ENNReal.ofReal ((4 * P) ^ l) * ∏ i, ENNReal.ofReal (w i (b i)) := by
    have h3 (i : Fin l) : ENNReal.ofReal |4 * w i (b i) * P| = ENNReal.ofReal (4 * P) * ENNReal.ofReal (w i (b i)) := by
      rw [← ENNReal.ofReal_mul (by positivity), abs_of_nonneg (by have := (hw i).nonneg (b i); positivity)]
      congr 1
      ring
    simp only [h3]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  rw [amp_zero, mul_one, h2, mul_assoc]

/-! ### Weights in a ball and of quadratic growth -/

/-- The bound for the function in the unit ball. -/
@[expose] noncomputable def ballWeight (A : ℝ) (b : Space) : ℝ := if ‖b‖ ≤ 2 then A else 0

/-- The bound for the function of quadratic growth, in a ball. -/
@[expose] noncomputable def growthWeight (A N : ℝ) (b : Space) : ℝ := if ‖b‖ ≤ N then A * (4 * (1 + ‖b‖) ^ 2) else 0

private theorem decay_of_ball {w : Space → ℝ} {M E : ℝ} (hE : 0 ≤ E) (h0 : ∀ b, M < ‖b‖ → w b = 0) (h1 : ∀ b, |w b| ≤ E) : ∃ A c : ℝ, 0 < c ∧ ∀ b, |w b| ≤ A * Real.exp (-(c * ‖b‖)) :=
  ⟨_, 1, one_pos, exp_bound_of_ball hE h0 h1⟩

private theorem jet_zero_of_far {φ : Space → ℝ} {N : ℝ} (h : ∀ z, N < ‖z‖ → φ z = 0) {z : Space} (hz : N < ‖z‖) : HasJet 0 φ z := by
  refine .of_eventually_zero ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy using h y hy

theorem isWeight_ball {φ : Space → ℝ} {A : ℝ} (hA : 0 ≤ A) (hφ : ContDiff ℝ 2 φ) (h0 : ∀ z, 1 < ‖z‖ → φ z = 0) (hj : ∀ z, HasJet A φ z) : IsWeight (ballWeight A) φ := by
  refine ⟨hφ, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz => ?_, Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const, fun b z hz => ?_, decay_of_ball (M := 2) hA (fun b hb => ite_eq_right (not_le.2 hb)) fun b => ?_⟩
  · by_contra h
    exact hz (h0 z (by simpa using h))
  · unfold ballWeight
    split_ifs with h
    · exact hj z
    · refine jet_zero_of_far h0 ?_
      have := norm_sub_norm_le b z
      rw [norm_sub_rev] at this
      linarith
  · unfold ballWeight
    split_ifs
    · rw [abs_of_nonneg hA]
    · simpa using hA

theorem isWeight_growth {φ : Space → ℝ} {A N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N) (hφ : ContDiff ℝ 2 φ) (h0 : ∀ z, N < ‖z‖ → φ z = 0) (hj : ∀ z, HasJet (A * (1 + ‖z‖) ^ 2) φ z) : IsWeight (growthWeight A (N + 1)) φ := by
  refine ⟨hφ, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 N) fun z hz => ?_, Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const, fun b z hz => ?_,
    decay_of_ball (M := N + 1) (E := A * (4 * (2 + N) ^ 2)) (by positivity) (fun b hb => ite_eq_right (not_le.2 hb)) fun b => ?_⟩
  · by_contra h
    exact hz (h0 z (by simpa using h))
  · unfold growthWeight
    have h1 := norm_sub_norm_le z b
    have h2 := norm_sub_norm_le b z
    rw [norm_sub_rev] at h2
    split_ifs with h
    · refine (hj z).mono (mul_le_mul_of_nonneg_left ?_ hA)
      calc (1 + ‖z‖) ^ 2 ≤ (2 * (1 + ‖b‖)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg b]) 2
        _ = _ := by ring
    · exact jet_zero_of_far h0 (by linarith)
  · unfold growthWeight
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)) hA
    · rw [abs_zero]
      positivity

/-- **The moment of the norm.** -/
theorem exists_moment : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℕ} (i j : Fin l) {A₁ A₂ N : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ → ∀ {F : (Fin l → Space) → ℝ≥0∞}, Measurable F → Invariant F →
    ∫⁻ b, ENNReal.ofReal (ballWeight A₁ (b i)) * ENNReal.ofReal (growthWeight A₂ N (b j)) * F b ≤ ENNReal.ofReal (C * (A₁ * A₂)) * mass F := by
  have hvol : volume (Metric.closedBall (0 : Space) 2) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨V, hV⟩ : ∃ V, V = (volume (Metric.closedBall (0 : Space) 2)).toReal := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  refine ⟨36 * V + 1, by positivity, fun {l} i j {A₁ A₂ N} hA₁ hA₂ {F} hF hi => ?_⟩
  have hF' : Measurable fun b => weight b * F b := measurable_weight.mul hF
  let η : Space → ℝ≥0∞ := (Metric.closedBall (0 : Space) 2).indicator fun _ => ENNReal.ofReal (36 * (A₁ * A₂))
  have hη : Measurable η := measurable_const.indicator measurableSet_closedBall
  have h1 (b : Fin l → Space) : ENNReal.ofReal (ballWeight A₁ (b i)) * ENNReal.ofReal (growthWeight A₂ N (b j)) * F b ≤ η (b i) * (weight b * F b) := by
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    by_cases h : ‖b i‖ ≤ 2
    swap
    · rw [ballWeight, ite_eq_right h, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    have hm : b i ∈ Metric.closedBall (0 : Space) 2 := by simpa using h
    have hη1 : η (b i) = ENNReal.ofReal (36 * (A₁ * A₂)) := Set.indicator_of_mem hm _
    rw [ballWeight, ite_eq_left h, hη1, weight_eq, ← ENNReal.ofReal_mul hA₁, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd := configDiam_nonneg b
    have h2 : growthWeight A₂ N (b j) ≤ A₂ * (4 * (1 + ‖b j‖) ^ 2) := by
      unfold growthWeight
      split_ifs
      · exact le_rfl
      · positivity
    have h3 : ‖b j‖ ≤ 2 + configDiam b := by
      have h4 : ‖b j - b i‖ ≤ configDiam b := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (Set.finite_range b).isBounded (Set.mem_range_self j) (Set.mem_range_self i)
      have := norm_sub_norm_le (b j) (b i)
      linarith
    have h5 : (1 + ‖b j‖) ^ 2 ≤ 9 * (1 + configDiam b) ^ 400 := by
      calc _ ≤ (3 * (1 + configDiam b)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 9 * (1 + configDiam b) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by norm_num)
    generalize (1 + configDiam b) ^ 400 = D at h5 ⊢
    calc A₁ * growthWeight A₂ N (b j) ≤ A₁ * (A₂ * (4 * (9 * D))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hA₁
          gcongr
      _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  refine (lintegral_pin i hη hF' (weight_invariant.mul hi)).trans_le ?_
  have h2 : ∫⁻ x, η x ≤ ENNReal.ofReal ((36 * V + 1) * (A₁ * A₂)) := by
    have h := mul_nonneg hA₁ hA₂
    have h3 : ∫⁻ x, η x = ENNReal.ofReal (36 * (A₁ * A₂)) * ENNReal.ofReal V := by
      rw [hV, ENNReal.ofReal_toReal hvol]
      exact (lintegral_indicator measurableSet_closedBall _).trans (setLIntegral_const _ _)
    rw [h3, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 36 * (A₁ * A₂) * V = 36 * V * (A₁ * A₂) := by ring
      _ ≤ (36 * V + 1) * (A₁ * A₂) := mul_le_mul_of_nonneg_right (by linarith only) h
  exact mul_le_mul_left h2 _

end Phi44Eps.Proofs.SourceFlow
