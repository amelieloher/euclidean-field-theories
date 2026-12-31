module

public import Phi44Eps.Proofs.S1314.Sources.Contraction
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.Sources.Moments
import Phi44Eps.Proofs.S1314.Sources.Plancherel
import Phi44Eps.Proofs.S1314.Sources.Row
import Phi44Eps.Proofs.S1314.Sources.Tested
import Phi44Eps.Proofs.S1314.Sources.WaveFlow
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The contraction at zero source

Paper `paper/phi44eps.tex`, lines 5207–5245, the bounds of the step "Zero source" of the proof of Lemma 14.3: `|R ∂_R ϑ_R| ≤ C [U_R]_{4,R}`, and the second derivative of `U_R` at zero source is at most `C m (r/R)^b`, if `[U_r]_{2,r} ≤ m` and `[U_S]_{4,S} ≤ m (r/S)^b`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open KernelNorm

variable {η c₀ C₀ CF C : ℝ} {Cl cl : ℕ → ℝ} {ε : ℝ} {g : ℝ≥0∞} {lam r R₁ R : ℝ} {T : ℝ → SourceJet}

namespace MemoryData

variable (H : MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T)
include H

private theorem responseJet_props (hR : R ∈ Set.Ico r R₁) : IsSourceJet (responseJet ε g lam R r) ∧ IsInvariantJet (responseJet ε g lam R r) ∧ ∀ n, 1 ≤ n → jetNorm ε R (responseJet ε g lam R r) n < ⊤ := by
  rw [responseJet_eq]
  refine ⟨?_, fun a l hl h hh q hq => congrArg (fun t => (response ε g lam R r)⁻¹ * t) (H.ins.invariant R hR a l hl h hh q hq), fun n hn => ?_⟩
  · have h1 := isSourceJet_combo (H.ins.jet R hR) (H.ins.jet R hR) (response ε g lam R r)⁻¹ 0
    simpa only [zero_mul, sub_zero] using h1
  · obtain ⟨M, hM, h1⟩ := H.ins.norm_bdd n hn R hR.2
    rw [GrowthRate.jetNorm_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h1 R ⟨hR.1, le_rfl⟩).trans_lt hM)

private theorem continuousOn_quotient (p : Space) : ContinuousOn (fun S => wave (row (diffJet ε g lam r T S)) p / cutChi ε g lam S) (Set.Ico r R₁) := by
  have c1 := continuousOn_wave H.range H.one_le H.law H.sol p
  have c2 := continuousOn_wave H.range H.one_le H.law H.ins p
  have c3 := continuousOn_wave H.range H.one_le H.law H.ins 0
  refine ((c1.sub (H.continuousOn_memTheta.mul c2)).div c3 fun S hS => (H.wave_insertion_pos hS).ne').congr fun S hS => ?_
  rw [H.wave_div hS, mul_div_cancel_left₀ _ (H.rates S hS).chi_pos.ne', ← H.memTheta_eq hS]
  rfl

end MemoryData

/-- The second derivative at zero source along two finite directions. -/
private theorem two_eq_form {J : SourceJet} (hJ : IsSourceJet J) (hi : IsInvariantJet J) {u v : Field} (hu : u.support.Finite) (hv : v.support.Finite) : J 2 0 ![u, v] = ∑' x, u x * ∑' y, v y * row J (y - x) := by
  rw [two_expand hJ hu.toFinset hv.toFinset (fun x hx => by simpa using hx) fun x hx => by simpa using hx, tsum_eq_sum (s := hu.toFinset) fun x hx => by rw [show u x = 0 by simpa using hx, zero_mul]]
  refine sum_congr rfl fun x _ => ?_
  rw [tsum_eq_sum (s := hv.toFinset) fun x hx => by rw [show v x = 0 by simpa using hx, zero_mul], mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [two_shift hi, mul_assoc]
  rfl

private theorem div_chi_le {x B a χ q : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a) (hB : 0 ≤ B) (hq : 0 ≤ q) (hx : |x| ≤ B * a * q) (hχ : c₀ * a ≤ χ) : |x / χ| ≤ B / c₀ * q := by
  have h1 : 0 < c₀ * a := mul_pos hc₀ ha
  rw [abs_div, abs_of_pos (h1.trans_le hχ)]
  calc _ ≤ B * a * q / (c₀ * a) := div_le_div₀ (by positivity) hx h1 hχ
    _ = _ := by field_simp

/-- **The step "Zero source" of Lemma 14.3.** -/
theorem exists_zero_contraction (hc₀ : 0 < c₀) (C₀ CF : ℝ) : ∃ C₁ > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ {η C : ℝ} {Cl cl : ℕ → ℝ} {ε : ℝ} {g : ℝ≥0∞} {lam r R₁ : ℝ} {T : ℝ → SourceJet}, η ≤ η₀ → MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T →
    (∀ R ∈ Set.Ico r R₁, ∀ m : ℝ, 0 ≤ m → jetNorm ε R (diffJet ε g lam r T R) 4 ≤ ENNReal.ofReal m → |memRate ε g lam r T R| ≤ C₁ * m) ∧
    ∀ b : ℝ, b ≤ 1 → ∀ m : ℝ, 0 < m → ∀ R ∈ Set.Ico r R₁, jetNorm ε r (diffJet ε g lam r T r) 2 ≤ ENNReal.ofReal m → (∀ S ∈ Set.Icc r R, jetNorm ε S (diffJet ε g lam r T S) 4 ≤ ENNReal.ofReal (m * (r / S) ^ b)) →
      formNormZero (jetForm ε R (diffJet ε g lam r T R) 2) ≤ ENNReal.ofReal (C₁ * (m * (r / R) ^ b)) := by
  obtain ⟨Ct, hCt, htest⟩ := exists_tested
  obtain ⟨Cw, hCw, hwave⟩ := exists_wave_bounds
  obtain ⟨Cf, hCf, hform⟩ := exists_form_bound
  obtain ⟨B, hB⟩ : ∃ B, B = Cw * Ct := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = |CF| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAF : CF ≤ A := by rw [hA]; exact le_abs_self _
  obtain ⟨K, hK⟩ : ∃ K, K = B / c₀ + B / c₀ * (B / c₀ * A) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * K + B / c₀ + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨B / c₀ + Cf * (|C₀| * D), by positivity, c₀ / (B * A + 1), by positivity, fun {η C Cl cl ε g lam r R₁ T} hη H => ?_⟩
  -- the transforms of a jet with bounded norms
  have w2 {S : ℝ} (hS : S ∈ Set.Ico r R₁) {J : SourceJet} (hJ : IsSourceJet J) (hi : IsInvariantJet J) (hfin : ∀ n, 1 ≤ n → jetNorm ε S J n < ⊤) (hs : Summable (row J)) {m : ℝ} (hm : 0 ≤ m) (h : jetNorm ε S J 2 ≤ ENNReal.ofReal m) (p : Space) :
      |wave (row J) p - wave (row J) 0| ≤ B * S ^ alphaExp ε * (m * growth (S * ‖p‖)) := by
    refine ((hwave (H.pos hS) ((htest H.range (H.two_le.trans hS.1) hJ hi hfin hm).1 h hs)).2 p).trans_eq ?_
    rw [hB, growth]
    ring
  have w4 {S : ℝ} (hS : S ∈ Set.Ico r R₁) {J : SourceJet} (hJ : IsSourceJet J) (hi : IsInvariantJet J) (hfin : ∀ n, 1 ≤ n → jetNorm ε S J n < ⊤) (hs : Summable (row (jetTrace (flowKernel ε S) J))) {m : ℝ} (hm : 0 ≤ m) (h : jetNorm ε S J 4 ≤ ENNReal.ofReal m) :
      |wave (row (jetTrace (flowKernel ε S) J)) 0| ≤ B * S ^ alphaExp ε * m ∧
      ∀ p, |wave (row (jetTrace (flowKernel ε S) J)) p - wave (row (jetTrace (flowKernel ε S) J)) 0| ≤ B * S ^ alphaExp ε * (m * growth (S * ‖p‖)) := by
    have h1 := hwave (H.pos hS) ((htest H.range (H.two_le.trans hS.1) hJ hi hfin hm).2 h hs)
    refine ⟨h1.1.trans_eq (by rw [hB]; ring), fun p => (h1.2 p).trans_eq ?_⟩
    rw [hB, growth]
    ring
  have hα {S : ℝ} (hS : S ∈ Set.Ico r R₁) : 0 < S ^ alphaExp ε := Real.rpow_pos_of_pos (H.pos hS) _
  have hχ {S : ℝ} (hS : S ∈ Set.Ico r R₁) := (H.rates S hS).chi_ge
  have hrate (S : ℝ) (hS : S ∈ Set.Ico r R₁) (m : ℝ) (hm : 0 ≤ m) (h : jetNorm ε S (diffJet ε g lam r T S) 4 ≤ ENNReal.ofReal m) : |memRate ε g lam r T S| ≤ B / c₀ * m := by
    have h1 := div_chi_le hc₀ (hα hS) hB0.le hm (w4 hS (H.jet_diff hS) (H.invariant_diff hS) (fun n hn => H.finite_diff hS hn) (H.summable_U hS).2 hm h).1 (hχ hS)
    rw [memRate, mul_comm (2 : ℝ), ← div_div, abs_div, abs_two]
    linarith [abs_nonneg (wave (row (jetTrace (flowKernel ε S) (diffJet ε g lam r T S))) 0 / cutChi ε g lam S)]
  refine ⟨fun S hS m hm h => (hrate S hS m hm h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm), fun b hb m hm R hR h2 h4 => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le H.one_le
  have hrr : r ∈ Set.Ico r R₁ := ⟨le_rfl, hR.1.trans_lt hR.2⟩
  have hR0 := H.pos hR
  have hpw {S : ℝ} (hS : 0 < S) : 0 < (r / S) ^ b := Real.rpow_pos_of_pos (div_pos hr0 hS) _
  -- the bound of the transform
  have key (p : Space) : |wave (row (diffJet ε g lam r T R)) p| ≤ |C₀| * R ^ alphaExp ε * (D * (m * (r / R) ^ b)) * (1 + R * ‖p‖) ^ 4 := by
    by_cases hp : p = 0
    · rw [hp, H.wave_diffJet_zero hR, abs_zero]
      have := (hpw hR0).le
      have := (hα hR).le
      positivity
    have hy : 0 < ‖p‖ := norm_pos_iff.2 hp
    have h5 := wave_barrier (f := fun S => wave (row (diffJet ε g lam r T S)) p / cutChi ε g lam S)
      (c := fun R => 2 * (kernelWave ε R p * wave (row (logZJet ε g lam R)) p) - 2 * (kernelWave ε R 0 * cutChi ε g lam R) - wave (row (jetTrace (flowKernel ε R) (responseJet ε g lam R r))) 0 / (2 * cutChi ε g lam R))
      (E := fun R => (wave (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) p - wave (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) 0) / (2 * cutChi ε g lam R) -
          memRate ε g lam r T R * ((wave (row (responseJet ε g lam R r)) p - wave (row (responseJet ε g lam R r)) 0) / cutChi ε g lam R))
      (r := r) (R := R) (b := b) (y := ‖p‖) (m := m) (K := K) (K' := B / c₀) hr0 hb hy hm hK0 (by positivity) ((H.continuousOn_quotient p).mono fun S hS => ⟨hS.1, hS.2.trans_lt hR.2⟩)
      (fun S hS => H.hasDerivAt_wave_div ⟨hS.1, hS.2.trans_lt hR.2⟩ p) (fun S hS => ?_) (fun S hS => ?_) ?_ (S := R) ⟨hR.1, le_rfl⟩
    · have h6 : |wave (row (diffJet ε g lam r T R)) p| ≤ cutChi ε g lam R * (D * m * (r / R) ^ b * growth (R * ‖p‖)) := by
        rw [abs_div, abs_of_pos (H.rates R hR).chi_pos, div_le_iff₀ (H.rates R hR).chi_pos, ← hD] at h5
        exact h5.trans_eq (mul_comm _ _)
      have h7 : cutChi ε g lam R ≤ |C₀| * R ^ alphaExp ε := (H.rates R hR).chi_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hα hR).le)
      have h8 : growth (R * ‖p‖) ≤ (1 + R * ‖p‖) ^ 4 := by
        have h9 : (R * ‖p‖) ^ 2 ≤ (1 + R * ‖p‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc _ ≤ (1 + R * ‖p‖) ^ 2 * (1 + R * ‖p‖) ^ 2 := mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
          _ = _ := by ring
      have h9 : 0 ≤ D * m * (r / R) ^ b := by have := (hpw hR0).le; positivity
      calc _ ≤ |C₀| * R ^ alphaExp ε * (D * m * (r / R) ^ b * (1 + R * ‖p‖) ^ 4) :=
            h6.trans (mul_le_mul h7 (mul_le_mul_of_nonneg_left h8 h9) (mul_nonneg h9 (growth_nonneg _)) (mul_nonneg (abs_nonneg _) (hα hR).le))
        _ = _ := by ring
    · -- the coefficient
      have hS' : S ∈ Set.Ico r R₁ := ⟨hS.1.le, hS.2.trans_lt hR.2⟩
      have RD := H.rates S hS'
      obtain ⟨j1, j2, j3⟩ := H.responseJet_props hS'
      have e1 := H.resp' S hS' 4 (by norm_num) le_rfl
      have hgη : 0 ≤ A * η := mul_nonneg hA0 (RD.coupling_pos.le.trans RD.coupling_le)
      have e2 : ENNReal.ofReal (CF * runningCoupling ε g lam S) ≤ ENNReal.ofReal (A * η) := ENNReal.ofReal_le_ofReal (mul_le_mul hAF RD.coupling_le RD.coupling_pos.le hA0)
      have hsum : Summable (row (jetTrace (flowKernel ε S) (responseJet ε g lam S r))) := by
        have e3 : row (jetTrace (flowKernel ε S) (responseJet ε g lam S r)) = fun x => (response ε g lam S r)⁻¹ * row (jetTrace (flowKernel ε S) (insertionJet ε g lam S r)) x := by
          funext x
          rw [responseJet_eq, row, row, jetTrace, jetTrace, ← tsum_mul_left]
          exact tsum_congr fun y => mul_left_comm _ _ _
        rw [e3]
        exact (H.summable_I hS').2.mul_left _
      have h6 := div_chi_le hc₀ (hα hS') hB0.le hgη (w4 hS' j1 j2 j3 hsum hgη (e1.trans e2)).1 (hχ hS')
      have h7 : B / c₀ * (A * η) ≤ 1 := by
        have h8 := (le_div_iff₀ (by positivity : 0 < B * A + 1)).1 hη
        rw [div_mul_eq_mul_div, div_le_one hc₀]
        have : 0 ≤ η := RD.coupling_pos.le.trans RD.coupling_le
        linarith
      have h8 := drift_coeff_le H.range (H.pos hS') ((H.wave_logZ hS').2 p) p
      rw [mul_comm (2 : ℝ) (cutChi ε g lam S), ← div_div]
      linarith [(abs_le.1 h6).1]
    · -- the forcing
      have hS' : S ∈ Set.Ico r R₁ := ⟨hS.1.le, hS.2.trans_lt hR.2⟩
      have hS0 := H.pos hS'
      have hmS : 0 ≤ m * (r / S) ^ b := (mul_pos hm (hpw hS0)).le
      obtain ⟨j1, j2, j3⟩ := H.responseJet_props hS'
      have hG := growth_nonneg (S * ‖p‖)
      have n4 := h4 S ⟨hS.1.le, hS.2⟩
      have a1 := div_chi_le hc₀ (hα hS') hB0.le (mul_nonneg hmS hG) ((w4 hS' (H.jet_diff hS') (H.invariant_diff hS') (fun n hn => H.finite_diff hS' hn) (H.summable_U hS').2 hmS n4).2 p) (hχ hS')
      have a2 := hrate S hS' _ hmS n4
      have hsum : Summable (row (responseJet ε g lam S r)) := by
        rw [responseJet_eq]
        exact (H.summable_I hS').1.mul_left _
      have a3 := div_chi_le hc₀ (hα hS') hB0.le (mul_nonneg hA0 hG) (w2 hS' j1 j2 j3 hsum hA0 ((H.resp S hS' 2 (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal hAF)) p) (hχ hS')
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, mul_comm (2 : ℝ) (cutChi ε g lam S), ← div_div, abs_div _ (2 : ℝ), abs_two]
      have a4 := mul_le_mul a2 a3 (abs_nonneg _) (by positivity)
      have a5 := abs_nonneg ((wave (row (jetTrace (flowKernel ε S) (diffJet ε g lam r T S))) p - wave (row (jetTrace (flowKernel ε S) (diffJet ε g lam r T S))) 0) / cutChi ε g lam S)
      calc _ ≤ B / c₀ * (m * (r / S) ^ b * growth (S * ‖p‖)) + B / c₀ * (m * (r / S) ^ b) * (B / c₀ * (A * growth (S * ‖p‖))) := add_le_add (by linarith) a4
        _ = _ := by rw [hK]; ring
    · -- the first length
      have a1 := w2 hrr (H.jet_diff hrr) (H.invariant_diff hrr) (fun n hn => H.finite_diff hrr hn) (H.summable_U hrr).1 hm.le h2 p
      rw [H.wave_diffJet_zero hrr, sub_zero] at a1
      refine (div_chi_le hc₀ (hα hrr) hB0.le (mul_nonneg hm.le (growth_nonneg _)) a1 (hχ hrr)).trans_eq (mul_assoc _ _ _).symm
  -- the conclusion with Plancherel's formula
  have hR1 : 1 ≤ R := H.one_le.trans hR.1
  have hmR : 0 ≤ m * (r / R) ^ b := (mul_pos hm (hpw hR0)).le
  refine iSup_le fun a => iSup_le fun q => iSup_le fun hq => ENNReal.ofReal_le_ofReal ?_
  have e2 : unitSource ε R 0 = 0 := funext fun x => mul_zero _
  have e3 : (fun i => unitSource ε R (q i)) = ![unitSource ε R (q 0), unitSource ε R (q 1)] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [jetForm, e2, e3, two_eq_form (H.jet_diff hR) (H.invariant_diff hR) (Transfer.finite_unitSource hR0 (unitTest_compact (hq 0))) (Transfer.finite_unitSource hR0 (unitTest_compact (hq 1)))]
  refine (hform hR1 (by have := (hα hR).le; positivity) (H.summable_U hR).1 (row_neg (H.jet_diff hR) (H.invariant_diff hR)) (fun p _ => key p) (hq 0) (hq 1)).trans ?_
  have e4 : R ^ alphaExp ε * R ^ (-alphaExp ε) = 1 := by rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
  calc _ = Cf * (|C₀| * D) * (m * (r / R) ^ b) * (R ^ alphaExp ε * R ^ (-alphaExp ε)) := by ring
    _ = Cf * (|C₀| * D) * (m * (r / R) ^ b) := by rw [e4, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hmR

/-- `|ϑ_r| ≤ C`, if `[T_r]_{2,r} ≤ 1`. -/
theorem exists_start_theta (hc₀ : 0 < c₀) : ∃ Θ : ℝ, 0 ≤ Θ ∧ ∀ {η C₀ CF C : ℝ} {Cl cl : ℕ → ℝ} {ε : ℝ} {g : ℝ≥0∞} {lam r R₁ : ℝ} {T : ℝ → SourceJet}, MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T → r < R₁ → c₀ ≤ response ε g lam r r → jetNorm ε r (T r) 2 ≤ 1 →
    |memTheta ε g lam r T r| ≤ Θ := by
  obtain ⟨Ct, hCt, htest⟩ := exists_tested
  obtain ⟨Cw, hCw, hwave⟩ := exists_wave_bounds
  refine ⟨Cw * Ct / c₀ / c₀, by positivity, fun {η C₀ CF C Cl cl ε g lam r R₁ T} H hrR hθ h => ?_⟩
  have hr : r ∈ Set.Ico r R₁ := ⟨le_rfl, hrR⟩
  have hfin (n : ℕ) (hn : 1 ≤ n) : jetNorm ε r (T r) n < ⊤ := by
    obtain ⟨M, hM, h1⟩ := H.sol.norm_bdd n hn r hrR
    exact (h1 r ⟨le_rfl, le_rfl⟩).trans_lt hM
  have h1 := (hwave (H.pos hr) ((htest H.range H.two_le (H.sol.jet r hr) (H.sol.invariant r hr) hfin zero_le_one).1 (h.trans_eq ENNReal.ofReal_one.symm) (H.summable_T hr).1)).1
  have hα : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos (H.pos hr) _
  have h2 := div_chi_le (B := Cw * Ct) (q := 1) hc₀ hα (by positivity) zero_le_one (h1.trans_eq (by ring)) (H.rates r hr).chi_ge
  rw [H.memTheta_eq hr, H.wave_insertion hr, mul_comm (response ε g lam r r), ← div_div, abs_div _ (response ε g lam r r), abs_of_pos (H.rates r hr).response_pos]
  rw [mul_one] at h2
  exact div_le_div₀ (by positivity) h2 hc₀ hθ

end Phi44Eps.Proofs.SourceFlow
