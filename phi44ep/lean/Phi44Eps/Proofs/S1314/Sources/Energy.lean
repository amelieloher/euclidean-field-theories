module

public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.Sources.Damped
public import Phi44Eps.Proofs.S1314.Sources.Weights
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.Sources.Insertion
import Phi44Eps.Proofs.S1314.Sources.MassResponse
import Phi44Eps.Proofs.S1314.Sources.StartNorm
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proposition 14.2, the response at arbitrary sources

Paper `paper/phi44eps.tex`, lines 5171–5194. `(r/R)^α E_{R,h}[𝓑_r]` solves the linear equation with loss `α` and without forcing term. Its norms at the first length are `exists_start_norm`, its derivatives at zero source are controlled by `χ_R' = θ_{r,R} χ_R`, and the
weights `(R/r)^α/θ_{r,R}` and `(R/r)^α/(θ_{r,R} g_R)` give the two bounds.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace SourceFlow

open Transfer

variable {η c₀ C₀ ε : ℝ} {g : ℝ≥0∞} {lam r R₁ R : ℝ}

/-- `∑_x |∂²E_{R,0}[𝓑_r](0,x)| ≤ θ_{r,R} χ_R`. -/
theorem sum_insertion_two_le (H : RateData η c₀ C₀ ε g lam r R) (F : Finset Site) (hs : Summable fun x : Site => insertionJet ε g lam R r 2 0 ![Pi.single 0 1, Pi.single x 1]) :
    ∑ x ∈ F, |insertionJet ε g lam R r 2 0 ![Pi.single 0 1, Pi.single x 1]| ≤ response ε g lam R r * cutChi ε g lam R := by
  have hr0 := one_pos.trans_le H.one_le
  have hR0 := hr0.trans_le H.le
  have hQ := InsertionResponse.isInsertion_flowKernel H.param hr0
  have hd := InsertionResponse.decays_flowKernel H.param hr0
  have hS := InsertionResponse.insertionSeriesConverge H.param hQ hd hR0 H.chi
  have hn (x : Site) : 0 ≤ insertionJet ε g lam R r 2 0 ![Pi.single 0 1, Pi.single x 1] := by
    rw [insertionJet_eq, pairJet_two_eq H.param hQ hd hR0 H.chi]
    exact (hS.cumulant (Fin 2) _ (by simp) (by simp)).2
  rw [sum_congr rfl fun x _ => abs_of_nonneg (hn x)]
  refine (hs.sum_le_tsum F fun x _ => hn x).trans_eq ?_
  have h1 := jetResponse_insertionJet H.param hr0 hR0 H.chi
  rw [jetResponse, inv_mul_eq_iff_eq_mul₀ H.chi_pos.ne'] at h1
  rw [h1, mul_comm]

/-- The function `F_{r,R}` is a multiple of the damped insertion. -/
private theorem ratio_mul_damped (H : RateData η c₀ C₀ ε g lam r R) (l : ℕ) :
    ENNReal.ofReal (ratio ε g lam r R) * jetNorm ε R (damped ε r (fun _ => 0) (fun R => insertionJet ε g lam R r) (fun R => insertionJet ε g lam R r) R) l = jetNorm ε R (responseJet ε g lam R r) l := by
  rw [← abs_of_pos H.ratio_pos, ← GrowthRate.jetNorm_mul]
  congr 1
  funext l h q
  rw [damped, zero_mul, sub_zero, ← mul_assoc, H.mul_ratio, responseJet, inv_mul_eq_div]

private theorem zero_forcing (l : ℕ) (I : ℝ → SourceJet) : jetNorm ε R (dampedForcing ε r (fun _ => 0) I R) l = 0 := by
  change jetNorm ε R (fun l h q => -((r / R) ^ alphaExp ε * 0) * I R l h q) l = 0
  rw [GrowthRate.jetNorm_mul, mul_zero, neg_zero, abs_zero, ENNReal.ofReal_zero, zero_mul]

/-- The derivatives at zero source. -/
private theorem zero_bound (H : RateData η c₀ C₀ ε g lam r R) (hjet : IsSourceJet (insertionJet ε g lam R r)) (hev : IsEvenJet (insertionJet ε g lam R r)) (hinv : IsInvariantJet (insertionJet ε g lam R r))
    (hs : Summable fun x : Site => insertionJet ε g lam R r 2 0 ![Pi.single 0 1, Pi.single x 1]) :
    ∑ j ∈ Icc 1 2, ENNReal.ofReal (ratio ε g lam r R) * formNormZero (jetForm ε R (damped ε r (fun _ => 0) (fun R => insertionJet ε g lam R r) (fun R => insertionJet ε g lam R r) R) j) ≤ ENNReal.ofReal (27 * C₀) := by
  have hr0 := one_pos.trans_le H.one_le
  have hR0 := hr0.trans_le H.le
  have e : damped ε r (fun _ => 0) (fun R => insertionJet ε g lam R r) (fun R => insertionJet ε g lam R r) R = fun l h q => (r / R) ^ alphaExp ε * insertionJet ε g lam R r l h q := by
    funext l h q
    rw [damped, zero_mul, sub_zero]
  have hw : 0 ≤ (r / R) ^ alphaExp ε := Real.rpow_nonneg (div_pos hr0 hR0).le _
  have hjet' := isSourceJet_combo hjet hjet ((r / R) ^ alphaExp ε) 0
  simp only [zero_mul, sub_zero] at hjet'
  have h1 : formNormZero (jetForm ε R (fun l h q => (r / R) ^ alphaExp ε * insertionJet ε g lam R r l h q) 1) = 0 := formNormZero_one hR0 fun l hl h hh q hq => by
    rw [hev l hl h hh q hq]
    ring
  have h2 := formNormZero_two_le (ε := ε) (H.one_le.trans H.le) hjet' (fun a l hl h hh q hq => congrArg (fun t => (r / R) ^ alphaExp ε * t) (hinv a l hl h hh q hq)) (S := (r / R) ^ alphaExp ε * (response ε g lam R r * cutChi ε g lam R)) fun F => by
    simp only [abs_mul, abs_of_nonneg hw]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_insertion_two_le H F hs) hw
  rw [e, show Icc 1 2 = {1, 2} from rfl, sum_pair (by norm_num), h1, mul_zero, zero_add]
  refine (mul_le_mul' le_rfl h2).trans ?_
  rw [← ENNReal.ofReal_mul H.ratio_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 27 * R ^ (-alphaExp ε) * (ratio ε g lam r R * (r / R) ^ alphaExp ε * response ε g lam R r) * cutChi ε g lam R := by ring
    _ = 27 * (R ^ (-alphaExp ε) * cutChi ε g lam R) := by
        rw [H.mul_ratio, inv_mul_cancel₀ H.response_pos.ne']
        ring
    _ ≤ 27 * (R ^ (-alphaExp ε) * (C₀ * R ^ alphaExp ε)) := by
        have := Real.rpow_nonneg hR0.le (-alphaExp ε)
        have := H.chi_le
        gcongr
    _ = _ := by
        have h3 : R ^ (-alphaExp ε) * R ^ alphaExp ε = 1 := by rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
        rw [mul_left_comm (R ^ (-alphaExp ε)), h3, mul_one]

end SourceFlow

open SourceFlow Transfer

/-- **Proposition 14.2, The response at arbitrary sources.** -/
theorem responseAtSources_of (h : Phi44Eps.LinearEquation.partLoss.Stmt) : Phi44Eps.ResponseAtSources.Stmt := by
  filter_upwards [h, exists_rates, exists_start_norm, exists_lawBounds] with Cw ⟨c, hc, Cp, k1⟩ ⟨c₀, hc₀, C₀, k2⟩ ⟨Cs, hCs, k3⟩ ⟨C, Cl, cl, k4⟩
  set η : ℝ := min 1 (c / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set P : ℝ := |Cp|
  set K₁ : ℝ := P * (4 * (Cs / c₀)) + P * (27 * |C₀|) with hK₁
  set K₂ : ℝ := P * (Cs / c₀) + P * (3 * K₁) with hK₂
  have hP : 0 ≤ P := abs_nonneg _
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₁e : ENNReal.ofReal K₁ = ENNReal.ofReal P * ENNReal.ofReal (4 * (Cs / c₀)) + ENNReal.ofReal P * ENNReal.ofReal (27 * |C₀|) := by
    rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hK₂e : ENNReal.ofReal K₂ = ENNReal.ofReal P * ENNReal.ofReal (Cs / c₀) + ENNReal.ofReal P * ENNReal.ofReal (3 * K₁) := by
    rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨K₁ + 2 * K₂, (((k1.and (k2 η hη0)).and k3).and k4).mono ?_⟩
  rintro K - ⟨⟨⟨⟨ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩, ε₃, hε₃, k3⟩, hR1, ε₄, hε₄, k4⟩
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, fun ε h0 hε g lam hgb r R R₁ hr hrR hRR hw => ?_⟩
  have e1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε < ε₃ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε < ε₄ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrR₁ := hrR.trans_lt hRR
  have hr1 := hR1.trans hr
  have hr0 := one_pos.trans_le hr1
  obtain ⟨hε5, k4⟩ := k4 ε h0.le e4
  have L := (k4 g lam hgb (Set.Ico K.Rstar R₁) hw (fun t ht s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩) fun t ht => ht.1).subset (J := Set.Ico r R₁) fun t ht => ⟨hr.trans ht.1, ht.2⟩
  obtain ⟨hstart, H⟩ := k2 ε h0.le e2 g lam hgb r R₁ hr hrR₁ hw
  have hI := isSourceSolution_insertion hε5 hr1 L
  have mem {R : ℝ} (h1 : r ≤ R) (h2 : ENNReal.ofReal R < ENNReal.ofReal R₁) : R ∈ Set.Ico r R₁ := ⟨h1, lt_of_not_ge fun h => absurd h2 (not_lt.2 (ENNReal.ofReal_le_ofReal h))⟩
  have hsit : IsOneLawSituation K ε g lam r (ENNReal.ofReal R₁) := ⟨hgb, hr, fun S hS => hw S ⟨hS.1, lt_of_not_ge fun h => absurd hS.2 (not_lt.2 (ENNReal.ofReal_le_ofReal h))⟩⟩
  have hsol := isLossSolution_damped hε5 hr1 L hI hI (ϑ := fun _ => 0) (ϑ₁ := fun _ => 0) continuousOn_const (fun R _ => by simpa using hasDerivAt_const R (0 : ℝ)) fun _ _ => ⟨0, fun _ _ => by simp⟩
  have B := bounds_mono (k1 ε h0.le e1 g lam r _ hsit _ _ _ hsol) hr0 (le_abs_self Cp)
  have hκ : 2 * η ≤ c / 2 := by linarith [min_le_right 1 (c / 4)]
  have hR' : ENNReal.ofReal R < ENNReal.ofReal R₁ := (ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrR₁)).2 hRR
  -- the norms at the first length
  have N0 (k : ℕ) (hk : k ≤ 3) : jetNorm ε r (responseJet ε g lam r r) (k + 1) ≤ ENNReal.ofReal (Cs / c₀ * slotCoupling (runningCoupling ε g lam r) k) := by
    have h1 := k3 ε h0.le e3 g lam hgb r hr (fun S hS => hw S ⟨hS.1, hS.2.trans_lt hrR₁⟩) k hk
    have hθ := (H r ⟨le_rfl, hrR₁⟩).response_pos
    have e : responseJet ε g lam r r = fun l h q => (response ε g lam r r)⁻¹ * insertionJet ε g lam r r l h q := by
      funext l h q
      rw [responseJet, inv_mul_eq_div]
    rw [e, GrowthRate.jetNorm_mul, abs_of_pos (inv_pos.2 hθ)]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 hθ).le, ← mul_assoc, inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCs hc₀ hstart.1) (slotCoupling_nonneg (H r ⟨le_rfl, hrR₁⟩).coupling_pos.le _))
  have hg1 {S : ℝ} (hS : S ∈ Set.Ico r R₁) : 0 < runningCoupling ε g lam S ∧ runningCoupling ε g lam S ≤ 1 := ⟨(H S hS).coupling_pos, (H S hS).coupling_le.trans (min_le_left _ _)⟩
  have hrr : r ∈ Set.Ico r R₁ := ⟨le_rfl, hrR₁⟩
  have hsc (k : ℕ) : slotCoupling (runningCoupling ε g lam r) k ≤ 1 := by
    unfold slotCoupling
    split_ifs
    exacts [(hg1 hrr).2, le_rfl]
  have hpw {S : ℝ} (hS : r ≤ S) : (r / S) ^ (c / 2) ≤ 1 := Real.rpow_le_one (div_pos hr0 (hr0.trans_le hS)).le ((div_le_one (hr0.trans_le hS)).2 hS) (by positivity)
  -- all norms are bounded
  have B1 := B.weighted hr0 hP (w := ratio ε g lam r) fun r' R h1 h2 h3 => (ratio_growth H h1 h2 (mem (h1.trans h2) h3).2 hκ hη0.le).1
  have A1 (S : ℝ) (hS : r ≤ S) (hS₁ : S < R₁) : ∑ j ∈ Icc 1 4, jetNorm ε S (responseJet ε g lam S r) j ≤ ENNReal.ofReal K₁ := by
    have h1 := B1.all S hS ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrR₁)).2 hS₁)
    rw [sum_congr rfl fun j _ => ratio_mul_damped (H S ⟨hS, hS₁⟩) j, sum_congr rfl fun j _ => ratio_mul_damped (H r hrr) j] at h1
    refine h1.trans ?_
    rw [hK₁e]
    refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hP (hpw hS))) ?_) (mul_le_mul' le_rfl ?_)
    · refine (sum_le_card_nsmul (Icc 1 4) _ (ENNReal.ofReal (Cs / c₀)) fun j hj => ?_).trans_eq ?_
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hj).1
        exact (N0 k (by linarith [(mem_Icc.1 hj).2])).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (hsc k)))
      · rw [Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
    · refine iSup_weight_le (by positivity) hr0 fun r' hr' => ?_
      have hr'' : r' ∈ Set.Ico r R₁ := ⟨hr'.1, hr'.2.trans_lt hS₁⟩
      simp only [zero_forcing, mul_zero, sum_const_zero, add_zero]
      exact (zero_bound (H r' hr'') (hI.jet r' hr'') (hI.even r' hr'') (hI.invariant r' hr'') (summable_insertion_two (H r' hr'').param hr1 L hr'')).trans (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self C₀]))
  have A1' (S : ℝ) (hS : r ≤ S) (hS₁ : S < R₁) (j : ℕ) (hj : j ∈ Icc 1 4) : jetNorm ε S (responseJet ε g lam S r) j ≤ ENNReal.ofReal K₁ :=
    (single_le_sum (f := fun j => jetNorm ε S (responseJet ε g lam S r) j) (fun _ _ => zero_le) hj).trans (A1 S hS hS₁)
  -- the higher norms are small
  have B2 := B.weighted hr0 hP (w := fun S => ratio ε g lam r S * (runningCoupling ε g lam S)⁻¹) fun r' R h1 h2 h3 => (ratio_growth H h1 h2 (mem (h1.trans h2) h3).2 hκ hη0.le).2
  have hsplit {S : ℝ} (hS : S ∈ Set.Ico r R₁) (x : ℝ≥0∞) : ENNReal.ofReal (ratio ε g lam r S * (runningCoupling ε g lam S)⁻¹) * x = ENNReal.ofReal (runningCoupling ε g lam S)⁻¹ * (ENNReal.ofReal (ratio ε g lam r S) * x) := by
    rw [mul_comm (ratio ε g lam r S), ENNReal.ofReal_mul (inv_pos.2 (hg1 hS).1).le, mul_assoc]
  have hcancel {S : ℝ} (hS : S ∈ Set.Ico r R₁) : ENNReal.ofReal (runningCoupling ε g lam S)⁻¹ * ENNReal.ofReal (runningCoupling ε g lam S) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 (hg1 hS).1).le, inv_mul_cancel₀ (hg1 hS).1.ne', ENNReal.ofReal_one]
  have A2 (l : ℕ) (hl : 2 < l) (hl4 : l ≤ 4) : jetNorm ε R (responseJet ε g lam R r) l ≤ ENNReal.ofReal (runningCoupling ε g lam R * K₂) := by
    have hRm : R ∈ Set.Ico r R₁ := ⟨hrR, hRR⟩
    have h1 := B2.gap R hrR hR' l hl hl4
    rw [hsplit hRm, hsplit hrr, ratio_mul_damped (H R hRm), ratio_mul_damped (H r hrr)] at h1
    have h2 : ENNReal.ofReal (runningCoupling ε g lam R)⁻¹ * jetNorm ε R (responseJet ε g lam R r) l ≤ ENNReal.ofReal K₂ := by
      refine h1.trans ?_
      rw [hK₂e]
      refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hP (hpw hrR))) ?_) (mul_le_mul' le_rfl ?_)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l by omega)
        refine (mul_le_mul' le_rfl (N0 k (by omega))).trans_eq ?_
        rw [show slotCoupling (runningCoupling ε g lam r) k = runningCoupling ε g lam r from ite_eq_left (by omega), mul_comm (Cs / c₀), ENNReal.ofReal_mul (hg1 hrr).1.le, ← mul_assoc, hcancel hrr, one_mul]
      · refine iSup_weight_le (by positivity) hr0 fun r' hr' => ?_
        have hr'' : r' ∈ Set.Ico r R₁ := ⟨hr'.1, hr'.2.trans_lt hRR⟩
        rw [zero_forcing, mul_zero, add_zero]
        refine (sum_le_card_nsmul (Icc 2 l) _ (ENNReal.ofReal K₁) fun j hj => ?_).trans ?_
        · obtain ⟨hj2, hjl⟩ := mem_Icc.1 hj
          have h3 : ENNReal.ofReal (runningCoupling ε g lam r' ^ (j / 2)) ≤ ENNReal.ofReal (runningCoupling ε g lam r') := ENNReal.ofReal_le_ofReal (pow_le_of_le_one (hg1 hr'').1.le (hg1 hr'').2 (by omega))
          rw [hsplit hr'', ratio_mul_damped (H r' hr''), mul_left_comm]
          refine (mul_le_mul' le_rfl (mul_le_mul' h3 (A1' r' hr''.1 hr''.2 (l + 1 - j) (mem_Icc.2 ⟨by omega, by omega⟩)))).trans_eq ?_
          rw [← mul_assoc, hcancel hr'', one_mul]
        · rw [Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          refine mul_le_mul' ?_ le_rfl
          rw [show ENNReal.ofReal 3 = ((3 : ℕ) : ℝ≥0∞) by norm_num]
          exact_mod_cast (by omega : l + 1 - 2 ≤ 3)
    calc _ = ENNReal.ofReal (runningCoupling ε g lam R) * (ENNReal.ofReal (runningCoupling ε g lam R)⁻¹ * jetNorm ε R (responseJet ε g lam R r) l) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (runningCoupling ε g lam R)), hcancel hRm, one_mul]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (hg1 hRm).1.le]
          exact mul_le_mul' le_rfl h2
  have hgR := (hg1 ⟨hrR, hRR⟩).1.le
  refine ⟨fun j hj => (A1' R hrR hRR j (mem_Icc.2 hj)).trans (ENNReal.ofReal_le_ofReal (by linarith)), (add_le_add (A2 3 (by norm_num) (by norm_num)) (A2 4 (by norm_num) le_rfl)).trans ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg hK₁0 hgR
  linarith

end Phi44Eps.Proofs
