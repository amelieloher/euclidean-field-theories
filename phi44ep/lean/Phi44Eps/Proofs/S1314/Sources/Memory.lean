module

public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.Sources.Bootstrap
import Phi44Eps.Proofs.S1314.Sources.Contraction
import Phi44Eps.Proofs.S1314.Sources.Damped
import Phi44Eps.Proofs.S1314.Sources.Energy
import Phi44Eps.Proofs.S1314.Sources.Insertion
import Phi44Eps.Proofs.S1314.Sources.Rates
import Phi44Eps.Proofs.S1314.Sources.WaveFlow
import Phi44Eps.Proofs.S1314.Sources.Weights
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S1314.Sources.ZeroSource
import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 14.3, Loss of memory

Paper `paper/phi44eps.tex`, lines 5198–5265. `(r/R)^α (T_R - ϑ_R E_{R,h}[𝓑_r])` solves the linear equation with loss `α` and the forcing term `-(r/R)^α (R ∂_R ϑ_R) E_{R,h}[𝓑_r]`. The weight `(R/r)^α/θ_{r,R}` gives the bounds of Theorem 9.10 for
`U_R = T_R/θ_{r,R} - ϑ_R F_{r,R}`, and with the contraction at zero source (`exists_zero_contraction`) the bootstrap `Boot.close` applies.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace SourceFlow

open Transfer

variable {η c₀ C₀ CF C ε : ℝ} {Cl cl : ℕ → ℝ} {g : ℝ≥0∞} {lam r R₁ R : ℝ} {T : ℝ → SourceJet}

private theorem formNormZero_mul (c : ℝ) (J : SourceJet) (l : ℕ) : formNormZero (jetForm ε R (fun l h q => c * J l h q) l) = ENNReal.ofReal |c| * formNormZero (jetForm ε R J l) := by
  simp only [formNormZero, ENNReal.mul_iSup]
  refine iSup_congr fun a => iSup_congr fun q => iSup_congr fun _ => ?_
  rw [jetForm, jetForm, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

private theorem weight_mul_damped (H : RateData η c₀ C₀ ε g lam r R) :
    (fun l h q => ratio ε g lam r R * damped ε r (memTheta ε g lam r T) T (fun R => insertionJet ε g lam R r) R l h q) = diffJet ε g lam r T R := by
  rw [diffJet_eq]
  funext l h q
  rw [damped, ← mul_assoc, H.mul_ratio]

private theorem weight_mul_forcing (H : RateData η c₀ C₀ ε g lam r R) :
    (fun l h q => ratio ε g lam r R * dampedForcing ε r (memRate ε g lam r T) (fun R => insertionJet ε g lam R r) R l h q) = fun l h q => -memRate ε g lam r T R * responseJet ε g lam R r l h q := by
  rw [responseJet_eq]
  funext l h q
  rw [dampedForcing, ← H.mul_ratio]
  ring

/-- `[U_R]_n ≤ θ⁻¹ ([T_R]_n + |ϑ_R| [E_{R,h}[𝓑_r]]_n)`. -/
private theorem norm_diff_le (H : MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T) (hR : R ∈ Set.Ico r R₁) {n : ℕ} (hn : 1 ≤ n) :
    jetNorm ε R (diffJet ε g lam r T R) n ≤ ENNReal.ofReal (response ε g lam R r)⁻¹ * jetNorm ε R (T R) n + ENNReal.ofReal |memTheta ε g lam r T R| * jetNorm ε R (responseJet ε g lam R r) n := by
  have h1 := jetNorm_combo_le (ε := ε) (I := insertionJet ε g lam R r) (H.one_le.trans hR.1) (H.sol.jet R hR) hn (response ε g lam R r)⁻¹ (memTheta ε g lam r T R)
  rw [← diffJet_eq, abs_of_pos (inv_pos.2 (H.rates R hR).response_pos)] at h1
  refine h1.trans_eq ?_
  rw [responseJet_eq, GrowthRate.jetNorm_mul, abs_of_pos (inv_pos.2 (H.rates R hR).response_pos), mul_add, mul_left_comm]

/-- The norms of `U_R` are bounded on compact intervals. -/
private theorem exists_norm_bound (H : MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T) {R₂ : ℝ} (hrR : r ≤ R₂) (hR₂ : R₂ < R₁) {n : ℕ} (hn : 1 ≤ n) : ∃ M : ℝ, 0 ≤ M ∧ ∀ S ∈ Set.Icc r R₂, jetNorm ε S (diffJet ε g lam r T S) n ≤ ENNReal.ofReal M := by
  have hr0 : 0 < r := one_pos.trans_le H.one_le
  have hrr : r ∈ Set.Ico r R₁ := ⟨le_rfl, hrR.trans_lt hR₂⟩
  have hη : 0 ≤ η := (H.rates r hrr).coupling_pos.le.trans (H.rates r hrr).coupling_le
  obtain ⟨M, hM, h1⟩ := H.sol.norm_bdd n hn R₂ hR₂
  obtain ⟨M', hM', h2⟩ := H.ins.norm_bdd n hn R₂ hR₂
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (H.continuousOn_memTheta.mono fun R hR => ⟨hR.1, hR.2.trans_lt hR₂⟩ : ContinuousOn (memTheta ε g lam r T) (Set.Icc r R₂))
  set W : ℝ := (R₂ / r) ^ (2 * η) * ratio ε g lam r r
  set N : ℝ≥0∞ := ENNReal.ofReal W * (M + ENNReal.ofReal D * M')
  have hN : N ≠ ⊤ := by finiteness
  refine ⟨N.toReal, ENNReal.toReal_nonneg, fun S hS => ?_⟩
  rw [ENNReal.ofReal_toReal hN]
  have hS' : S ∈ Set.Ico r R₁ := ⟨hS.1, hS.2.trans_lt hR₂⟩
  have hS0 := H.pos hS'
  have h3 : (response ε g lam S r)⁻¹ ≤ W := by
    rw [← (H.rates S hS').mul_ratio]
    have a1 := (H.rates S hS').ratio_pos
    have a2 : (r / S) ^ alphaExp ε ≤ 1 := Real.rpow_le_one (div_pos hr0 hS0).le ((div_le_one hS0).2 hS.1) (by unfold alphaExp; linarith [H.range.1])
    refine (mul_le_of_le_one_right a1.le a2).trans ((ratio_growth H.rates le_rfl hS.1 hS'.2 le_rfl hη).1.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (H.rates r hrr).ratio_pos.le
    exact Real.rpow_le_rpow (div_pos hS0 hr0).le (div_le_div_of_nonneg_right hS.2 hr0.le) (by positivity)
  have h4 := jetNorm_combo_le (ε := ε) (I := insertionJet ε g lam S r) (H.one_le.trans hS.1) (H.sol.jet S hS') hn (response ε g lam S r)⁻¹ (memTheta ε g lam r T S)
  rw [← diffJet_eq, abs_of_pos (inv_pos.2 (H.rates S hS').response_pos)] at h4
  exact h4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) (add_le_add (h1 S hS) (mul_le_mul' (ENNReal.ofReal_le_ofReal (hD S hS)) (h2 S hS))))

end SourceFlow

open SourceFlow Transfer

/-- **Lemma 14.3, Loss of memory.** -/
theorem lossOfMemory_of (h : Phi44Eps.LinearEquation.partLoss.Stmt) : Phi44Eps.LossOfMemory.Stmt := by
  filter_upwards [h, exists_rates, exists_lawBounds, responseAtSources_of h] with Cw ⟨c, hc, Cp, k1⟩ ⟨c₀, hc₀, C₀, k2⟩ ⟨C, Cl, cl, k4⟩ ⟨CF, k5⟩
  obtain ⟨C₁, hC₁, η₀, hη₀, k6⟩ := exists_zero_contraction hc₀ C₀ CF
  obtain ⟨Θ, hΘ, k7⟩ := exists_start_theta hc₀
  obtain ⟨b, hb⟩ : ∃ b, b = min c 1 / 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb]; linarith [min_le_right c 1]
  obtain ⟨P, hP⟩ : ∃ P, P = |Cp| := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact abs_nonneg _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C₁ * |CF| := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = 1 / c₀ + Θ * |CF| := ⟨_, rfl⟩
  have hA₀0 : 0 < A₀ := by rw [hA₀]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = P * ((C₁ + 4 * C₂) * (P * (3 + C₂))) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * (P * (4 * A₀) + P * (C₁ * A₀) + P * ((C₁ + 4 * C₂) * (P * A₀))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P * A₀ + P * ((3 + C₂) * X) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  set η : ℝ := min (min 1 (b / 2)) (min η₀ (1 / (2 * (L + 1)))) with hη
  have hη0 : 0 < η := by positivity
  have η1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have η2 : η ≤ b / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have η3 : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have η4 : L * η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hc₃ : 0 ≤ C₁ * Y / b := by positivity
  refine ⟨b, X + Θ + C₁ * Y / b, hb0, ((((k1.and (k2 η hη0)).and k4).and k5).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 2)).mono ?_⟩
  rintro K - ⟨⟨⟨⟨⟨ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩, -, ε₄, hε₄, k4⟩, ε₅, hε₅, k5⟩, -, -, hR2⟩
  refine ⟨min (min ε₁ ε₂) (min ε₄ ε₅), by positivity, fun ε h0 hε g lam hgb r R₁ hr hrR hw T hT hstart ϑ hϑ => ?_⟩
  have e1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e4 : ε < ε₄ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : ε < ε₅ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain rfl : ϑ = memTheta ε g lam r T := funext hϑ
  have hr2 : 2 ≤ r := hR2.trans hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hε5, k4⟩ := k4 ε h0.le e4
  have hlaw := (k4 g lam hgb (Set.Ico K.Rstar R₁) hw (fun t ht s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩) fun t ht => ht.1).subset (J := Set.Ico r R₁) fun t ht => ⟨hr.trans ht.1, ht.2⟩
  obtain ⟨hθr, hrates⟩ := k2 ε h0.le e2 g lam hgb r R₁ hr hrR hw
  have k5 (R : ℝ) (hR : R ∈ Set.Ico r R₁) := k5 ε h0 e5 g lam hgb r R R₁ hr hR.1 hR.2 hw
  have H : MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T := by
    refine ⟨hε5, hr2, hlaw, hrates, hT, fun R hR j hj hj' => (k5 R hR).1 j ⟨hj, hj'⟩, fun R hR j hj hj' => ?_⟩
    refine le_trans ?_ (k5 R hR).2
    obtain rfl | rfl : j = 3 ∨ j = 4 := by omega
    exacts [le_add_of_nonneg_right zero_le, le_add_of_nonneg_left zero_le]
  obtain ⟨q1, q2⟩ := k6 η3 H
  have hrr : r ∈ Set.Ico r R₁ := ⟨le_rfl, hrR⟩
  have hϑr : |memTheta ε g lam r T r| ≤ Θ := k7 H hrR hθr.1 (hstart 2 ⟨by norm_num, by norm_num⟩)
  have mem {R : ℝ} (h1 : r ≤ R) (h2 : ENNReal.ofReal R < ENNReal.ofReal R₁) : R ∈ Set.Ico r R₁ := ⟨h1, lt_of_not_ge fun h => absurd h2 (not_lt.2 (ENNReal.ofReal_le_ofReal h))⟩
  have hR₁0 : 0 < R₁ := hr0.trans hrR
  -- the norms at the first length
  have N0 {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) (h1 : jetNorm ε r (T r) j ≤ ENNReal.ofReal t) (h2 : jetNorm ε r (responseJet ε g lam r r) j ≤ ENNReal.ofReal (|CF| * t)) : jetNorm ε r (diffJet ε g lam r T r) j ≤ ENNReal.ofReal (A₀ * t) := by
    refine (norm_diff_le H hrr hj).trans ((add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (?_ : _ ≤ 1 / c₀)) h1) (mul_le_mul' (ENNReal.ofReal_le_ofReal hϑr) h2)).trans_eq ?_)
    · rw [one_div]
      exact inv_anti₀ hc₀ hθr.1
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hΘ, ← ENNReal.ofReal_add (by positivity) (by positivity), hA₀]
      congr 1
      ring
  -- the bounds of Theorem 9.10
  have hsit : IsOneLawSituation K ε g lam r (ENNReal.ofReal R₁) := ⟨hgb, hr, fun S hS => hw S ⟨hS.1, lt_of_not_ge fun h => absurd hS.2 (not_lt.2 (ENNReal.ofReal_le_ofReal h))⟩⟩
  have hsol := isLossSolution_damped hε5 hr1 hlaw hT H.ins (ϑ := memTheta ε g lam r T) (ϑ₁ := memRate ε g lam r T) H.continuousOn_memTheta (fun R hR => H.hasDerivAt_memTheta hR) fun R₂ hR₂ => by
    by_cases hrR₂ : r ≤ R₂
    · obtain ⟨M, hM, h1⟩ := exists_norm_bound H hrR₂ hR₂ (n := 4) (by norm_num)
      exact ⟨C₁ * M, fun R hR => q1 R ⟨hR.1, hR.2.trans_lt hR₂⟩ M hM (h1 R hR)⟩
    · exact ⟨0, fun R hR => absurd (hR.1.trans hR.2) hrR₂⟩
  have B0 := bounds_exponent (bounds_mono (k1 ε h0.le e1 g lam r _ hsit _ _ _ hsol) hr0 (le_abs_self Cp)) hr0 (abs_nonneg _) (min_le_left c 1)
  have B1 := B0.weighted hr0 (abs_nonneg _) (w := ratio ε g lam r) fun r' R h1 h2 h3 => (ratio_growth H.rates h1 h2 (mem (h1.trans h2) h3).2 (by rw [← hb]; linarith) hη0.le).1
  rw [← hb, ← hP] at B1
  have B2 := bounds_congr (a' := fun l R => jetNorm ε R (diffJet ε g lam r T R) l) (z' := fun l R => formNormZero (jetForm ε R (diffJet ε g lam r T R) l)) (s' := fun l R => ENNReal.ofReal |memRate ε g lam r T R| * jetNorm ε R (responseJet ε g lam R r) l) B1 fun R hR hR' l _ => by
    have RD := H.rates R (mem hR hR')
    have w1 := abs_of_pos RD.ratio_pos
    refine ⟨?_, ?_, ?_⟩
    · rw [← weight_mul_damped RD, GrowthRate.jetNorm_mul, w1]
    · rw [← weight_mul_damped RD, formNormZero_mul, w1]
    · rw [← abs_neg (memRate ε g lam r T R), ← GrowthRate.jetNorm_mul, ← weight_mul_forcing RD, GrowthRate.jetNorm_mul, w1]
  -- the bootstrap
  have hboot {R₂ : ℝ} (hrR₂ : r ≤ R₂) (hR₂ : R₂ < R₁) : Boot r R₂ b P A₀ C₁ C₂ (ENNReal.ofReal R₁) (runningCoupling ε g lam) (fun l R => jetNorm ε R (diffJet ε g lam r T R) l) (fun l R => formNormZero (jetForm ε R (diffJet ε g lam r T R) l))
      fun l R => ENNReal.ofReal |memRate ε g lam r T R| * jetNorm ε R (responseJet ε g lam R r) l := by
    have mem' {S : ℝ} (hS : S ∈ Set.Icc r R₂) : S ∈ Set.Ico r R₁ := ⟨hS.1, hS.2.trans_lt hR₂⟩
    refine ⟨hr0, hP0, hA₀0, hC₁.le, hC₂0, B2, (ENNReal.ofReal_lt_ofReal_iff hR₁0).2 hR₂, fun S hS => ⟨(H.rates S (mem' hS)).coupling_pos.le, (H.rates S (mem' hS)).coupling_le.trans η1⟩, fun j hj => ?_, fun S hS m hm h4 j hj => ?_, fun S hS m hm h4 j hj => ?_,
      fun m hm R hR hm2 hm4 => ?_⟩
    · obtain ⟨hj1, hj4⟩ := mem_Icc.1 hj
      have h1 := N0 hj1 zero_le_one ((hstart j ⟨hj1, hj4⟩).trans_eq ENNReal.ofReal_one.symm) ((H.resp r hrr j hj1 hj4).trans (ENNReal.ofReal_le_ofReal ((le_abs_self CF).trans_eq (mul_one _).symm)))
      rwa [mul_one] at h1
    · obtain ⟨hj1, hj4⟩ := mem_Icc.1 hj
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (q1 S (mem' hS) m hm h4)) ((H.resp S (mem' hS) j hj1 hj4).trans (ENNReal.ofReal_le_ofReal (le_abs_self CF)))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), hC₂]
      congr 1
      ring
    · obtain ⟨hj1, hj4⟩ := mem_Icc.1 hj
      have hg0 := (H.rates S (mem' hS)).coupling_pos.le
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (q1 S (mem' hS) m hm h4)) ((H.resp' S (mem' hS) j hj1 hj4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self CF) hg0)))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), hC₂]
      congr 1
      ring
    · rw [formNormZero_one (H.pos (mem' hR)) (H.even_diff (mem' hR)), zero_add]
      exact q2 b hb1 m hm R (mem' hR) hm2 hm4
  have hclose {R₂ : ℝ} (hrR₂ : r ≤ R₂) (hR₂ : R₂ < R₁) : ∀ S ∈ Set.Icc r R₂, ∑ j ∈ Icc 1 4, jetNorm ε S (diffJet ε g lam r T S) j ≤ ENNReal.ofReal (X * (r / S) ^ b) := by
    choose! M hM0 hM using fun (n : ℕ) (hn : 1 ≤ n) => exists_norm_bound H hrR₂ hR₂ hn
    rw [hX]
    refine (hboot hrR₂ hR₂).close (G := η) (M := ∑ j ∈ Icc 1 4, M j) hrR₂ hb0.le (fun S hS => (H.rates S ⟨hS.1, hS.2.trans_lt hR₂⟩).coupling_le) (by rwa [← hL]) fun S hS => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j hj => hM0 j (mem_Icc.1 hj).1]
    exact sum_le_sum fun j hj => hM j (mem_Icc.1 hj).1 S hS
  -- the change of `ϑ`
  have hchange {R : ℝ} (hR : R ∈ Set.Ico r R₁) {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ S ∈ Set.Icc r R, runningCoupling ε g lam S ≤ G) (hy : ∀ j ∈ Icc 3 4, jetNorm ε r (diffJet ε g lam r T r) j ≤ ENNReal.ofReal (A₀ * G)) :
      |memTheta ε g lam r T R - memTheta ε g lam r T r| ≤ C₁ * Y / b * G := by
    have h1 (S : ℝ) (hS : S ∈ Set.Ioo r R) : |memRate ε g lam r T S| ≤ C₁ * (Y * G) * (r / S) ^ b := by
      have hS' : S ∈ Set.Icc r R := ⟨hS.1.le, hS.2.le⟩
      have hS'' : S ∈ Set.Ico r R₁ := ⟨hS.1.le, hS.2.trans hR.2⟩
      have hw : 0 ≤ (r / S) ^ b := Real.rpow_nonneg (div_pos hr0 (H.pos hS'')).le _
      have h2 := (hboot hR.1 hR.2).gap_step hX0 (by positivity : 0 ≤ A₀ * G) hy hS' (fun t ht => hG t ⟨ht.1, ht.2.trans hS'.2⟩) (hclose hR.1 hR.2) 4 (by simp)
      refine (q1 S hS'' _ (by positivity) h2).trans_eq ?_
      rw [hY]
      ring
    refine (abs_sub_le_of_damp hr0 hR.1 hb0 (H.continuousOn_memTheta.mono fun S hS => ⟨hS.1, hS.2.trans_lt hR.2⟩) (fun S hS => H.hasDerivAt_memTheta ⟨hS.1, hS.2.trans hR.2⟩) h1 (by positivity)).trans_eq ?_
    ring
  refine ⟨fun R hR => ⟨(H.summable_T hR).1, fun j hj => ?_, ?_⟩, fun hsmall R hR G hG => ?_⟩
  · refine (single_le_sum (f := fun j => jetNorm ε R (diffJet ε g lam r T R) j) (fun _ _ => zero_le) (mem_Icc.2 hj)).trans ((hclose hR.1 hR.2 R ⟨hR.1, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (div_pos hr0 (H.pos hR)).le _)
  · have h1 := hchange hR zero_le_one (fun S hS => (H.rates S ⟨hS.1, hS.2.trans_lt hR.2⟩).coupling_le.trans η1) fun j hj => by
      rw [mul_one]
      exact (hboot le_rfl hrR).start j (by simp only [mem_Icc] at hj ⊢; omega)
    rw [mul_one] at h1
    have h2 := abs_sub_abs_le_abs_sub (memTheta ε g lam r T R) (memTheta ε g lam r T r)
    linarith
  · have hgr := hG r ⟨le_rfl, hR.1⟩
    have hg0 := (H.rates r hrr).coupling_pos.le
    have hG0 := hg0.trans hgr
    refine (hchange hR hG0 hG fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hG0)
    obtain ⟨hj1, hj4⟩ := mem_Icc.1 hj
    refine N0 (by omega) hG0 (le_trans ?_ (hsmall.trans (ENNReal.ofReal_le_ofReal hgr))) ((H.resp' r hrr j hj1 hj4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self CF) hgr hg0 (abs_nonneg _))))
    obtain rfl | rfl : j = 3 ∨ j = 4 := by omega
    exacts [le_add_of_nonneg_right zero_le, le_add_of_nonneg_left zero_le]

end Phi44Eps.Proofs
