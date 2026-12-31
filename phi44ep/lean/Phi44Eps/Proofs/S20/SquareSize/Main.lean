module

public import Phi44Eps.Statements.S20.KernelStatements
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S20.Smoothing.Pointwise

/-!
# Size of the square in the gradient of the cubic function

The coupling estimate at paper line 8656 follows by taking the limit in
the late-coupling estimate. The three bounds in e.lower.usize (line 8861)
then use e.lower.psi (line 8711), the pointwise size of the cubic field,
and the identity α - ε = 3 - α.
-/

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

private theorem fixedCoupling_bound_for_square
    (h : FixedPointUniqueness.partFunctional.Stmt) :
    ∃ A ε₀ : ℝ, 0 < A ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 ≤ fixedCoupling ε ∧ fixedCoupling ε ≤ A * ε := by
  obtain ⟨Cw, ⟨hu, _, hm⟩, C, hl⟩ :=
    ((h.and criticalMassFlowCritical).and lateCoupling).exists
  obtain ⟨K, _, ⟨⟨⟨ε₁, hε₁, hu⟩, ε₂, hε₂, hm⟩, ε₃, hε₃, hl⟩, _, _, hK⟩ :=
    (((hu.and hm).and hl).and
      (forStaticConstants_bounds Cw one_pos (G := fun _ => 1)
        (fun _ _ => one_pos) fun _ _ => 1)).exists
  let a : ℝ := 2 * Real.pi ^ 2 / 9
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a + |C|, min (min (min ε₁ ε₂) ε₃) (min 1 (a / (|C| + 1))),
    by positivity, by positivity, ?_⟩
  intro ε hε hsmall
  have ⟨⟨⟨e₁, e₂⟩, e₃⟩, e₄, e₅⟩ :
      ((ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃) ∧ ε < 1 ∧ ε < a / (|C| + 1) := by
    simpa only [lt_min_iff] using hsmall
  obtain ⟨_, hparam, hweak, _, _⟩ := hm ε hε.le e₂ 1 one_pos
  have hR : 0 < lateLength K.Rstar ε 1 := mul_pos (one_pos.trans_le hK) (Real.exp_pos _)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hseq : IsLateSequence K ε (fun _ => 1) (fun _ => criticalMass ε 1)
      (fun _ => ⊤) (fun n => (n : ℝ)) := by
    refine ⟨fun _ => hparam, fun _ => hweak.mono fun R hR => hR.1,
      hN.atTop_div_const hR, ?_⟩
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds
  have hlim := (hu ε hε e₁ _ _ _ _ hseq).2.2.2
  have hlate := (hl ε hε e₃ 1 one_pos).2
  have herror : |fixedCoupling ε - a * ε| ≤ |C| * ε ^ 2 := by
    refine le_of_tendsto ((hlim.sub_const (a * ε)).abs) ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (lateLengthWith 2 K.Rstar ε 1))]
      with n hn
    exact (hlate n hn).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
  have hs : |C| * ε ≤ a := by
    have := (lt_div_iff₀ (show 0 < |C| + 1 by positivity)).1 e₅
    nlinarith only [this, hε]
  have hlow : |C| * ε ^ 2 ≤ a * ε := by
    calc |C| * ε ^ 2 = (|C| * ε) * ε := by ring
      _ ≤ a * ε := mul_le_mul_of_nonneg_right hs hε.le
  have hup : |C| * ε ^ 2 ≤ |C| * ε :=
    mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr e₄.le)]) (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp herror
  constructor <;> linarith only [hlo, hhi, hlow, hup]

/-- e.lower.usize, line 8861. -/
public theorem lowerSquareSize_of (h : FixedPointUniqueness.partFunctional.Stmt) :
    LowerSquareSize.Stmt := by
  obtain ⟨A, ε₀, hA, hε₀, hcoupling⟩ := fixedCoupling_bound_for_square h
  obtain ⟨U, hU, hu⟩ := LowerSmoothing.lowerUSize
  -- Choose all exponents before cΞ; shrink ε afterwards so that Ξ ≥ 2.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (6 * A) (show (1 : ℝ) < 2 by norm_num)
  let S : ℝ := (n : ℝ) + 2
  refine ⟨S + 2 * U, by dsimp [S]; positivity, fun c hc => ?_⟩
  obtain ⟨ε₁, hε₁, hu⟩ := hu c hc
  refine ⟨min (min ε₀ ε₁) (min 1 (2 ^ (-c⁻¹))), by positivity, ?_⟩
  intro B hBc hε hsmall hlast hN t ht
  have ⟨⟨e₀, e₁⟩, e₂, e₃⟩ :
      (B.ε < ε₀ ∧ B.ε < ε₁) ∧ B.ε < 1 ∧ B.ε < 2 ^ (-c⁻¹) := by
    simpa only [lt_min_iff] using hsmall
  have hg : 0 ≤ B.gStar ∧ B.gStar ≤ A * B.ε := hcoupling B.ε hε e₀
  have hα : 0 ≤ B.α ∧ B.α ≤ 2 := by
    unfold LowerBlock.α alphaExp
    constructor <;> linarith
  have hαε : B.α - B.ε = 3 - B.α := by
    unfold LowerBlock.α alphaExp
    ring
  have hΞ : 2 ≤ B.Ξ := by
    have he : ((2 : ℝ) ^ (-c⁻¹)) ^ (-c) = 2 := by
      rw [← Real.rpow_mul zero_le_two, neg_mul_neg, inv_mul_cancel₀ hc.1.ne', Real.rpow_one]
    rw [LowerBlock.Ξ, hBc]
    exact he.symm.le.trans (Real.rpow_le_rpow_of_nonpos hε e₃.le (neg_nonpos.mpr hc.1.le))
  have hΞ0 : 0 < B.Ξ := zero_lt_two.trans_le hΞ
  have hΞ1 : 1 ≤ B.Ξ := one_le_two.trans hΞ
  have hr₀ : 0 < B.r₀ := pos_of_mul_pos_left (one_pos.trans_le hlast) (Real.exp_pos _).le
  have hr : 0 < B.len t := mul_pos hr₀ (Real.exp_pos _)
  have hs : B.σ t = 3 * B.α * B.gStar * B.Ξ ^ B.α * B.len t ^ (3 - B.α) := by
    unfold LowerBlock.σ
    rw [Real.mul_rpow hΞ0.le hr.le, ← hαε, Real.rpow_sub hr, Real.rpow_neg hr.le]
    field_simp [Real.rpow_ne_zero _ hr.ne']
  have hσ0 : 0 ≤ B.σ t := by
    rw [hs]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα.1) hg.1)
      (Real.rpow_nonneg hΞ0.le _)) (Real.rpow_nonneg hr.le _)
  have hnΞ : 6 * A ≤ B.Ξ ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact hn.le.trans (pow_le_pow_left₀ zero_le_two hΞ n)
  have hcoef : 3 * B.α * B.gStar * B.Ξ ^ B.α ≤ B.Ξ ^ S * B.ε := by
    calc 3 * B.α * B.gStar * B.Ξ ^ B.α
        ≤ 6 * (A * B.ε) * B.Ξ ^ (2 : ℝ) := by
          have hγ : 3 * B.α * B.gStar ≤ 6 * (A * B.ε) :=
            mul_le_mul (by linarith only [hα.2]) hg.2 hg.1 (by norm_num)
          exact mul_le_mul hγ (Real.rpow_le_rpow_of_exponent_le hΞ1 hα.2)
            (Real.rpow_nonneg hΞ0.le _) (by positivity)
      _ = (6 * A) * B.Ξ ^ (2 : ℝ) * B.ε := by ring
      _ ≤ B.Ξ ^ (n : ℝ) * B.Ξ ^ (2 : ℝ) * B.ε := by gcongr
      _ = B.Ξ ^ S * B.ε := by dsimp [S]; rw [Real.rpow_add hΞ0]
  have hσ : B.σ t ≤ B.Ξ ^ S * B.ε * B.len t ^ (3 - B.α) := by
    rw [hs]
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _)
  have hσexp : B.Ξ ^ S ≤ B.Ξ ^ (S + 2 * U) :=
    Real.rpow_le_rpow_of_exponent_le hΞ1 (by linarith)
  refine ⟨hσ0, hσ.trans (by gcongr), fun k x => ?_⟩
  have hpoint := hu B hBc hε e₁ hlast hN t ht k x
  have hρ : 0 ≤ B.ρ t k x := by
    unfold LowerBlock.ρ
    exact add_nonneg zero_le_one (amplitudeFrom_nonneg hr fun _ => norm_nonneg _)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hUexp : B.Ξ ^ U ≤ B.Ξ ^ (S + 2 * U) :=
    Real.rpow_le_rpow_of_exponent_le hΞ1 (by linarith)
  refine ⟨hpoint.trans (by gcongr), ?_⟩
  have hsq := sq_le_sq.mpr (hpoint.trans_eq
    (abs_of_nonneg (show 0 ≤ B.Ξ ^ U * B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x by
      positivity)).symm)
  have hpow : (B.len t ^ (-((3 - B.α) / 2))) ^ 2 =
      B.len t ^ (-(3 - B.α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have hΞpow : (B.Ξ ^ U) ^ 2 = B.Ξ ^ (2 * U) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΞ0.le]
    congr 1
    push_cast
    ring
  have hcancel : B.len t ^ (3 - B.α) * B.len t ^ (-(3 - B.α)) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  calc B.σ t * B.u t k x ^ 2
      ≤ (B.Ξ ^ S * B.ε * B.len t ^ (3 - B.α)) *
          (B.Ξ ^ U * B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x) ^ 2 :=
        mul_le_mul hσ hsq (sq_nonneg _) (by positivity)
    _ = B.Ξ ^ (S + 2 * U) * B.ε * B.ρ t k x ^ 2 := by
      rw [mul_pow, mul_pow, hpow, hΞpow]
      calc _ = (B.Ξ ^ S * B.Ξ ^ (2 * U)) * B.ε *
          (B.len t ^ (3 - B.α) * B.len t ^ (-(3 - B.α))) * B.ρ t k x ^ 2 := by ring
        _ = _ := by rw [hcancel, mul_one, ← Real.rpow_add hΞ0]

end Phi44Eps.Proofs
