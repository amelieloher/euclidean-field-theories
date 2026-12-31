module

public import Phi44Eps.Proofs.S19.Chaos.Middle
import Phi44Eps.Proofs.S19.Chaos.Profiles
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S19.Constant.Log
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The integral over two momenta (e.upper.region)

Paper `paper/phi44eps.tex`, lines 8488–8523. `region_le` is (e.upper.region): the factor in front times the integral of `starIntegrand` is at most `γ₂ K + C`. The integrand is dominated almost everywhere by four integrable functions on
`ℝ³ × ℝ³`; only the integrand of e.upper.log on the shell `1/R ≤ P ≤ 1/r` gives a term proportional to `K`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ C : ℝ}

/-- The factor `(8π⁴/9) r^{-2ε}/d_r⁴` in front of (e.upper.region), without `8π⁴/9`. -/
@[expose] noncomputable def frontFactor (B : UpperBlock) : ℝ := B.r ^ (-(2 * B.ε)) / B.d ^ 4

theorem frontFactor_nonneg (hB : BlockFacts C₀ c₀ B) : 0 ≤ frontFactor B := div_nonneg (Real.rpow_nonneg hB.contractive.pos.le _) (pow_nonneg (mass_pos hB).le 4)

private theorem four_alpha (B : UpperBlock) : 4 * B.α = 6 + 2 * B.ε := by
  change 4 * ((3 + B.ε) / 2) = _
  ring

private theorem rpow_four_alpha {t : ℝ} (ht : 0 < t) (B : UpperBlock) : t ^ (4 * B.α) = t ^ 6 * t ^ (2 * B.ε) := by
  rw [four_alpha, Real.rpow_add ht]
  congr 1
  exact_mod_cast Real.rpow_natCast t 6

/-- "The factor in front of the integral is at most `C r⁶`" (line 8497). -/
private theorem frontFactor_le (F : ChaosFacts C₀ c₀ C B) : frontFactor B ≤ C ^ 4 * B.r ^ 6 := by
  have hr := F.block.contractive.pos
  have hd := mass_pos F.block
  have h1 : (1 : ℝ) ≤ (C * (B.d * B.r ^ B.α)) ^ 4 := one_le_pow₀ F.mass_low
  have h2 : 0 < B.r ^ (-(2 * B.ε)) := Real.rpow_pos_of_pos hr _
  have h3 : (B.r ^ B.α) ^ 4 * B.r ^ (-(2 * B.ε)) = B.r ^ 6 := by
    rw [show (B.r ^ B.α) ^ 4 = B.r ^ (4 * B.α) by rw [mul_comm, Real.rpow_mul hr.le]; exact_mod_cast (Real.rpow_natCast (B.r ^ B.α) 4).symm, rpow_four_alpha hr, mul_assoc,
      ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [frontFactor, div_le_iff₀ (by positivity)]
  calc B.r ^ (-(2 * B.ε)) ≤ (C * (B.d * B.r ^ B.α)) ^ 4 * B.r ^ (-(2 * B.ε)) := le_mul_of_one_le_left h2.le h1
    _ = C ^ 4 * ((B.r ^ B.α) ^ 4 * B.r ^ (-(2 * B.ε))) * B.d ^ 4 := by ring
    _ = _ := by rw [h3]

/-! ### The powers of `R/r` -/

private theorem exp_two_le (F : ChaosFacts C₀ c₀ C B) : Real.exp (2 * (B.ε * B.K)) ≤ 3 :=
  (Real.exp_le_exp.2 (by linarith [exp_eps_K_le F])).trans Real.exp_one_lt_three.le

/-- `r⁶ R⁻⁶ ρ⁻⁴ = e^{2εK}` (line 8506). -/
private theorem low_power (hB : BlockFacts C₀ c₀ B) : B.r ^ 6 * (B.R ^ 6)⁻¹ * (B.ρ ^ 4)⁻¹ = Real.exp (2 * (B.ε * B.K)) := by
  have hr := hB.contractive.pos
  rw [ratio_eq hB, rho_exp hB, mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_pos hr 6).ne', ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have := four_alpha B
  push_cast
  linear_combination B.K * this

/-- `r^{-2ε} R^{4α-6} = e^{2εK}` (line 8519). -/
private theorem shell_power (hB : BlockFacts C₀ c₀ B) : B.r ^ (-(2 * B.ε)) * (B.R ^ (4 * B.α) * (B.R ^ 6)⁻¹) = Real.exp (2 * (B.ε * B.K)) := by
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  rw [rpow_four_alpha hR, mul_comm (B.R ^ 6), mul_assoc, mul_inv_cancel₀ (pow_pos hR 6).ne', mul_one, ratio_eq hB, Real.mul_rpow hr.le (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, one_mul, ← Real.exp_mul]
  congr 1
  ring

/-- `ε ≤ e^{-16K}`, hence `εK² ≤ 1` and `εK ≤ ρ` (e.upper.rho). -/
private theorem eps_K (F : ChaosFacts C₀ c₀ C B) : B.ε * B.K ^ 2 ≤ 1 ∧ B.ε * B.K / B.ρ ≤ 1 := by
  have hε := F.block.eps_pos
  have hK := F.one_le_K
  have hK0 : 0 < B.K := by linarith
  have h1 : B.ε ≤ Real.exp (-(16 * B.K)) := by
    have h2 : Real.log (1 / B.ε) = -Real.log B.ε := by rw [one_div, Real.log_inv]
    have h3 : Real.log B.ε ≤ -(16 * B.K) := by linarith [F.K_le]
    exact (Real.log_le_iff_le_exp hε).1 h3
  have h4 : B.K ≤ Real.exp B.K := by linarith [Real.add_one_le_exp B.K]
  constructor
  · calc B.ε * B.K ^ 2 ≤ Real.exp (-(16 * B.K)) * Real.exp B.K ^ 2 := mul_le_mul h1 (pow_le_pow_left₀ hK0.le h4 2) (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(14 * B.K)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  · rw [div_le_one (rho_pos F.block), rho_exp F.block]
    calc B.ε * B.K ≤ Real.exp (-(16 * B.K)) * Real.exp B.K := mul_le_mul h1 h4 hK0.le (Real.exp_pos _).le
      _ = Real.exp (-(15 * B.K)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [(alpha_mem F.block).2])

/-- `(1 + Aθ) e^{2εK} (γ + Dε/2) K ≤ γ K + C` (line 8520). -/
private theorem main_term (F : ChaosFacts C₀ c₀ C B) (hC₀ : 0 < C₀) {A D γ : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hγ : 0 ≤ γ) :
    (1 + A * (C₀ * B.ε / B.ρ)) * Real.exp (2 * (B.ε * B.K)) * ((γ + D * (B.α - 3 / 2)) * B.K) ≤ γ * B.K + (γ + D) * (5 + 3 * A * C₀) := by
  obtain ⟨h1, h2⟩ := eps_K F
  have hε := F.block.eps_pos
  have hε1 := F.eps_le
  have hK := F.one_le_K
  have hεK := exp_eps_K_le F
  have hρ := rho_pos F.block
  have hαe : B.α - 3 / 2 = B.ε / 2 := by
    change (3 + B.ε) / 2 - 3 / 2 = _
    ring
  set E := Real.exp (2 * (B.ε * B.K)) with hE
  have hE3 : E ≤ 3 := exp_two_le F
  have hE0 : 0 < E := Real.exp_pos _
  have hx : 0 ≤ B.ε * B.K := mul_nonneg hε.le (by linarith)
  have hE1 : E ≤ 1 + 4 * (B.ε * B.K) := by
    have h3 := Real.abs_exp_sub_one_le (x := 2 * (B.ε * B.K)) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (B.ε * B.K))] at h3
    linarith [(abs_le.1 h3).2]
  have hθK : C₀ * B.ε / B.ρ * B.K ≤ C₀ := by
    calc C₀ * B.ε / B.ρ * B.K = C₀ * (B.ε * B.K / B.ρ) := by ring
      _ ≤ C₀ := mul_le_of_le_one_right hC₀.le h2
  set θ := C₀ * B.ε / B.ρ
  have hθ0 : 0 ≤ θ := theta_nonneg F.block hC₀
  have hEK : B.K * E ≤ B.K + 4 := by
    have h4 := mul_le_mul_of_nonneg_left hE1 (by linarith : 0 ≤ B.K)
    linarith
  have hX : (1 + A * θ) * E * B.K ≤ B.K + (4 + 3 * A * C₀) := by
    have h5 : A * (θ * B.K) * E ≤ A * C₀ * 3 := mul_le_mul (mul_le_mul_of_nonneg_left hθK hA) hE3 hE0.le (mul_nonneg hA hC₀.le)
    linarith
  have hX0 : 0 ≤ 4 + 3 * A * C₀ := by positivity
  have h6 : D * (B.ε / 2) * (B.K + (4 + 3 * A * C₀)) ≤ D * (5 + 3 * A * C₀) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    have h7 : B.ε * (4 + 3 * A * C₀) ≤ 1 * (4 + 3 * A * C₀) := mul_le_mul_of_nonneg_right (by linarith) hX0
    linarith
  calc _ = (γ + D * (B.ε / 2)) * ((1 + A * θ) * E * B.K) := by rw [hαe]; ring
    _ ≤ (γ + D * (B.ε / 2)) * (B.K + (4 + 3 * A * C₀)) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ ≤ _ := by linarith

/-! ### The majorant -/

/-- The sum of the four majorants. -/
private noncomputable def majorant (B : UpperBlock) (a₁ a₂ a₃ a₄ : ℝ) (p : Space × Space) : ℝ :=
  a₁ * B.r ^ 6 * (topProfile (B.r • p.1) * topProfile (B.r • p.2)) + a₂ * B.r ^ 6 * (B.ρ ^ 4)⁻¹ * (ballProfile (B.R • p.1) * ballProfile (B.R • p.2)) +
    a₃ * B.r ^ 6 * (midProfile (B.r • p.1) * midProfile (B.r • p.2)) + a₄ * (B.r ^ (-(2 * B.ε)) * B.R ^ (4 * B.α)) * (logShell B.K).indicator (logIntegrand B.α) (B.R • p)

private theorem exists_pointwise {C₀ C : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : ∃ a₁ ≥ (0 : ℝ), ∃ a₂ ≥ (0 : ℝ), ∃ a₃ ≥ (0 : ℝ), ∃ A > (0 : ℝ), ∀ {B : UpperBlock} {c₀ : ℝ}, ChaosFacts C₀ c₀ C B →
    ∀ p : Space × Space, p.1 ∈ brillouinZone → p.2 ∈ brillouinZone → p.1 ≠ 0 → p.2 ≠ 0 →
      frontFactor B * starIntegrand B C₀ p ≤ majorant B a₁ a₂ a₃ (1 + A * (C₀ * B.ε / B.ρ)) p := by
  obtain ⟨κ, hκ, hκ1, hmid⟩ := starIntegrand_le_mid
  obtain ⟨A₁, hA₁, htop⟩ := starIntegrand_le_top hC₀ hκ hκ1
  obtain ⟨A, hA, hmid⟩ := hmid C₀ C hC₀ hC
  refine ⟨C ^ 4 * A₁, by positivity, C ^ 4 * 16, by positivity, A, hA.le, A, hA, fun {B c₀} F p hz1 hz2 hp1 hp2 => ?_⟩
  have hB := F.block
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have hρ := rho_pos hB
  have hθ := theta_nonneg hB hC₀
  have hf := frontFactor_le F
  have hf0 := frontFactor_nonneg hB
  have hF0 := starIntegrand_nonneg hB (C₀ := C₀) p
  have hrε : 0 < B.r ^ (-(2 * B.ε)) := Real.rpow_pos_of_pos hr _
  have hRα : 0 < B.R ^ (4 * B.α) := Real.rpow_pos_of_pos hR _
  have t1 : 0 ≤ C ^ 4 * A₁ * B.r ^ 6 * (topProfile (B.r • p.1) * topProfile (B.r • p.2)) := mul_nonneg (by positivity) (mul_nonneg (topProfile_nonneg _) (topProfile_nonneg _))
  have t2 : 0 ≤ C ^ 4 * 16 * B.r ^ 6 * (B.ρ ^ 4)⁻¹ * (ballProfile (B.R • p.1) * ballProfile (B.R • p.2)) := mul_nonneg (by positivity) (mul_nonneg (ballProfile_nonneg _) (ballProfile_nonneg _))
  have t3 : 0 ≤ A * B.r ^ 6 * (midProfile (B.r • p.1) * midProfile (B.r • p.2)) := mul_nonneg (by positivity) (mul_nonneg (midProfile_nonneg _) (midProfile_nonneg _))
  have t4 : 0 ≤ (1 + A * (C₀ * B.ε / B.ρ)) * (B.r ^ (-(2 * B.ε)) * B.R ^ (4 * B.α)) * (logShell B.K).indicator (logIntegrand B.α) (B.R • p) :=
    mul_nonneg (by positivity) (indicator_nonneg (fun q _ => logIntegrand_nonneg _ q) _)
  rw [majorant]
  rcases le_total κ (B.r * max ‖p.1‖ ‖p.2‖) with h | h
  · have h1 := mul_le_mul hf (htop hB p hz1 hz2 hp1 hp2 h) hF0 (by positivity)
    linarith
  · rcases le_total (B.R * max ‖p.1‖ ‖p.2‖) 1 with h' | h'
    · have hb {q : Space} (hq : ‖q‖ ≤ max ‖p.1‖ ‖p.2‖) : ballProfile (B.R • q) = 1 := by
        refine indicator_of_mem (mem_closedBall_zero_iff.2 ?_) _
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        exact (mul_le_mul_of_nonneg_left hq hR.le).trans h'
      have h1 := mul_le_mul hf (starIntegrand_le_low hB (C₀ := C₀) p) hF0 (by positivity)
      rw [hb (le_max_left _ _), hb (le_max_right _ _), mul_one, mul_one] at *
      rw [div_eq_mul_inv] at h1
      linarith
    · have hs : B.R • p ∈ logShell B.K := by
        have e : max ‖(B.R • p).1‖ ‖(B.R • p).2‖ = B.R * max ‖p.1‖ ‖p.2‖ := by
          rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg hR.le, mul_max_of_nonneg _ _ hR.le]
        refine ⟨by rwa [e], ?_⟩
        rw [e]
        have h2 : B.r * max ‖p.1‖ ‖p.2‖ * Real.exp B.K ≤ 1 * Real.exp B.K := mul_le_mul_of_nonneg_right (h.trans hκ1) (Real.exp_pos _).le
        calc B.R * max ‖p.1‖ ‖p.2‖ = B.r * max ‖p.1‖ ‖p.2‖ * Real.exp B.K := by
              conv_lhs => rw [ratio_eq hB]
              ring
          _ ≤ _ := h2.trans_eq (one_mul _)
      have hd := mass_pos hB
      have hα := (alpha_mem hB).1
      have hα' : B.α ≤ 31 / 20 := by linarith [four_alpha B, F.eps_le]
      have h1 := mul_le_mul_of_nonneg_left (hmid F p hp1 hp2 h) hf0
      have h2 := mul_logIntegrand_le hr hα hα' p hp1 hp2 (h.trans hκ1)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA.le hrε.le)
      have e1 : B.r ^ (-(2 * B.ε)) * B.r ^ (4 * B.α) = B.r ^ 6 := by
        rw [rpow_four_alpha hr, mul_left_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
      have e2 : frontFactor B * B.d ^ 4 = B.r ^ (-(2 * B.ε)) := div_mul_cancel₀ _ (by positivity)
      rw [indicator_of_mem hs]
      set θ := C₀ * B.ε / B.ρ
      set v := (B.r * max ‖p.1‖ ‖p.2‖) ^ (2 - B.α)
      set m := midProfile (B.r • p.1) * midProfile (B.r • p.2)
      have e3 : frontFactor B * ((1 + A * (θ + v)) * (B.d ^ 4 * logIntegrand B.α p)) =
          (1 + A * θ) * (B.r ^ (-(2 * B.ε)) * B.R ^ (4 * B.α)) * logIntegrand B.α (B.R • p) + A * B.r ^ (-(2 * B.ε)) * (v * logIntegrand B.α p) := by
        have e4 := logIntegrand_smul (α := B.α) hR p
        linear_combination ((1 + A * (θ + v)) * logIntegrand B.α p) * e2 + (1 + A * θ) * B.r ^ (-(2 * B.ε)) * e4
      have e5 : A * B.r ^ (-(2 * B.ε)) * (B.r ^ (4 * B.α) * m) = A * B.r ^ 6 * m := by rw [← e1]; ring
      rw [e3] at h1
      rw [e5] at h3
      linarith

/-- **The bound (e.upper.region)** (line 8490). -/
theorem region_le {C₀ C : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : ∃ D > (0 : ℝ), ∀ {B : UpperBlock} {c₀ : ℝ}, ChaosFacts C₀ c₀ C B →
    8 * Real.pi ^ 4 / 9 * frontFactor B * ((2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, starIntegrand B C₀ p) ≤ gammaTwo * B.K + D := by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, A, hA, hpt⟩ := exists_pointwise hC₀ hC
  obtain ⟨D, hlog⟩ := upperConstantLog
  set I₁ := (∫ q, topProfile q) ^ 2
  set I₂ := (∫ q, ballProfile q) ^ 2
  set I₃ := (∫ q, midProfile q) ^ 2
  set π₆ := 8 * Real.pi ^ 4 / 9 * (2 * Real.pi)⁻¹ ^ 6 with hπ₆
  have hπ0 : 0 ≤ π₆ := by positivity
  refine ⟨π₆ * (a₁ * I₁ + 3 * a₂ * I₂ + a₃ * I₃) + (|gammaTwo| + |D|) * (5 + 3 * A * C₀) + 1, by positivity, fun {B c₀} F => ?_⟩
  have hB := F.block
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have hK : 0 < B.K := by linarith [F.one_le_K]
  obtain ⟨hi, hl⟩ := (hlog B.K hK).1 B.α (alpha_mem hB)
  have hθ := theta_nonneg hB hC₀
  obtain ⟨i1, j1⟩ := integral_pair integrable_topProfile hr
  obtain ⟨i2, j2⟩ := integral_pair integrable_ballProfile hR
  obtain ⟨i3, j3⟩ := integral_pair integrable_midProfile hr
  obtain ⟨i4, j4⟩ := integral_shell hR hi
  have hγ : 0 ≤ gammaTwo := by
    have h1 := (hlog 1 one_pos).2
    rw [mul_one] at h1
    rw [← h1]
    have h2 : 0 ≤ ∫ q in logShell 1, logIntegrand (3 / 2) q := integral_nonneg fun q => logIntegrand_nonneg _ q
    positivity
  set a₄ := 1 + A * (C₀ * B.ε / B.ρ) with ha₄
  have ha₄0 : 0 ≤ a₄ := by positivity
  have hmajI : Integrable (majorant B a₁ a₂ a₃ a₄) := (((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)).add (i4.const_mul _)
  have hmaj0 (p : Space × Space) : 0 ≤ majorant B a₁ a₂ a₃ a₄ p := by
    have hρ := rho_pos hB
    have hrε : 0 < B.r ^ (-(2 * B.ε)) := Real.rpow_pos_of_pos hr _
    have hRα : 0 < B.R ^ (4 * B.α) := Real.rpow_pos_of_pos hR _
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (by positivity) (mul_nonneg (topProfile_nonneg _) (topProfile_nonneg _))
    · exact mul_nonneg (by positivity) (mul_nonneg (ballProfile_nonneg _) (ballProfile_nonneg _))
    · exact mul_nonneg (by positivity) (mul_nonneg (midProfile_nonneg _) (midProfile_nonneg _))
    · exact mul_nonneg (by positivity) (indicator_nonneg (fun q _ => logIntegrand_nonneg _ q) _)
  have hle : frontFactor B * ∫ p in brillouinZone ×ˢ brillouinZone, starIntegrand B C₀ p ≤ ∫ p, majorant B a₁ a₂ a₃ a₄ p := by
    have hZ : MeasurableSet (brillouinZone ×ˢ brillouinZone : Set (Space × Space)) := Fourier.isCompact_brillouinZone.measurableSet.prod Fourier.isCompact_brillouinZone.measurableSet
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (frontFactor_nonneg hB) (starIntegrand_nonneg hB p)) hmajI.integrableOn ?_).trans
      (setIntegral_le_integral hmajI (.of_forall hmaj0))
    filter_upwards [ae_restrict_mem hZ, ae_restrict_of_ae ae_ne_zero] with p hp hp0
    exact hpt F p hp.1 hp.2 hp0.1 hp0.2
  have hint : ∫ p, majorant B a₁ a₂ a₃ a₄ p = a₁ * I₁ + a₂ * Real.exp (2 * (B.ε * B.K)) * I₂ + a₃ * I₃ + a₄ * Real.exp (2 * (B.ε * B.K)) * ∫ q in logShell B.K, logIntegrand B.α q := by
    have e1 : ∫ p, majorant B a₁ a₂ a₃ a₄ p = a₁ * B.r ^ 6 * ((B.r ^ 6)⁻¹ * I₁) + a₂ * B.r ^ 6 * (B.ρ ^ 4)⁻¹ * ((B.R ^ 6)⁻¹ * I₂) + a₃ * B.r ^ 6 * ((B.r ^ 6)⁻¹ * I₃) +
        a₄ * (B.r ^ (-(2 * B.ε)) * B.R ^ (4 * B.α)) * ((B.R ^ 6)⁻¹ * ∫ q in logShell B.K, logIntegrand B.α q) := by
      have k1 := integral_add (i1.const_mul (a₁ * B.r ^ 6)) (i2.const_mul (a₂ * B.r ^ 6 * (B.ρ ^ 4)⁻¹))
      have k2 := integral_add ((i1.const_mul (a₁ * B.r ^ 6)).add (i2.const_mul (a₂ * B.r ^ 6 * (B.ρ ^ 4)⁻¹))) (i3.const_mul (a₃ * B.r ^ 6))
      have k3 := integral_add (((i1.const_mul (a₁ * B.r ^ 6)).add (i2.const_mul (a₂ * B.r ^ 6 * (B.ρ ^ 4)⁻¹))).add (i3.const_mul (a₃ * B.r ^ 6)))
        (i4.const_mul (a₄ * (B.r ^ (-(2 * B.ε)) * B.R ^ (4 * B.α))))
      refine k3.trans (congrArg₂ (· + ·) (k2.trans (congrArg₂ (· + ·) (k1.trans (congrArg₂ (· + ·) ?_ ?_)) ?_)) ?_)
      · rw [integral_const_mul, j1]
      · rw [integral_const_mul, j2]
      · rw [integral_const_mul, j3]
      · rw [integral_const_mul, j4]
    have hr6 : B.r ^ 6 * (B.r ^ 6)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hr 6).ne'
    have l1 := low_power hB
    have l2 := shell_power hB
    rw [e1]
    linear_combination (a₁ * I₁ + a₃ * I₃) * hr6 + a₂ * I₂ * l1 + (a₄ * ∫ q in logShell B.K, logIntegrand B.α q) * l2
  have hE := exp_two_le F
  have hE0 := Real.exp_pos (2 * (B.ε * B.K))
  have hmain := main_term F hC₀ hA.le (abs_nonneg D) hγ
  have hl' : π₆ * ∫ q in logShell B.K, logIntegrand B.α q ≤ (gammaTwo + |D| * (B.α - 3 / 2)) * B.K := by
    have h1 : 0 ≤ B.α - 3 / 2 := by linarith [(alpha_mem hB).1]
    calc _ = 8 * Real.pi ^ 4 / 9 * ((∫ q in logShell B.K, logIntegrand B.α q) / (2 * Real.pi) ^ 6) := by rw [hπ₆, inv_pow]; ring
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right (le_abs_self D) h1]) hK.le)
  have hs1 := mul_le_mul_of_nonneg_left hle hπ0
  rw [hint] at hs1
  have hs2 := mul_le_mul_of_nonneg_left hl' (mul_nonneg ha₄0 hE0.le)
  have hs3 : π₆ * (a₂ * Real.exp (2 * (B.ε * B.K)) * I₂) ≤ π₆ * (a₂ * 3 * I₂) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE ha₂) (sq_nonneg _)) hπ0
  rw [abs_of_nonneg hγ]
  calc _ = π₆ * (frontFactor B * ∫ p in brillouinZone ×ˢ brillouinZone, starIntegrand B C₀ p) := by rw [hπ₆]; ring
    _ ≤ _ := by linarith

end Phi44Eps.Proofs.Chaos
