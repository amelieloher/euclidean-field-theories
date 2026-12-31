module

public import Phi44Eps.Statements.S8.GaussianCutoff
public import Phi44Eps.Statements.S19.KernelStatements
public import Phi44Eps.Proofs.S19.Kernels.Setup
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The symbol `s` of a block

Paper `paper/phi44eps.tex`, lines 8269–8279 (e.upper.s). With the multiplier `D̂_r` of `D_r` and the profile `F` of e.crit.F one has `d_r s = d_r - D̂_r + D̂_R` and `ω + D̂_r = r^{-α} F(r² |p|_*²)`, so
`d_r s ≥ ω - r^{-α} (F(r²|p|_*²) - F(0))`, and `F'` is bounded.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.BlockSymbol

variable {B : UpperBlock} {C₀ c₀ : ℝ}

theorem alpha_mem (hB : BlockFacts C₀ c₀ B) : 3 / 2 ≤ B.α ∧ B.α ≤ 8 / 5 := by
  have h := Cutoff.half_alphaExp_bounds hB.contractive.nonneg hB.contractive.le
  change 3 / 2 ≤ alphaExp B.ε ∧ alphaExp B.ε ≤ 8 / 5
  constructor <;> linarith [h.1, h.2]

theorem mass_pos (hB : BlockFacts C₀ c₀ B) : 0 < B.d := by
  refine div_pos (Real.rpow_pos_of_pos hB.contractive.pos _) (Real.Gamma_pos_of_pos ?_)
  have := (alpha_mem hB).2
  change alphaExp B.ε ≤ 8 / 5 at this
  linarith

theorem rho_pos (hB : BlockFacts C₀ c₀ B) : 0 < B.ρ :=
  hB.rho_eq ▸ Real.rpow_pos_of_pos (div_pos hB.contractive.pos (hB.contractive.pos.trans hB.contractive.lt)) _

theorem rho_le_one (hB : BlockFacts C₀ c₀ B) : B.ρ ≤ 1 := by
  have hR := hB.contractive.pos.trans hB.contractive.lt
  exact hB.rho_eq ▸ Real.rpow_le_one (div_pos hB.contractive.pos hR).le ((div_le_one hR).2 hB.contractive.lt.le) (by linarith [(alpha_mem hB).1])

/-- The integrand of the multiplier. -/
private theorem integrableOn_mult (hB : BlockFacts C₀ c₀ B) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) : IntegrableOn (fun t => Real.exp (-t * L) * t ^ (-1 - B.α / 2)) (Ioi a) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-1 - B.α / 2)) (Ioi a) := integrableOn_Ioi_rpow_of_lt (by linarith [(alpha_mem hB).1]) ha
  refine h1.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have h2 : 0 < t ^ (-1 - B.α / 2) := Real.rpow_pos_of_pos ht0 _
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left h2.le (Real.exp_le_one_iff.2 ?_)
  rw [neg_mul]
  exact neg_nonpos.2 (mul_nonneg ht0.le hL)

private theorem sq_le (hB : BlockFacts C₀ c₀ B) : B.r ^ 2 ≤ B.R ^ 2 := pow_le_pow_left₀ hB.contractive.pos.le hB.contractive.lt.le 2

/-- The window of heat times is the difference of the two multipliers. -/
theorem window_mult (hB : BlockFacts C₀ c₀ B) {L : ℝ} (hL : 0 ≤ L) :
    subordConst B.ε * ∫ t in (B.r ^ 2)..(B.R ^ 2), Real.exp (-t * L) * t ^ (-1 - B.α / 2) = cutMultiplier B.ε B.r L - cutMultiplier B.ε B.R L := by
  have hr2 : 0 < B.r ^ 2 := pow_pos hB.contractive.pos 2
  have hR2 : 0 < B.R ^ 2 := hr2.trans_le (sq_le hB)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_mult hB hr2 hL) (sq_le hB), mul_sub]
  rfl

/-- `|p|_*^2`-power: the number `t^{ω^{2/α}}` in the definition of `s` contains the symbol of `-Δ`. -/
private theorem symbol_rpow (hB : BlockFacts C₀ c₀ B) (p : Space) : latticeSymbol B.ε p ^ (2 / B.α) = lapSymbol p := by
  have h := (alpha_mem hB).1
  change (lapSymbol p ^ (B.α / 2)) ^ (2 / B.α) = _
  rw [← Real.rpow_mul (Fourier.lapSymbol_nonneg p)]
  have : B.α / 2 * (2 / B.α) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- `d_r (1 - s) = D̂_r - D̂_R`. -/
theorem mass_mul_one_sub (hB : BlockFacts C₀ c₀ B) (p : Space) : B.d * (1 - B.s p) = cutMultiplier B.ε B.r (lapSymbol p) - cutMultiplier B.ε B.R (lapSymbol p) := by
  have hd := (mass_pos hB).ne'
  rw [← window_mult hB (Fourier.lapSymbol_nonneg p), UpperBlock.s, symbol_rpow hB, sub_sub_cancel, ← mul_assoc]
  congr 1
  field_simp

theorem mult_zero (hB : BlockFacts C₀ c₀ B) : cutMultiplier B.ε B.r 0 = B.d ∧ cutMultiplier B.ε B.R 0 = B.ρ * B.d := by
  have hR := hB.contractive.pos.trans hB.contractive.lt
  refine ⟨cutMultiplier_zero hB.contractive.nonneg hB.contractive.pos, (cutMultiplier_zero hB.contractive.nonneg hR).trans ?_⟩
  exact (div_mul_cancel₀ _ (mass_pos hB).ne').symm

/-- `0 ≤ 1 - s ≤ e^{-r²|p|_*²} (1 - ρ)`. -/
theorem one_sub_bounds (hB : BlockFacts C₀ c₀ B) (p : Space) : 0 ≤ 1 - B.s p ∧ 1 - B.s p ≤ Real.exp (-(B.r ^ 2 * lapSymbol p)) * (1 - B.ρ) := by
  have hL := Fourier.lapSymbol_nonneg p
  have hr2 : 0 < B.r ^ 2 := pow_pos hB.contractive.pos 2
  have hd := mass_pos hB
  have hc := Cutoff.subordConst_pos hB.contractive.nonneg hB.contractive.le
  have h1 := mass_mul_one_sub hB p
  rw [← window_mult hB hL] at h1
  have h0 := window_mult hB le_rfl
  rw [(mult_zero hB).1, (mult_zero hB).2] at h0
  have hi (L : ℝ) (hL : 0 ≤ L) : IntervalIntegrable (fun t => Real.exp (-t * L) * t ^ (-1 - B.α / 2)) volume (B.r ^ 2) (B.R ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_le hB)).2 ((integrableOn_mult hB hr2 hL).mono_set Ioc_subset_Ioi_self)
  have h2 : 0 ≤ ∫ t in (B.r ^ 2)..(B.R ^ 2), Real.exp (-t * lapSymbol p) * t ^ (-1 - B.α / 2) :=
    intervalIntegral.integral_nonneg (sq_le hB) fun t ht => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hr2.le.trans ht.1) _)
  have h3 : ∫ t in (B.r ^ 2)..(B.R ^ 2), Real.exp (-t * lapSymbol p) * t ^ (-1 - B.α / 2) ≤
      Real.exp (-(B.r ^ 2 * lapSymbol p)) * ∫ t in (B.r ^ 2)..(B.R ^ 2), Real.exp (-t * 0) * t ^ (-1 - B.α / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (sq_le hB) (hi _ hL) ((hi 0 le_rfl).const_mul _) fun t ht => ?_
    simp only [mul_zero, Real.exp_zero, one_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (hr2.le.trans ht.1) _)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right ht.1 hL)
  constructor
  · exact nonneg_of_mul_nonneg_right (h1 ▸ mul_nonneg hc.le h2) hd
  · refine le_of_mul_le_mul_left ?_ hd
    calc B.d * (1 - B.s p) ≤ subordConst B.ε * (Real.exp (-(B.r ^ 2 * lapSymbol p)) * ∫ t in (B.r ^ 2)..(B.R ^ 2), Real.exp (-t * 0) * t ^ (-1 - B.α / 2)) :=
          h1 ▸ mul_le_mul_of_nonneg_left h3 hc.le
      _ = Real.exp (-(B.r ^ 2 * lapSymbol p)) * (B.d - B.ρ * B.d) := by rw [← h0]; ring
      _ = _ := by ring

theorem rho_le_s (hB : BlockFacts C₀ c₀ B) (p : Space) : B.ρ ≤ B.s p := by
  have h1 : Real.exp (-(B.r ^ 2 * lapSymbol p)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sq_nonneg _) (Fourier.lapSymbol_nonneg p)))
  have h2 := (one_sub_bounds hB p).2.trans (mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (rho_le_one hB)))
  linarith

theorem lapSymbol_le (p : Space) : lapSymbol p ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := p i)]

/-- `1 - s ≤ e^{-r²|p|²/4}`. -/
theorem one_sub_le_exp (hB : BlockFacts C₀ c₀ B) {p : Space} (hp : p ∈ brillouinZone) : 1 - B.s p ≤ Real.exp (-(1 / 4 * B.r ^ 2 * ‖p‖ ^ 2)) := by
  refine (one_sub_bounds hB p).2.trans ((mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [rho_pos hB])).trans (Real.exp_le_exp.2 (neg_le_neg ?_)))
  have h := mul_le_mul_of_nonneg_left (ResponseWave.norm_sq_le hp) (sq_nonneg B.r)
  linarith

/-- `s ≥ (ω/d_r) (1 - C (r|p|)^{2-α})`, with an absolute constant. -/
theorem exists_lower : ∃ C > (0 : ℝ), ∀ {B : UpperBlock} {C₀ c₀ : ℝ}, BlockFacts C₀ c₀ B → ∀ p : Space, latticeSymbol B.ε p / B.d * (1 - C * (B.r * ‖p‖) ^ (2 - B.α)) ≤ B.s p := by
  obtain ⟨M, hM⟩ := Phi44Eps.Proofs.cutoffProfileEquation
  refine ⟨|M| + 1, by positivity, fun {B C₀ c₀} hB p => ?_⟩
  have h0 := hB.contractive.nonneg
  have h1 := hB.contractive.le
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have hd := mass_pos hB
  obtain ⟨a1, a2⟩ := alpha_mem hB
  set L := lapSymbol p with hLdef
  have hL : 0 ≤ L := Fourier.lapSymbol_nonneg p
  obtain ⟨hsm, -, -, -, hder, -⟩ := hM B.ε h0 h1
  have hu : 0 ≤ B.r ^ 2 * L := by positivity
  have e1 : cutoffProfile B.ε (B.r ^ 2 * L) - cutoffProfile B.ε 0 ≤ (|M| + 1) * (B.r ^ 2 * L) := by
    have h2 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := cutoffProfile B.ε) (C := |M| + 1) (fun x _ => (hsm.differentiable (by simp)).differentiableAt)
      (fun x hx => (hder x hx).trans (by linarith [le_abs_self M])) (mem_Ici.2 le_rfl) (mem_Ici.2 hu)
    rw [sub_zero, Real.norm_of_nonneg hu] at h2
    exact (le_abs_self _).trans h2
  have e2 := Cutoff.cutMultiplier_eq h0 h1 hr hL
  have e3 := cutMass_eq_mul_cutoffProfile B.ε B.r
  have e4 : 0 ≤ cutMultiplier B.ε B.R L :=
    mul_nonneg (Cutoff.subordConst_pos h0 h1).le (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((sq_nonneg _).trans (le_of_lt ht)) _))
  have e5 := mass_mul_one_sub hB p
  have hrp : 0 < B.r ^ (-B.α) := Real.rpow_pos_of_pos hr _
  have e6 : latticeSymbol B.ε p - (|M| + 1) * (B.r ^ (-B.α) * (B.r ^ 2 * L)) ≤ B.d * B.s p := by
    have h3 := mul_le_mul_of_nonneg_left e1 hrp.le
    change B.d = B.r ^ (-B.α) * _ at e3
    change _ = B.r ^ (-B.α) * _ - latticeSymbol B.ε p at e2
    rw [mul_sub, ← e3] at h3
    rw [← hLdef, e2] at e5
    linarith
  have e7 : B.r ^ (-B.α) * (B.r ^ 2 * L) ≤ latticeSymbol B.ε p * (B.r * ‖p‖) ^ (2 - B.α) := by
    rcases hL.eq_or_lt with h4 | h4
    · rw [← h4, mul_zero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg (Fourier.lapSymbol_nonneg p) _) (Real.rpow_nonneg (by positivity) _)
    · have h5 : B.r ^ (-B.α) * (B.r ^ 2 * L) = L ^ (B.α / 2) * (B.r * √L) ^ (2 - B.α) := by
        have g1 : B.r ^ (-B.α) * B.r ^ 2 = B.r ^ (2 - B.α) := by
          rw [← Real.rpow_natCast B.r 2, ← Real.rpow_add hr]
          congr 1
          push_cast
          ring
        have g2 : L ^ (B.α / 2) * √L ^ (2 - B.α) = L := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h4.le, ← Real.rpow_add h4, show B.α / 2 + 1 / 2 * (2 - B.α) = 1 by ring, Real.rpow_one]
        calc B.r ^ (-B.α) * (B.r ^ 2 * L) = B.r ^ (2 - B.α) * L := by rw [← g1, mul_assoc]
          _ = B.r ^ (2 - B.α) * (L ^ (B.α / 2) * √L ^ (2 - B.α)) := by rw [g2]
          _ = _ := by rw [Real.mul_rpow hr.le (Real.sqrt_nonneg _)]; ring
      rw [h5]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left ?_ hr.le) (by linarith)) (Real.rpow_nonneg h4.le _)
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, lapSymbol_le p⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm (B.s p)]
  refine le_trans ?_ e6
  have := mul_le_mul_of_nonneg_left e7 (by positivity : 0 ≤ |M| + 1)
  linarith

/-- `s ≥ c (ρ + min(1, r|p|)^α)`. -/
theorem exists_lower_min {C₀ : ℝ} (hC₀ : 0 < C₀) : ∃ c > (0 : ℝ), ∀ {B : UpperBlock} {c₀ : ℝ}, BlockFacts C₀ c₀ B → ∀ p ∈ brillouinZone, c * (B.ρ + min 1 (B.r * ‖p‖) ^ B.α) ≤ B.s p := by
  obtain ⟨M, hM, hlow⟩ := exists_lower
  set q : ℝ := 1 / (2 * (M + 1)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; linarith
  set u₀ : ℝ := q ^ (5 / 2 : ℝ) with hu₀
  have hu0 : 0 < u₀ := Real.rpow_pos_of_pos hq0 _
  have hu1 : u₀ ≤ 1 := Real.rpow_le_one hq0.le hq1 (by norm_num)
  set κ : ℝ := 1 - Real.exp (-(1 / 4 * u₀ ^ 2)) with hκ
  have hκ0 : 0 < κ := by
    have : Real.exp (-(1 / 4 * u₀ ^ 2)) < 1 := (Real.exp_lt_exp.2 (by have := pow_pos hu0 2; linarith : -(1 / 4 * u₀ ^ 2) < 0)).trans_eq Real.exp_zero
    linarith
  set c := min (1 / (8 * C₀)) κ with hc
  have hc0 : 0 < c := lt_min (by positivity) hκ0
  refine ⟨min (1 / 2) (c / 2), lt_min (by norm_num) (by positivity), fun {B c₀} hB p hp => ?_⟩
  have hr := hB.contractive.pos
  have hd := mass_pos hB
  obtain ⟨a1, a2⟩ := alpha_mem hB
  have hu : 0 ≤ B.r * ‖p‖ := by positivity
  have hm0 : 0 ≤ min 1 (B.r * ‖p‖) ^ B.α := Real.rpow_nonneg (le_min zero_le_one hu) _
  have key : c * min 1 (B.r * ‖p‖) ^ B.α ≤ B.s p := by
    rcases le_total (B.r * ‖p‖) u₀ with h | h
    · have h1 : M * (B.r * ‖p‖) ^ (2 - B.α) ≤ 1 / 2 := by
        have h2 : (B.r * ‖p‖) ^ (2 - B.α) ≤ q := by
          calc (B.r * ‖p‖) ^ (2 - B.α) ≤ u₀ ^ (2 - B.α) := Real.rpow_le_rpow hu h (by linarith)
            _ ≤ u₀ ^ (2 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
            _ = q := by rw [hu₀, ← Real.rpow_mul hq0.le]; norm_num
        calc M * (B.r * ‖p‖) ^ (2 - B.α) ≤ (M + 1) * q := mul_le_mul (by linarith) h2 (Real.rpow_nonneg hu _) (by positivity)
          _ = 1 / 2 := by rw [hq]; field_simp
      have h3 : (B.r * ‖p‖) ^ B.α / (4 * C₀) ≤ latticeSymbol B.ε p / B.d := by
        have h4 : (‖p‖ / 2) ^ B.α ≤ latticeSymbol B.ε p := by
          have h5 : (‖p‖ / 2) ^ 2 ≤ lapSymbol p := by have := ResponseWave.norm_sq_le hp; linarith
          calc (‖p‖ / 2) ^ B.α = ((‖p‖ / 2) ^ 2) ^ (B.α / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                congr 1
                push_cast
                ring
            _ ≤ _ := Real.rpow_le_rpow (by positivity) h5 (by linarith)
        have h6 : (2 : ℝ) ^ B.α ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith : B.α ≤ ((2 : ℕ) : ℝ))).trans_eq (by rw [Real.rpow_natCast]; norm_num)
        rw [Real.div_rpow (norm_nonneg _) (by norm_num)] at h4
        have h7 : ‖p‖ ^ B.α ≤ 4 * latticeSymbol B.ε p := by
          rw [div_le_iff₀ (by positivity)] at h4
          exact h4.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg (Fourier.lapSymbol_nonneg p) _)))
        have hP : 0 ≤ ‖p‖ ^ B.α := by positivity
        rw [Real.mul_rpow hr.le (norm_nonneg _), div_le_div_iff₀ (by positivity) hd]
        calc B.r ^ B.α * ‖p‖ ^ B.α * B.d = B.d * B.r ^ B.α * ‖p‖ ^ B.α := by ring
          _ ≤ C₀ * (4 * latticeSymbol B.ε p) := mul_le_mul hB.mass_mul_le h7 hP hC₀.le
          _ = _ := by ring
      have h8 := hlow hB p
      have h9 : 0 ≤ latticeSymbol B.ε p / B.d := div_nonneg (Real.rpow_nonneg (Fourier.lapSymbol_nonneg p) _) hd.le
      rw [min_eq_right (h.trans hu1)]
      have hv : 0 ≤ (B.r * ‖p‖) ^ B.α := Real.rpow_nonneg hu _
      calc c * (B.r * ‖p‖) ^ B.α ≤ 1 / (8 * C₀) * (B.r * ‖p‖) ^ B.α := mul_le_mul_of_nonneg_right (min_le_left _ _) hv
        _ = (B.r * ‖p‖) ^ B.α / (4 * C₀) * (1 / 2) := by field_simp; ring
        _ ≤ latticeSymbol B.ε p / B.d * (1 / 2) := mul_le_mul_of_nonneg_right h3 (by norm_num)
        _ ≤ latticeSymbol B.ε p / B.d * (1 - M * (B.r * ‖p‖) ^ (2 - B.α)) := mul_le_mul_of_nonneg_left (by linarith) h9
        _ ≤ _ := h8
    · have h1 := one_sub_le_exp hB hp
      have h2 : Real.exp (-(1 / 4 * B.r ^ 2 * ‖p‖ ^ 2)) ≤ Real.exp (-(1 / 4 * u₀ ^ 2)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have := pow_le_pow_left₀ hu0.le h 2
        rw [mul_pow] at this
        linarith
      have h3 : min 1 (B.r * ‖p‖) ^ B.α ≤ 1 := Real.rpow_le_one (le_min zero_le_one hu) (min_le_left _ _) (by linarith)
      calc c * min 1 (B.r * ‖p‖) ^ B.α ≤ κ * 1 := mul_le_mul (min_le_right _ _) h3 hm0 hκ0.le
        _ ≤ _ := by linarith
  have h1 := rho_le_s hB p
  have h2 : min (1 / 2) (c / 2) * B.ρ ≤ 1 / 2 * B.ρ := mul_le_mul_of_nonneg_right (min_le_left _ _) (rho_pos hB).le
  have h3 : min (1 / 2) (c / 2) * min 1 (B.r * ‖p‖) ^ B.α ≤ c / 2 * min 1 (B.r * ‖p‖) ^ B.α := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
  rw [mul_add]
  linarith

end Phi44Eps.Proofs.BlockSymbol
