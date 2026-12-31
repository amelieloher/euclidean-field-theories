module

public import Phi44Eps.Statements.S16.Flux
import Phi44Eps.Proofs.S16.FirstMoment.Gradient
import Phi44Eps.Proofs.S16.Flux.Moments
import Phi44Eps.Proofs.S16.Flux.Sums
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.FourthMoment.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Bounds
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The flux (Lemma 16.10)

Paper `paper/phi44eps.tex`, `l.obs.flux`, lines 6570–6616. The targets are `fluxFourthMoment` and `fluxTail`. The first follows from the fourth moment of `|∇U_b|_Σ` and `Σ_R(0) ≤ C s₀⁻³`. For the second the
means `0 ≤ E[J_b] ≤ θ Ξ_R b` are localised, and at each site `E[J²] ≤ t E[J] + t⁻² E[J⁴]` with `t = τ e^{c₂|x-x₀|/(4R)}` and `τ² = s₀⁻³ (R/s₀)² |b|_*²`. This replaces the shells and Hölder's inequality of the paper.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace FluxBounds

open ObsForm MobilityBounds

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

private theorem integrable_flux (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) (x : TorusSite M.N) :
    Integrable (fun η => M.flux R h κ b η x) (M.etaLaw R h) :=
  integrable_finsetSum _ fun y _ => (FirstMoment.integrable_gradient hM (slow_hasGradient hM hb hκ b) y).const_mul _

/-- `E[J_b] ≤ κ Ξ_R b` (line 6607). -/
private theorem integral_flux_le (hM : M.IsAdmissible) (hR : M.IsLongBase R h) {κ : ℝ} (hκ : 0 < κ) {b : M.Fld} (h0 : 0 ≤ b) (x : TorusSite M.N) :
    ∫ η, M.flux R h κ b η x ∂M.etaLaw R h ≤ κ * (M.xi R *ᵥ b) x := by
  have hi := FirstMoment.integrable_gradient hM (slow_hasGradient hM hR.base hκ b)
  have e : ∫ η, M.flux R h κ b η x ∂M.etaLaw R h = (M.mobility R *ᵥ fun y => ∫ η, M.slowGrad R h κ b η y ∂M.etaLaw R h) x :=
    (integral_finsetSum _ fun y _ => (hi y).const_mul _).trans (Finset.sum_congr rfl fun y _ => integral_const_mul _ _)
  rw [e]
  exact FirstMoment.mobility_mean_slowGrad_le hM hR hκ h0 x

private theorem isConv_xi (M : ObsModel) (R : ℝ≥0∞) : IsConv (M.xi R) :=
  ((isConv_mobility M R).smul _).add (((isConv_mobility M R).mul (isConv_cov M R)).mul (isConv_mobility M R))

private theorem sqNorm_le {N : ℕ} [NeZero N] {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (x₀ : TorusSite N) (b : TorusField N) : sqNorm b ≤ starNormSq c R x₀ b :=
  Finset.sum_le_sum fun x _ => le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by have := FiniteSet.torusNorm_nonneg (x - x₀); positivity))

private theorem starNormSq_eq {N : ℕ} [NeZero N] (c R : ℝ) (x₀ : TorusSite N) (b : TorusField N) :
    starNormSq c R x₀ b = ∑ x, (Real.exp (c / R * torusNorm (x - x₀)) * b x) ^ 2 :=
  Finset.sum_congr rfl fun x _ => by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring

/-- The powers of `s₀`, `R` and `θ` in the bound of the tail: `m = θR^α ≤ C₄(R/s₀)²`. -/
private theorem powers_le {s R m q C₁ C₂ C₄ D : ℝ} (hs : 0 < s) (hR : s ≤ R) (hm : 0 ≤ m) (hm' : m ≤ C₄ * (R / s) ^ 2) (hq : 0 < q) (hD : 0 < D) :
    (C₂ * m) ^ 2 * q + s⁻¹ ^ 3 * (R / s) ^ 2 * q * (D * R ^ 3) + (s⁻¹ ^ 3 * (R / s) ^ 2 * q)⁻¹ * (C₁ ^ 4 * s⁻¹ ^ 6 * m ^ 2 * q ^ 2) * (D * R ^ 3) ≤
      (C₂ ^ 2 * C₄ ^ 2 + D + C₁ ^ 4 * C₄ ^ 2 * D) * (R / s) ^ 5 * q := by
  have hR0 : 0 < R := hs.trans_le hR
  have e : R = R / s * s := (div_mul_cancel₀ _ hs.ne').symm
  have hρ : 1 ≤ R / s := (one_le_div hs).2 hR
  set ρ := R / s
  have hρ0 : 0 < ρ := by linarith
  have h1 : m ^ 2 ≤ C₄ ^ 2 * ρ ^ 4 := (pow_le_pow_left₀ hm hm' 2).trans_eq (by ring)
  have h2 : ρ ^ 4 ≤ ρ ^ 5 := pow_le_pow_right₀ hρ (by norm_num)
  have e1 : s⁻¹ ^ 3 * ρ ^ 2 * q * (D * R ^ 3) = D * ρ ^ 5 * q := by
    rw [e]
    field_simp
  have e2 : (s⁻¹ ^ 3 * ρ ^ 2 * q)⁻¹ * (C₁ ^ 4 * s⁻¹ ^ 6 * m ^ 2 * q ^ 2) * (D * R ^ 3) = C₁ ^ 4 * D * q * ρ * m ^ 2 := by
    rw [e]
    field_simp
  rw [e1, e2]
  have h3 : (C₂ * m) ^ 2 * q ≤ C₂ ^ 2 * C₄ ^ 2 * ρ ^ 5 * q := by
    calc _ = C₂ ^ 2 * q * m ^ 2 := by ring
      _ ≤ C₂ ^ 2 * q * (C₄ ^ 2 * ρ ^ 5) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (by positivity)
      _ = _ := by ring
  have h4 : C₁ ^ 4 * D * q * ρ * m ^ 2 ≤ C₁ ^ 4 * C₄ ^ 2 * D * ρ ^ 5 * q := by
    calc _ ≤ C₁ ^ 4 * D * q * ρ * (C₄ ^ 2 * ρ ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  linarith only [h3, h4]

end FluxBounds

open FluxBounds MobilityBounds ObsForm ObsResponse

/-- **Lemma 16.10, The flux, fourth moments** (`Phi44Eps.FluxFourthMoment.Stmt`, line 6575). -/
theorem fluxFourthMoment : Phi44Eps.FluxFourthMoment.Stmt := by
  refine forObsSettings_of slowGradientFourthMoment obsMobilityBounds fun c₁ C C' _ _ hC hC' => ⟨√C' * C, by positivity, fun M _ Rmax hM _ _ hU hS R h h4 hR κ hκ hκθ b x => ?_⟩
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hb : M.IsBase (.ofReal R) h := isBase_ofReal hM (by linarith) h
  have h1 := hS.1 (.ofReal R) hb.lt
  have h2 : √(M.mobility (.ofReal R) 0 0) ≤ √C' * M.s₀ ^ (-(3 / 2) : ℝ) := by
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul hC'.le, Real.sqrt_eq_rpow (M.s₀ ^ _), ← Real.rpow_mul h0.le]
    norm_num
  have h3 : eLpNorm (fun η => M.flux (.ofReal R) h κ b η x) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (√C' * M.s₀ ^ (-(3 / 2) : ℝ)) *
      eLpNorm (fun η => √(M.slowGrad (.ofReal R) h κ b η ⬝ᵥ (M.mobility (.ofReal R) *ᵥ M.slowGrad (.ofReal R) h κ b η))) 4 (M.etaLaw (.ofReal R) h) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (integrable_flux hM hb hκ b x).aestronglyMeasurable (Filter.Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (abs_mobility_mulVec_le hM hb _ x).trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))) 4
  refine (h3.trans (mul_le_mul_right (hU R h h4 hR κ hκ hκθ b) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Lemma 16.10, The flux, tail** (`Phi44Eps.FluxTail.Stmt`, line 6580). -/
theorem fluxTail : Phi44Eps.FluxTail.Stmt := by
  obtain ⟨C₄, hC₄, hθR⟩ := exists_θ_mul_rpow_le
  refine forObsSettings_of fluxFourthMoment obsMobilityCovariance fun c₁ C₁ C₂ hc hc1 hC₁ hC₂ => ?_
  obtain ⟨D₁, hD₁, h16⟩ := exists_sum_weight_le 16 (a := c₁ / 8) (by positivity) (by linarith)
  obtain ⟨D₂, hD₂, h8⟩ := exists_sum_weight_le 8 (a := c₁ / 8 / 4) (by positivity) (by linarith)
  set D := D₁ + D₂
  have hD : 0 < D := by positivity
  refine ⟨C₂ ^ 2 * C₄ ^ 2 + D + C₁ ^ 4 * C₄ ^ 2 * D, by positivity, fun M _ Rmax hM hs2 _ hJ hΞ R h h4 hR κ hκ hκθ x₀ b hb0 j _ => ?_⟩
  have h0 := hM.s₀_pos
  have hθ := θ_pos hM
  have hR0 : 0 < R := by linarith
  have hsR : M.s₀ ≤ R := by linarith
  have hRα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR0 _
  have hL : M.IsLongBase (.ofReal R) h := ⟨isBase_ofReal hM (by linarith) h, ENNReal.ofReal_le_ofReal h4⟩
  have hb := hL.base
  have hP := isProbabilityMeasure_etaLaw hM (.ofReal R) h
  obtain ⟨hΞ0, hΞ1, -⟩ := hΞ R (by linarith) hR
  -- the moments of the flux
  set A := C₁ * M.s₀ ^ (-(3 / 2) : ℝ) * √M.θ * R ^ (M.α / 2) * √(sqNorm b) with hA
  have hA0 : 0 ≤ A := by positivity
  have hA4 : A ^ 4 = C₁ ^ 4 * M.s₀⁻¹ ^ 6 * (M.θ * R ^ M.α) ^ 2 * sqNorm b ^ 2 := by
    have e1 : (M.s₀ ^ (-(3 / 2) : ℝ)) ^ 4 = M.s₀⁻¹ ^ 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h0.le]
      norm_num
    have e2 : (R ^ (M.α / 2)) ^ 2 = R ^ M.α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      congr 1
      push_cast
      ring
    have e3 : √M.θ ^ 2 = M.θ := Real.sq_sqrt hθ.le
    have e4 : √(sqNorm b) ^ 2 = sqNorm b := Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
    calc A ^ 4 = C₁ ^ 4 * (M.s₀ ^ (-(3 / 2) : ℝ)) ^ 4 * (√M.θ ^ 2 * (R ^ (M.α / 2)) ^ 2) ^ 2 * (√(sqNorm b) ^ 2) ^ 2 := by rw [hA]; ring
      _ = _ := by rw [e1, e2, e3, e4]
  have hi1 (x : TorusSite M.N) := integrable_flux hM hb hκ b x
  have hm4 (x : TorusSite M.N) : MemLp (fun η => M.flux (.ofReal R) h κ b η x) 4 (M.etaLaw (.ofReal R) h) :=
    (hJ R h h4 hR κ hκ hκθ b x).trans_lt ENNReal.ofReal_lt_top
  have hi4 (x : TorusSite M.N) := integral_pow_four_le hA0 (hm4 x) (hJ R h h4 hR κ hκ hκθ b x)
  have hi2 (x : TorusSite M.N) : Integrable (fun η => M.flux (.ofReal R) h κ b η x ^ 2) (M.etaLaw (.ofReal R) h) := ((hm4 x).mono_exponent (by norm_num)).integrable_sq
  have hpos (x : TorusSite M.N) : ∀ᵐ η ∂M.etaLaw (.ofReal R) h, 0 ≤ M.flux (.ofReal R) h κ b η x :=
    (((obsOrderSigns M hM _ h hL κ hκ).1 b hb0).2.1).mono fun η hη => hη.2 x
  refine ⟨hi2, ?_⟩
  rw [integral_finsetSum _ fun x _ => (hi2 x).const_mul _]
  simp only [integral_const_mul]
  -- the means of the flux
  set a := c₁ / 8 / R with ha
  have ha0 : 0 ≤ a := by positivity
  have hmass0 : 0 ≤ mass a (M.xi (.ofReal R)) := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hΞ0 x)
  have hmass : mass a (M.xi (.ofReal R)) ≤ C₂ * R ^ M.α := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans hΞ1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hΞ0 x)
    rw [ha, ← mul_div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    nlinarith [FiniteSet.torusNorm_nonneg x]
  have hmean : ∑ x, (Real.exp (c₁ / 8 * (torusNorm (x - x₀) / R)) * ∫ η, M.flux (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal R) h) ^ 2 ≤
      (C₂ * (M.θ * R ^ M.α)) ^ 2 * starNormSq (c₁ / 8) R x₀ b := by
    have h1 (x : TorusSite M.N) : (Real.exp (c₁ / 8 * (torusNorm (x - x₀) / R)) * ∫ η, M.flux (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal R) h) ^ 2 ≤
        M.θ ^ 2 * (Real.exp (a * torusNorm (x - x₀)) * (M.xi (.ofReal R) *ᵥ b) x) ^ 2 := by
      have h2 : 0 ≤ (M.xi (.ofReal R) *ᵥ b) x := Finset.sum_nonneg fun y _ => mul_nonneg ((hΞ0 (x - y)).trans_eq (isConv_xi M _ x y).symm) (hb0 y)
      have h3 := (integral_flux_le hM hL hκ hb0 x).trans (mul_le_mul_of_nonneg_right hκθ h2)
      have h5 : 0 ≤ ∫ η, M.flux (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal R) h := integral_nonneg_of_ae (hpos x)
      have e : c₁ / 8 * (torusNorm (x - x₀) / R) = a * torusNorm (x - x₀) := by rw [ha]; ring
      rw [e, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le h5) ((mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_) 2
      ring
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.mul_sum, starNormSq_eq]
    refine (mul_le_mul_of_nonneg_left (sum_sq_mulVec_le (isConv_xi M _) hΞ0 ha0 x₀ hb0) (sq_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hθ.le hmass0) ((mul_le_mul_of_nonneg_left hmass hθ.le).trans_eq (by ring)) 2) ?_
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  -- the bound with any `q > |b|_*²`
  set q₀ := starNormSq (c₁ / 8) R x₀ b with hq₀
  have hbq : sqNorm b ≤ q₀ := sqNorm_le (by positivity) hR0 x₀ b
  have hb' : 0 ≤ sqNorm b := Finset.sum_nonneg fun x _ => sq_nonneg _
  have key (q : ℝ) (hq : q₀ < q) : ∑ x with (2 : ℝ) ^ j * R < torusNorm (x - x₀), (1 + torusNorm (x - x₀) / R) ^ 8 * ∫ η, M.flux (.ofReal R) h κ b η x ^ 2 ∂M.etaLaw (.ofReal R) h ≤
      (C₂ ^ 2 * C₄ ^ 2 + D + C₁ ^ 4 * C₄ ^ 2 * D) * (R / M.s₀) ^ 5 * Real.exp (-(c₁ / 8 * (2 : ℝ) ^ j / 4)) * q := by
    have hq0 : 0 < q := (hb'.trans hbq).trans_lt hq
    have hτ : 0 < M.s₀⁻¹ ^ 3 * (R / M.s₀) ^ 2 * q := by positivity
    have hR3 : 0 < R ^ 3 := by positivity
    have h1 := tail_le (D := D) (j := j) (τ := √(M.s₀⁻¹ ^ 3 * (R / M.s₀) ^ 2 * q)) (L := C₁ ^ 4 * M.s₀⁻¹ ^ 6 * (M.θ * R ^ M.α) ^ 2 * q ^ 2) (P := (C₂ * (M.θ * R ^ M.α)) ^ 2 * q)
      (c := c₁ / 8) (by positivity) hR0 (Real.sqrt_pos.2 hτ) (by positivity) x₀ (m := fun x => ∫ η, M.flux (.ofReal R) h κ b η x ^ 2 ∂M.etaLaw (.ofReal R) h)
      (e := fun x => ∫ η, M.flux (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal R) h)
      (fun x t ht => by
        refine (integral_sq_le (hpos x) (hi1 x) (hi2 x) (hi4 x).1 ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        refine (hi4 x).2.trans ?_
        rw [hA4]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb' (hbq.trans hq.le) 2) (by positivity))
      (hmean.trans (mul_le_mul_of_nonneg_left hq.le (sq_nonneg _)))
      ((h16 M.N R x₀ (by linarith)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₂.le) hR3.le))
      ((h8 M.N R x₀ (by linarith)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD₁.le) hR3.le))
    rw [Real.sq_sqrt hτ.le] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_left (powers_le h0 hsR (by positivity) (hθR M hM R hsR) hq0 hD) (Real.exp_pos _).le)).trans_eq ?_
    ring
  have hZ : 0 < (C₂ ^ 2 * C₄ ^ 2 + D + C₁ ^ 4 * C₄ ^ 2 * D) * (R / M.s₀) ^ 5 * Real.exp (-(c₁ / 8 * (2 : ℝ) ^ j / 4)) := by positivity
  rw [← div_le_iff₀' hZ]
  exact le_of_forall_gt_imp_ge_of_dense fun q hq => (div_le_iff₀' hZ).2 (key q hq)

end Phi44Eps.Proofs
