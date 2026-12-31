module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Proofs.S1314.SpecificHeat.RateBounds
import Phi44Eps.Proofs.S1314.GrowthRate.Basic

/-!
# The integral of `R^{-3} θ_R² / R`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 5 (line 5412). Since `c R/R_* ≤ θ_R ≤ C (R/R_*)^{7/4}`, the integrand is bounded on bounded intervals from above and from below. So the integral is at least a constant, and the part over
`[R_*, C_g R_*]` is at most a multiple of the part over the other lengths.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

private theorem integral_bounds {c C r₀ x : ℝ} (hc : 0 < c) (hr : 0 < r₀) (hx : r₀ ≤ x) : ∃ b > (0 : ℝ), ∃ U : ℝ, 0 ≤ U ∧ ∀ (θ : ℝ → ℝ) (T : ℝ), 2 * x ≤ T →
    (∀ R ∈ Icc r₀ T, c * (R / r₀) ≤ θ R ∧ θ R ≤ C * (R / r₀) ^ (7 / 4 : ℝ)) → ContinuousOn (fun R => R ^ (-(3 : ℝ)) * θ R ^ 2 / R) (Icc r₀ T) →
      b ≤ ∫ R in Ioo x T, R ^ (-(3 : ℝ)) * θ R ^ 2 / R ∧ ∫ R in Ioo r₀ T, R ^ (-(3 : ℝ)) * θ R ^ 2 / R ≤ U + ∫ R in Ioo x T, R ^ (-(3 : ℝ)) * θ R ^ 2 / R := by
  have hx0 : 0 < x := hr.trans_le hx
  set β := (2 * x) ^ (-(3 : ℝ)) * c ^ 2 / (2 * x) with hβ
  set γ := r₀ ^ (-(3 : ℝ)) * (|C| * (x / r₀) ^ (7 / 4 : ℝ)) ^ 2 / r₀ with hγ
  have hβ0 : 0 < β := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  refine ⟨β * x, by positivity, γ * (x - r₀), mul_nonneg hγ0 (by linarith), fun θ T hT hθ hcont => ?_⟩
  set w : ℝ → ℝ := fun R => R ^ (-(3 : ℝ)) * θ R ^ 2 / R with hw
  have hi : IntegrableOn w (Icc r₀ T) := hcont.integrableOn_Icc
  have hw0 (R : ℝ) (hR : 0 < R) : 0 ≤ w R := div_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _)) hR.le
  have hθ0 {R : ℝ} (hR : R ∈ Icc r₀ T) : c ≤ θ R := by
    have h1 : 1 ≤ R / r₀ := (one_le_div hr).2 hR.1
    nlinarith [(hθ R hR).1]
  constructor
  · calc β * x = ∫ _R in Ioo x (2 * x), β := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
          ring
      _ ≤ ∫ R in Ioo x (2 * x), w R := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set fun R hR => ⟨hx.trans hR.1.le, hR.2.le.trans hT⟩) measurableSet_Ioo fun R hR => ?_
          have hR0 : 0 < R := hx0.trans hR.1
          have h1 := hθ0 ⟨hx.trans hR.1.le, hR.2.le.trans hT⟩
          refine div_le_div₀ (hw0 R hR0 |> fun _ => by positivity) (mul_le_mul ?_ (pow_le_pow_left₀ hc.le h1 2) (by positivity) (by positivity)) hR0 hR.2.le
          exact Real.rpow_le_rpow_of_nonpos hR0 hR.2.le (by norm_num)
      _ ≤ _ := setIntegral_mono_set (hi.mono_set fun R hR => ⟨hx.trans hR.1.le, hR.2.le⟩) ((ae_restrict_mem measurableSet_Ioo).mono fun R hR => hw0 R (hx0.trans hR.1))
          (Ioo_subset_Ioo_right hT).eventuallyLE
  · have hsplit : Ioo r₀ T = Ioc r₀ x ∪ Ioo x T := (Ioc_union_Ioo_eq_Ioo hx (by linarith)).symm
    rw [hsplit, setIntegral_union (disjoint_left.2 fun R h1 h2 => absurd h1.2 (not_le.2 h2.1)) measurableSet_Ioo (hi.mono_set fun R hR => ⟨hR.1.le, hR.2.trans (by linarith)⟩)
      (hi.mono_set fun R hR => ⟨hx.trans hR.1.le, hR.2.le⟩)]
    refine add_le_add_left ?_ _
    calc ∫ R in Ioc r₀ x, w R ≤ ∫ _R in Ioc r₀ x, γ := by
          refine setIntegral_mono_on (hi.mono_set fun R hR => ⟨hR.1.le, hR.2.trans (by linarith)⟩) (integrableOn_const (by simp)) measurableSet_Ioc fun R hR => ?_
          have hR0 : 0 < R := hr.trans hR.1
          have hRm : R ∈ Icc r₀ T := ⟨hR.1.le, hR.2.trans (by linarith)⟩
          have h1 : θ R ≤ |C| * (x / r₀) ^ (7 / 4 : ℝ) := (hθ R hRm).2.trans (mul_le_mul (le_abs_self C)
            (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hR.2 hr.le) (by norm_num)) (by positivity) (abs_nonneg _))
          refine div_le_div₀ (by positivity) (mul_le_mul ?_ (pow_le_pow_left₀ (hc.le.trans (hθ0 hRm)) h1 2) (sq_nonneg _) (by positivity)) hr hR.1.le
          exact Real.rpow_le_rpow_of_nonpos hr hR.1.le (by norm_num)
      _ = γ * (x - r₀) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hx, smul_eq_mul]
          ring

/-- **The integral of the statement**: it is bounded from below, and the part near `R_*` is absorbed. -/
theorem exists_heat_integral : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => 1 ≤ K.Rstar ∧ ∃ εstar > (0 : ℝ), ∀ x : ℝ, K.Rstar ≤ x → ∃ b > (0 : ℝ), ∃ U : ℝ, 0 ≤ U ∧
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ T : ℝ, 2 * x ≤ T → WeakOn K ε g lam (Icc K.Rstar T) →
      ContinuousOn (heatRate ε g lam K.Rstar) (Icc K.Rstar T) ∧ b ≤ ∫ R in Ioo x T, heatRate ε g lam K.Rstar R ∧
        ∫ R in Ioo K.Rstar T, heatRate ε g lam K.Rstar R ≤ U + ∫ R in Ioo x T, heatRate ε g lam K.Rstar R := by
  filter_upwards [GrowthRate.exists_response] with Cw ⟨c, hc, C, h⟩
  refine (h.and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ ⟨⟨εstar, hε, h1⟩, _, _, hR1⟩ => ⟨hR1, εstar, hε, fun x hx => ?_⟩
  have hr : 0 < K.Rstar := by linarith
  obtain ⟨b, hb, U, hU, H⟩ := integral_bounds (C := C) hc hr hx
  refine ⟨b, hb, U, hU, fun ε hε0 hε1 g lam hg T hT hw => ?_⟩
  have key (R : ℝ) (hR : R ∈ Icc K.Rstar T) := h1 ε hε0 hε1 g lam hg K.Rstar R le_rfl hR.1 fun S hS => hw S ⟨hS.1, hS.2.trans hR.2⟩
  have hθ : ContinuousOn (fun R => response ε g lam R K.Rstar) (Icc K.Rstar T) := by
    have h2 : ContinuousOn (fun R => Real.exp (Real.log (response ε g lam R K.Rstar))) (Icc K.Rstar T) := fun R hR => (key R hR).2.2.2.2.1.rexp.continuousWithinAt
    exact h2.congr fun R hR => (Real.exp_log (key R hR).1).symm
  have hcont : ContinuousOn (heatRate ε g lam K.Rstar) (Icc K.Rstar T) := by
    unfold heatRate
    refine ((continuousOn_id.rpow_const fun R hR => .inl (hr.trans_le hR.1).ne').mul (hθ.pow 2)).div continuousOn_id fun R hR => (hr.trans_le hR.1).ne'
  exact ⟨hcont, H (fun R => response ε g lam R K.Rstar) T hT (fun R hR => (key R hR).2.2.2.2.2) hcont⟩

end Phi44Eps.Proofs.SpecificHeat
