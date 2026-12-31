module

public import Phi44.Proofs.S1314.Cubic.FieldMoments
public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow

/-!
# Moment and force exports on the tuned tori

Sections (S3) and (S4) are read using the stop at the tuned depth
and the coordinates of the supplied tuned flow.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- The sub-Gaussian and projected-force estimates at zero momentum
on the tuned tori, without reselecting any flow coordinates. -/
public theorem cubic_tuned_moments_force (hE : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ j ≤ M,
      let N := levelSide D.Q D.b M j
      let μ := T.law M j
      let Y := wave (0 : TorusSite N)
      let LY : TorusField N → ℂ := generator (flowEnergy D.b D.Q M (T.lam M) g j) Y
      let W := wickCube D.b j N (T.nu M j) (schedAt D.b M D.θ j) 0
      IsProbabilityMeasure μ ∧ (∀ i : TorusSite N, ∀ n : ℕ, MemLp (fun φ => φ i) n μ) ∧
      (∀ i : TorusSite N, (∫ φ, φ i ^ 4 ∂μ) ≤ (2 * C) ^ 4) ∧
      sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2) ∧
      sqNorm μ (perpPart μ Y (LY + ((T.nu M j ^ 2 * T.coup M j : ℝ) : ℂ) • W)) ≤
        ENNReal.ofReal ((C * T.coup M j ^ 2) ^ 2) := by
  obtain ⟨K₀, _, hr⟩ := hE
  obtain ⟨ρ, hr⟩ := hr.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hr, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos ho
  have : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb ho] with θ hθ
  intro Q Qpos hratio
  have : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T M hM j hj N μ Y LY W
  let s := Stop.last b θ M hM hb3 ho hratio.1
  obtain ⟨r, hCoords⟩ := T.isFlowCoords M hM
  have h := hg M s (T.lam M) (T.isTunedMass M hM) _ r _ hCoords j hj
  have hProb : IsProbabilityMeasure μ := h.1 j hj
  have : IsProbabilityMeasure (levelLaw b Q M (T.lam M) g j) := hProb
  have hm := h.2.2.1
  have hMom (i : TorusSite N) (n : ℕ) : MemLp (fun φ => φ i) n μ :=
    cubic_levelLaw_all_moments hm j hj i n
  dsimp only [N, μ] at hMom ⊢
  have hFour (i : TorusSite N) : (∫ φ, φ i ^ 4 ∂levelLaw b Q M (T.lam M) g j) ≤ (2 * C) ^ 4 := by
    have hh := (hm 4 (by norm_num)).1 j hj i
    change (∫⁻ φ, ‖φ i‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤ ENNReal.ofReal (C * Real.sqrt 4) at hh
    have hh' := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 4)
    rw [← ENNReal.rpow_mul] at hh'
    norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.rpow_ofNat] at hh'
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← ENNReal.ofReal_pow (by positivity)] at hh'
    have hI : Integrable (fun φ => φ i ^ 4) μ := by
      have hh := (hMom i 4).integrable_norm_pow'
      simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using hh
    have hInt : (∫ φ : TorusField N, φ i ^ 4 ∂μ) =
        (∫⁻ φ : TorusField N, ENNReal.ofReal (φ i ^ 4) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => by positivity) hI.aestronglyMeasurable
    have he (φ : TorusField N) : ‖φ i‖ₑ ^ (4 : ℕ) = ENNReal.ofReal (φ i ^ 4) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
        show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    have hEq : (∫⁻ φ : TorusField N, ‖φ i‖ₑ ^ (4 : ℕ) ∂μ) =
        ∫⁻ φ : TorusField N, ENNReal.ofReal (φ i ^ 4) ∂μ := lintegral_congr he
    have hbnd : (∫⁻ φ : TorusField N, ENNReal.ofReal (φ i ^ 4) ∂μ) ≤ ENNReal.ofReal ((C * 2) ^ 4) :=
      hEq ▸ hh'
    exact hInt.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbnd).trans_eq
      (by rw [ENNReal.toReal_ofReal (by positivity), mul_comm C]))
  have hw := h.2.2.2.1 (0 : TorusSite N)
  exact ⟨hProb, hMom, hFour, hw.2.2.2.2, hw.2.2.1⟩

end Phi44.Proofs
