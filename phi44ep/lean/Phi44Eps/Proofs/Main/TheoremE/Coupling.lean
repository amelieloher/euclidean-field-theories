module

public import Phi44Eps.Statements.S1314.GrowthRate
import Phi44Eps.Proofs.Main.TheoremE.Integrals
import Phi44Eps.Proofs.Main.TheoremE.Logs

/-!
# The exponents for one coupling

Paper `paper/phi44eps.tex`, lines 5426–5442, the proof of Theorem E for fixed `ε` and `g`. `Inputs K ε g ν` collects what Lemma 13.5, Propositions 14.4 and 14.5 and e.crit.ginv say at these numbers.
The constants may depend on `ε` and `g` here, since only limits of quotients of logarithms are proved.

* `Inputs.tendsto_exit`: `R_t → ∞`; `Inputs.tendsto_ratio`: `log R_t / log(1/|t|) → ν`, as `t → 0` from either side.
* `Inputs.limit_chi`, `Inputs.limit_heat`, `Inputs.limit_magnetisation`: the three limits at the masses `λ_t`, `λ_{-t}`.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Exponents

/-- The facts of Sections 8, 13 and 14 at fixed `ε`, `g`, with constants that may depend on `ε` and `g`. -/
structure Inputs (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) (ν : ℝ) : Prop where
  one_le : 1 ≤ K.Rstar
  nu_pos : 0 < ν
  heat_pos : 0 < 2 * (1 / ν) - 3
  ferro : ∃ t₀ > (0 : ℝ), ∀ s : ℝ, |s| ≤ t₀ → IsFerroParam g (-nearCriticalMass ε g s)
  growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, IsFerroParam g (-lam) → ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Icc K.Rstar R) →
    C⁻¹ * (R / r) ^ (1 / ν - η) ≤ response ε g lam R r ∧ response ε g lam R r ≤ C * (R / r) ^ (1 / ν + η)
  exit : ∃ t₀ > (0 : ℝ), ∀ t : ℝ, t ≠ 0 → |t| ≤ t₀ → K.Rstar < exitLength K.Rstar K.δ ε g t ∧
    ∀ s ∈ uIcc 0 t, WeakOn K ε g (nearCriticalMass ε g s) (Icc K.Rstar (exitLength K.Rstar K.δ ε g t))
  timing : ∃ t₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ t : ℝ, t ≠ 0 → |t| ≤ t₀ → ∀ R : ℝ, R = exitLength K.Rstar K.δ ε g t →
    c * |t| ^ (-(1 / 2 : ℝ)) ≤ R ∧
    IntervalIntegrable (fun s => response ε g (nearCriticalMass ε g s) R K.Rstar) volume 0 t ∧
    (∀ s ∈ uIcc 0 t, IntervalIntegrable (fun r => response ε g (nearCriticalMass ε g s) R r / r) volume K.Rstar R) ∧
    |∫ s in (0 : ℝ)..t, response ε g (nearCriticalMass ε g s) R K.Rstar| ≤ C ∧
    c ≤ |∫ s in (0 : ℝ)..t, (response ε g (nearCriticalMass ε g s) R K.Rstar + ∫ r in K.Rstar..R, response ε g (nearCriticalMass ε g s) R r / r)|
  chi : ∃ t₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ R : ℝ, R = exitLength K.Rstar K.δ ε g t →
    c * R ^ alphaExp ε ≤ (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ∧ (susceptibility ε g (nearCriticalMass ε g t) 0).toReal ≤ C * R ^ alphaExp ε
  magn : ∃ t₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ R : ℝ, R = exitLength K.Rstar K.δ ε g (-t) →
    c * R ^ (-((3 - alphaExp ε) / 2)) * runningCoupling ε g (nearCriticalMass ε g (-t)) R ^ (-(1 / 2 : ℝ)) ≤ spontMagnetisation ε g (nearCriticalMass ε g (-t)) ∧
    spontMagnetisation ε g (nearCriticalMass ε g (-t)) ≤ C * R ^ (-((3 - alphaExp ε) / 2)) * runningCoupling ε g (nearCriticalMass ε g (-t)) R ^ (-(1 / 2 : ℝ))
  coupling : ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ lam R : ℝ, IsFerroParam g (-lam) → K.Rstar ≤ R → WeakOn K ε g lam (Icc K.Rstar R) →
    a ≤ runningCoupling ε g lam R ∧ runningCoupling ε g lam R ≤ b
  heat : ∃ t₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ lam Rt : ℝ, lam = nearCriticalMass ε g t → Rt = exitLength K.Rstar K.δ ε g t →
    IntervalIntegrable (fun R => R ^ (-(3 : ℝ)) * response ε g lam R K.Rstar ^ 2 / R) volume K.Rstar Rt ∧
    C⁻¹ * ∫ R in K.Rstar..Rt, R ^ (-(3 : ℝ)) * response ε g lam R K.Rstar ^ 2 / R ≤ specificHeat ε g lam ∧
    specificHeat ε g lam ≤ C * ∫ R in K.Rstar..Rt, R ^ (-(3 : ℝ)) * response ε g lam R K.Rstar ^ 2 / R

private theorem eventually_small {t₀ : ℝ} (ht₀ : 0 < t₀) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| ≤ t₀ := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) ht₀)] with t h1 h2
  exact ⟨h1, by simpa using h2⟩

private theorem eventually_small_pos {t₀ : ℝ} (ht₀ : 0 < t₀) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t₀ := Ioc_mem_nhdsGT ht₀

private theorem tendsto_neg_punctured : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-0)) := tendsto_neg 0
    rw [neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.2 (ne_of_gt ht)

private theorem tendsto_punctured : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_id.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)

namespace Inputs

variable {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {ν : ℝ}

/-- `R_t → ∞` as `t → 0`, in the form `log R_t → ∞`. -/
theorem tendsto_exit (H : Inputs K ε g ν) : Tendsto (fun t => Real.log (exitLength K.Rstar K.δ ε g t)) (𝓝[≠] 0) atTop := by
  obtain ⟨t₀, ht₀, c, hc, C, h⟩ := H.timing
  have h1 : Tendsto (fun t : ℝ => Real.log c + -(1 / 2) * Real.log |t|) (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atBot_of_neg (by norm_num) ?_)
    simpa only [Real.log_abs] using Real.tendsto_log_nhdsNE_zero
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_small ht₀] with t ⟨ht, ht'⟩
  have h2 := (h t ht ht' _ rfl).1
  have h3 : 0 < |t| := abs_pos.2 ht
  have h4 := Real.rpow_pos_of_pos h3 (-(1 / 2 : ℝ))
  have h5 := Real.log_le_log (mul_pos hc h4) h2
  rwa [Real.log_mul hc.ne' h4.ne', Real.log_rpow h3] at h5

/-- `log R_t / log(1/|t|) → ν` as `t → 0` from either side (lines 5429–5434). -/
theorem tendsto_ratio (H : Inputs K ε g ν) :
    Tendsto (fun t => Real.log (exitLength K.Rstar K.δ ε g t) / Real.log (1 / |t|)) (𝓝[≠] 0) (𝓝 ν) := by
  have hr : 0 < K.Rstar := one_pos.trans_le H.one_le
  have ha : 0 < 1 / ν := one_div_pos.2 H.nu_pos
  have key : Tendsto (fun t => Real.log (1 / |t|) / Real.log (exitLength K.Rstar K.δ ε g t)) (𝓝[≠] 0) (𝓝 (1 / ν)) := by
    refine tendsto_div_of_slack one_pos H.tendsto_exit fun η hη _ => ?_
    obtain ⟨B, hB, hgr⟩ := H.growth (η / 2) (half_pos hη)
    obtain ⟨t₁, ht₁, hf⟩ := H.ferro
    obtain ⟨t₂, ht₂, he⟩ := H.exit
    obtain ⟨t₃, ht₃, c, hc, C, ht⟩ := H.timing
    set B' := B * (1 + 1 / (η / 2)) with hB'
    have hB'0 : 0 < B' := by positivity
    refine ⟨|Real.log (B⁻¹ * K.Rstar ^ (-(1 / ν - η / 2)) / (|C| + 1))| + |Real.log (B' * K.Rstar ^ (-(1 / ν + η)) / c)|, ?_⟩
    filter_upwards [eventually_small ht₁, eventually_small ht₂, eventually_small ht₃] with t ⟨h0, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
    obtain ⟨hR, hw⟩ := he t h0 h2
    obtain ⟨-, i1, i2, b1, b2⟩ := ht t h0 h3 _ rfl
    generalize exitLength K.Rstar K.δ ε g t = R at hR hw i1 i2 b1 b2
    have hR0 : 0 < R := hr.trans hR
    have habs : 0 < |t| := abs_pos.2 h0
    have hs' : ∀ s ∈ uIcc 0 t, |s| ≤ t₁ := fun s hs => by
      have h4 := abs_sub_left_of_mem_uIcc hs
      rw [sub_zero, sub_zero] at h4
      exact h4.trans h1
    obtain ⟨k1, k2⟩ := exit_timing (θ := fun s r => response ε g (nearCriticalMass ε g s) R r) hr hR.le (half_pos hη) ha hB
      (fun s hs r hr' => hgr _ (hf s (hs' s hs)) r R hr'.1 hr'.2 (hw s hs)) i1 i2 b1 b2
    have hdiv (p : ℝ) : (R / K.Rstar) ^ p = R ^ p * K.Rstar ^ (-p) := by rw [Real.div_rpow hR0.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
    rw [mul_div_cancel₀ η two_ne_zero, ← hB', hdiv] at k2
    rw [hdiv] at k1
    refine log_of_power_bounds (by positivity) hR0 ?_ ?_
    · have h5 : R ^ (1 / ν - η) ≤ R ^ (1 / ν - η / 2) := Real.rpow_le_rpow_of_exponent_le (H.one_le.trans hR.le) (by linarith)
      rw [le_div_iff₀ habs, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      calc B⁻¹ * K.Rstar ^ (-(1 / ν - η / 2)) * R ^ (1 / ν - η) * |t| ≤ B⁻¹ * K.Rstar ^ (-(1 / ν - η / 2)) * R ^ (1 / ν - η / 2) * |t| := by gcongr
        _ = |t| * (B⁻¹ * (R ^ (1 / ν - η / 2) * K.Rstar ^ (-(1 / ν - η / 2)))) := by ring
        _ ≤ |C| + 1 := by linarith [le_abs_self C]
    · rw [div_le_iff₀ habs, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hc]
      exact k2.trans_eq (by ring)
  have h := key.inv₀ ha.ne'
  rw [one_div, inv_inv] at h
  exact h.congr fun t => by rw [inv_div]

/-- A quantity that is a power of the exit length up to an arbitrarily small error in the exponent, at `t ↓ 0`. -/
private theorem limit_of_slack (H : Inputs K ε g ν) {u : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝[≠] 0)) (hu' : ∀ t > 0, |u t| = t) {y : ℝ → ℝ} {κ η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η : ℝ, 0 < η → η < η₀ → ∃ d : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |Real.log (y t) - κ * Real.log (exitLength K.Rstar K.δ ε g (u t))| ≤ η * Real.log (exitLength K.Rstar K.δ ε g (u t)) + d) :
    Tendsto (fun t => Real.log (y t) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (κ * ν)) := by
  have hX := H.tendsto_exit.comp hu
  have h1 := (tendsto_div_of_slack hη₀ hX h).mul (H.tendsto_ratio.comp hu)
  refine h1.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0, self_mem_nhdsWithin] with t ht ht0
  simp only [Function.comp_apply] at ht ⊢
  rw [hu' t ht0]
  exact div_mul_div_cancel₀ ht.ne'

/-- `log χ(λ_t)/log(1/t) → αν` as `t ↓ 0`. -/
theorem limit_chi (H : Inputs K ε g ν) :
    Tendsto (fun t => Real.log (susceptibility ε g (nearCriticalMass ε g t) 0).toReal / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (alphaExp ε * ν)) := by
  obtain ⟨t₀, ht₀, c, hc, C, h⟩ := H.chi
  obtain ⟨t₂, ht₂, he⟩ := H.exit
  refine H.limit_of_slack tendsto_punctured (fun t ht => abs_of_pos ht) one_pos fun η hη _ => ⟨|Real.log c| + |Real.log C|, ?_⟩
  filter_upwards [eventually_small_pos ht₀, eventually_small_pos ht₂] with t ⟨h0, h1⟩ ⟨_, h2⟩
  have hR := H.one_le.trans (he t h0.ne' (by rwa [abs_of_pos h0])).1.le
  obtain ⟨b1, b2⟩ := h t h0 h1 _ rfl
  have h3 := log_of_power_bounds (y := (susceptibility ε g (nearCriticalMass ε g t) 0).toReal) (κ := alphaExp ε) (η := 0) hc (one_pos.trans_le hR)
    (by rwa [sub_zero]) (by rwa [add_zero])
  have h4 := mul_nonneg hη.le (Real.log_nonneg hR)
  linarith

/-- `log M(λ_{-t})/log(1/t) → -((3-α)/2)ν` as `t ↓ 0`. -/
theorem limit_magnetisation (H : Inputs K ε g ν) :
    Tendsto (fun t => Real.log (spontMagnetisation ε g (nearCriticalMass ε g (-t))) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (-((3 - alphaExp ε) / 2) * ν)) := by
  obtain ⟨t₀, ht₀, c, hc, C, h⟩ := H.magn
  obtain ⟨t₁, ht₁, hf⟩ := H.ferro
  obtain ⟨t₂, ht₂, he⟩ := H.exit
  obtain ⟨a, ha, b, hab⟩ := H.coupling
  refine H.limit_of_slack tendsto_neg_punctured (fun t ht => by rw [abs_neg, abs_of_pos ht]) one_pos fun η hη _ =>
    ⟨|Real.log (c * b ^ (-(1 / 2 : ℝ)))| + |Real.log (|C| * a ^ (-(1 / 2 : ℝ)))|, ?_⟩
  filter_upwards [eventually_small_pos ht₀, eventually_small_pos ht₁, eventually_small_pos ht₂] with t ⟨h0, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
  have habs : |-t| = t := by rw [abs_neg, abs_of_pos h0]
  obtain ⟨hR', hw⟩ := he (-t) (neg_ne_zero.2 h0.ne') (by rwa [habs])
  have hR := H.one_le.trans hR'.le
  obtain ⟨g1, g2⟩ := hab _ _ (hf (-t) (by rwa [habs])) hR'.le (hw _ right_mem_uIcc)
  obtain ⟨b1, b2⟩ := h t h0 h1 _ rfl
  have hR0 := one_pos.trans_le hR
  have hg0 := ha.trans_le g1
  have hb0 := hg0.trans_le g2
  have hp := Real.rpow_pos_of_pos hR0 (-((3 - alphaExp ε) / 2))
  have m1 := Real.rpow_le_rpow_of_nonpos hg0 g2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have m2 := Real.rpow_le_rpow_of_nonpos ha g1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h5 := log_of_power_bounds (y := spontMagnetisation ε g (nearCriticalMass ε g (-t))) (κ := -((3 - alphaExp ε) / 2)) (η := 0)
    (c := c * b ^ (-(1 / 2 : ℝ))) (C := |C| * a ^ (-(1 / 2 : ℝ))) (by positivity) hR0
    (by
      rw [sub_zero, mul_right_comm]
      exact (mul_le_mul_of_nonneg_left m1 (by positivity)).trans b1)
    (by
      rw [add_zero, mul_right_comm]
      exact b2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hp.le) m2 (Real.rpow_nonneg hg0.le _) (by positivity)))
  have h4 := mul_nonneg hη.le (Real.log_nonneg hR)
  linarith

/-- `log p''(λ_t)/log(1/t) → 2 - 3ν` as `t ↓ 0`, and `p''(λ_t) > 0` for small `t > 0` (lines 5436–5441). -/
theorem limit_heat (H : Inputs K ε g ν) :
    Tendsto (fun t => Real.log (specificHeat ε g (nearCriticalMass ε g t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (2 - 3 * ν)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < specificHeat ε g (nearCriticalMass ε g t) := by
  have hr : 0 < K.Rstar := one_pos.trans_le H.one_le
  have hη₀ := H.heat_pos
  obtain ⟨t₀, ht₀, A, hA, h⟩ := H.heat
  obtain ⟨t₁, ht₁, hf⟩ := H.ferro
  obtain ⟨t₂, ht₂, he⟩ := H.exit
  have key : ∀ η : ℝ, 0 < η → η < 2 * (1 / ν) - 3 → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < exitLength K.Rstar K.δ ε g t ∧
      c * exitLength K.Rstar K.δ ε g t ^ (2 * (1 / ν) - 3 - η) ≤ specificHeat ε g (nearCriticalMass ε g t) ∧
      specificHeat ε g (nearCriticalMass ε g t) ≤ C * exitLength K.Rstar K.δ ε g t ^ (2 * (1 / ν) - 3 + η) := by
    intro η hη hη'
    obtain ⟨B, hB, hgr⟩ := H.growth (η / 2) (half_pos hη)
    obtain ⟨c, hc, C, hI⟩ := heat_integral (a := 1 / ν) hr (half_pos hη) (by linarith) hB
    refine ⟨A⁻¹ * c, by positivity, A * C, ?_⟩
    filter_upwards [eventually_small_pos ht₀, eventually_small_pos ht₁, eventually_small_pos ht₂,
      (H.tendsto_exit.comp tendsto_punctured).eventually_ge_atTop (Real.log (2 * K.Rstar))] with t ⟨h0, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ h4
    have habs := abs_of_pos h0
    obtain ⟨hR, hw⟩ := he t h0.ne' (by rwa [habs])
    obtain ⟨i1, b1, b2⟩ := h t h0 h1 _ _ rfl rfl
    have hR0 := hr.trans hR
    have hT := (Real.log_le_log_iff (by positivity) hR0).1 h4
    obtain ⟨c1, c2⟩ := hI (fun ρ => response ε g (nearCriticalMass ε g t) ρ K.Rstar) _ hT
      (fun ρ hρ => hgr _ (hf t (by rwa [habs])) _ ρ le_rfl hρ.1 ((hw t right_mem_uIcc).mono (Icc_subset_Icc_right hρ.2))) i1
    rw [mul_div_cancel₀ η two_ne_zero] at c1 c2
    refine ⟨hR0, ?_, ?_⟩
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left c1 (by positivity)).trans b1
    · rw [mul_assoc]
      exact b2.trans (mul_le_mul_of_nonneg_left c2 hA.le)
  constructor
  · have e : 2 - 3 * ν = (2 * (1 / ν) - 3) * ν := by
      have := H.nu_pos.ne'
      field_simp
    rw [e]
    refine H.limit_of_slack tendsto_punctured (fun t ht => abs_of_pos ht) hη₀ fun η hη hη' => ?_
    obtain ⟨c, hc, C, hk⟩ := key η hη hη'
    exact ⟨_, hk.mono fun t ht => log_of_power_bounds hc ht.1 ht.2.1 ht.2.2⟩
  · obtain ⟨c, hc, C, hk⟩ := key ((2 * (1 / ν) - 3) / 2) (half_pos hη₀) (half_lt_self hη₀)
    exact hk.mono fun t ht => (mul_pos hc (Real.rpow_pos_of_pos ht.1 _)).trans_le ht.2.1

end Inputs

end Phi44Eps.Proofs.Exponents
