module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Proofs.S1314.PressureComparison.Legendre
import Mathlib.Data.EReal.Operations

/-!
# The bounds of `ψ` from those of the pressures

Paper `paper/phi44eps.tex`, lines 4727–4750 and 4757–4785: the four assertions of Lemma 13.2 from

* the bounds e.magn.fprime (`GainProfile`) for `f = pressureGain`,
* the two inequalities behind e.magn.sandwich for the pressure `F` without cutoff: `f(k') + ½d₁m(k')² + (k-k')m(k') ≤ F(k)` for `k' > 0`, and `F(k) ≤ f(k') + ½d₁v(k)² + (k-k')v(k) + C₁`.

The value `w = 0` is the limit `k' ↓ 0` of the first of them.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PressureComparison

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The Legendre transform where the supremum is attained. -/
private theorem conjugate_eq {w k₀ : ℝ} (hk₀ : 0 ≤ k₀) (h : ∀ k, 0 ≤ k → k * w - pressureGain ε g lam R k ≤ k₀ * w - pressureGain ε g lam R k₀) :
    pressureConjugate ε g lam R w = ((k₀ * w - pressureGain ε g lam R k₀ : ℝ) : EReal) :=
  le_antisymm (iSup_le fun k => EReal.coe_le_coe_iff.2 (h k.1 k.2)) (le_pressureConjugate ε g lam R w hk₀)

private theorem meanField_le {w a : ℝ} (h : ((a : ℝ) : EReal) ≤ pressureConjugate ε g lam R w) :
    meanFieldFunction ε g lam R w ≤ ((cutMass ε 1 / 2 * w ^ 2 - a : ℝ) : EReal) := by
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl h

private theorem le_meanField {w a : ℝ} (h : pressureConjugate ε g lam R w ≤ ((a : ℝ) : EReal)) :
    ((cutMass ε 1 / 2 * w ^ 2 - a : ℝ) : EReal) ≤ meanFieldFunction ε g lam R w := by
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl h

variable {m : ℝ → ℝ} {X G C : ℝ}

/-- For small `Gw²`: the value of the Legendre transform, its bounds, and the first inequality of e.magn.sandwich. -/
private theorem attained (H : GainProfile (pressureGain ε g lam R) m X G C) {F : ℝ → ℝ}
    (hlow : ∀ k k', 0 ≤ k → 0 < k' → pressureGain ε g lam R k' + cutMass ε 1 / 2 * m k' ^ 2 + (k - k') * m k' ≤ F k) {w : ℝ} (hw : 0 ≤ w) (hGw : 8 * X * G * w ^ 2 ≤ 1) :
    ∃ S : ℝ, pressureConjugate ε g lam R w = S ∧ w ^ 2 / (2 * X) + G / 4 * w ^ 4 - C / (6 * X ^ 6) * G ^ 2 * w ^ 6 ≤ S ∧
      S ≤ w ^ 2 / (2 * X) + G / 4 * w ^ 4 + 8 * X * G ^ 2 * w ^ 6 ∧ ∀ k, 0 ≤ k → k * w + (cutMass ε 1 / 2 * w ^ 2 - S) ≤ F k := by
  rcases hw.eq_or_lt with rfl | hw
  · refine ⟨0, ?_, by simp, by simp, fun k hk => ?_⟩
    · rw [conjugate_eq le_rfl fun k hk => ?_, pressureGain_zero, mul_zero, sub_zero]
      rw [pressureGain_zero]
      linarith [H.nonneg hk]
    · have hm : Tendsto m (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun k' => X * k') (𝓝[>] 0) (𝓝 0) := by
          have h : Continuous fun k' : ℝ => X * k' := by fun_prop
          simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with k' hk' using H.mean_nonneg k' hk'
        · filter_upwards [self_mem_nhdsWithin] with k' hk' using H.upper k' hk'
      have hf : Tendsto (pressureGain ε g lam R) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (H.cont 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        rwa [H.zero] at h1
      have hk' : Tendsto (fun k' : ℝ => k - k') (𝓝[>] 0) (𝓝 (k - 0)) := ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 := (hf.add ((hm.pow 2).const_mul (cutMass ε 1 / 2))).add (hk'.mul hm)
      have h3 := le_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with k' hk' using hlow k k' hk hk')
      simpa using h3
  · obtain ⟨k₀, hk0, hm, hmax, hle⟩ := H.exists_max hw hGw
    refine ⟨_, conjugate_eq hk0.le hmax, (H.value_lower hw.le).trans (hmax _ (div_nonneg hw.le H.X_pos.le)), hle, fun k hk => ?_⟩
    have h1 := hlow k k₀ hk hk0
    rw [hm] at h1
    linarith

/-- The four assertions of Lemma 13.2. -/
theorem comparison (H : GainProfile (pressureGain ε g lam R) m X G C) (hη : massExcess ε g lam R = cutMass ε 1 - 1 / X) {F v : ℝ → ℝ} {C₁ C₂ c : ℝ}
    (hlow : ∀ k k', 0 ≤ k → 0 < k' → pressureGain ε g lam R k' + cutMass ε 1 / 2 * m k' ^ 2 + (k - k') * m k' ≤ F k)
    (hup : ∀ k k', 0 ≤ k → 0 ≤ k' → F k ≤ pressureGain ε g lam R k' + cutMass ε 1 / 2 * v k ^ 2 + (k - k') * v k + C₁)
    (hc : 0 < c) (h1 : C / (6 * X ^ 6) ≤ C₂) (h2 : 8 * X ≤ C₂) (h3 : C₂ * c ^ 2 ≤ 1 / 8) (h4 : C₁ ≤ C₂) :
    (∀ w : ℝ, 0 ≤ w → meanFieldFunction ε g lam R w ≤ ((massExcess ε g lam R / 2 * w ^ 2 : ℝ) : EReal)) ∧
    (∀ w : ℝ, 0 ≤ w → G * w ^ 2 ≤ c ^ 2 → ∃ p : ℝ, meanFieldFunction ε g lam R w = p ∧
      |p - massExcess ε g lam R / 2 * w ^ 2 + G / 4 * w ^ 4| ≤ min (C₂ * G ^ 2 * w ^ 6) (G / 8 * w ^ 4)) ∧
    (∀ w : ℝ, 0 ≤ w → c ^ 2 ≤ G * w ^ 2 → meanFieldFunction ε g lam R w ≤ ((1 / 2 * (massExcess ε g lam R - c ^ 2 / 4) * w ^ 2 : ℝ) : EReal)) ∧
    ∀ k w : ℝ, 0 ≤ k → 0 ≤ w → G * w ^ 2 ≤ c ^ 2 →
      ((k * w : ℝ) : EReal) + meanFieldFunction ε g lam R w ≤ ((k * v k + C₂ : ℝ) : EReal) + meanFieldFunction ε g lam R (v k) := by
  have hX := H.X_pos
  have hG := H.G_nonneg
  have hGw {w : ℝ} (h : G * w ^ 2 ≤ c ^ 2) : 8 * X * G * w ^ 2 ≤ 1 := by
    calc 8 * X * G * w ^ 2 = 8 * X * (G * w ^ 2) := by ring
      _ ≤ C₂ * c ^ 2 := mul_le_mul h2 h (by positivity) ((by positivity : 0 ≤ 8 * X).trans h2)
      _ ≤ 1 := by linarith
  have eη (w : ℝ) : massExcess ε g lam R / 2 * w ^ 2 = cutMass ε 1 / 2 * w ^ 2 - w ^ 2 / (2 * X) := by
    rw [hη]
    field_simp
  refine ⟨fun w hw => ?_, fun w hw h => ?_, fun w hw h => ?_, fun k w hk hw h => ?_⟩
  · rw [eη]
    exact meanField_le ((EReal.coe_le_coe_iff.2 (H.value_quadratic hw)).trans (le_pressureConjugate ε g lam R w (div_nonneg hw hX.le)))
  · obtain ⟨S, hS, hl, hu, -⟩ := attained H hlow hw (hGw h)
    refine ⟨_, meanFieldFunction_eq_coe hS, ?_⟩
    have hq : 0 ≤ G ^ 2 * w ^ 6 := by positivity
    have i1 : C / (6 * X ^ 6) * G ^ 2 * w ^ 6 ≤ C₂ * G ^ 2 * w ^ 6 := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hq
    have i2 : 8 * X * G ^ 2 * w ^ 6 ≤ C₂ * G ^ 2 * w ^ 6 := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2 hq
    have h5 : |cutMass ε 1 / 2 * w ^ 2 - S - massExcess ε g lam R / 2 * w ^ 2 + G / 4 * w ^ 4| ≤ C₂ * G ^ 2 * w ^ 6 := by
      rw [eη]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine le_min h5 (h5.trans ?_)
    calc C₂ * G ^ 2 * w ^ 6 = C₂ * (G * w ^ 2) * (G * w ^ 4) := by ring
      _ ≤ C₂ * c ^ 2 * (G * w ^ 4) := by
        have : 0 ≤ C₂ := (by positivity : 0 ≤ 8 * X).trans h2
        gcongr
      _ ≤ 1 / 8 * (G * w ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = G / 8 * w ^ 4 := by ring
  · have h5 := H.value_far hc ((mul_le_mul_of_nonneg_right h1 (sq_nonneg c)).trans h3) hw h
    have e : 1 / 2 * (massExcess ε g lam R - c ^ 2 / 4) * w ^ 2 = cutMass ε 1 / 2 * w ^ 2 - 1 / 2 * (1 / X + c ^ 2 / 4) * w ^ 2 := by
      rw [hη]
      ring
    rw [e]
    exact meanField_le ((EReal.coe_le_coe_iff.2 h5).trans (le_pressureConjugate ε g lam R w (div_nonneg hw hX.le)))
  · obtain ⟨S, hS, -, -, hF⟩ := attained H hlow hw (hGw h)
    rw [meanFieldFunction_eq_coe hS, ← EReal.coe_add]
    have h5 : pressureConjugate ε g lam R (v k) ≤ ((cutMass ε 1 / 2 * v k ^ 2 + k * v k + C₁ - F k : ℝ) : EReal) := by
      refine iSup_le fun k' => EReal.coe_le_coe_iff.2 ?_
      have := hup k k'.1 hk k'.2
      linarith
    refine le_trans ?_ (add_le_add le_rfl (le_meanField h5))
    rw [← EReal.coe_add]
    refine EReal.coe_le_coe_iff.2 ?_
    have := hF k hk
    linarith

end Phi44Eps.Proofs.PressureComparison
