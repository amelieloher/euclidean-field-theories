module

public import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The affine coefficient as a real quadratic limit

This limit isolates the coefficient preserved by the Schur quotient in L2328.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftSchur

open FreeStep

@[expose] def axisMomentum (t : ℝ) : Fin 2 → ℂ := ![(t : ℂ), 0]

theorem axisMomentum_norm (t : ℝ) : ‖axisMomentum t‖ = |t| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    fin_cases i <;> simp [axisMomentum, Real.norm_eq_abs]
  · simpa [axisMomentum, Real.norm_eq_abs] using norm_le_pi_norm (axisMomentum t) 0

private theorem axisMomentum_square (t : ℝ) :
    momentumSquare (axisMomentum t) = (t : ℂ) ^ 2 := by
  simp [momentumSquare, axisMomentum, Fin.sum_univ_two]

theorem quadraticLimit {κ : Lattice → ℝ} {h : ℝ} (hh : 0 < h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (ht : ∀ x, κ (quarterTurn x) = κ x) (hz : (∑' x, κ x) = 0) :
    Tendsto (fun t : ℝ => waveSymbol κ (axisMomentum t) / (t : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 (driftAffine κ : ℂ)) := by
  let B := (driftStripNorm κ h).toReal
  have he := even_of_turn ht
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hnorm : driftStripNorm κ h ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_toReal (stripNorm_finite hh hs he)]
  obtain ⟨M₂, _, hm₂⟩ := stripMomentBound hh 2
  obtain ⟨M₄, _, hm₄⟩ := stripMomentBound hh 4
  have hn (x : Lattice) : 0 ≤ latticeSize x :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have H₀ : Summable (fun x => |κ x|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hh.le (hn x)))
  have H₂ := (hm₂ hB hs he hnorm).1.of_nonneg_of_le
    (g := fun x => |κ x| * latticeSize x ^ 2) (fun _ => by positivity)
    (fun x => by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg (by positivity) (hn x))))
  obtain ⟨H₄, h₄⟩ := hm₄ hB hs he hnorm
  obtain ⟨_, _, hcos, _⟩ := stripKernel hh hs he
  have hest : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ‖waveSymbol κ (axisMomentum t) / (t : ℂ) ^ 2 - (driftAffine κ : ℂ)‖ ≤
        M₄ * B * |t| ^ 2 := by
    have ha : ∀ᶠ t : ℝ in 𝓝 0, |t| < h / 4 :=
      Metric.eventually_nhds_iff.mpr ⟨h / 4, by positivity, by simp⟩
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht' hn'
    have ht₀ : t ≠ 0 := hn'
    have ht₀' : (t : ℂ) ≠ 0 := by exact_mod_cast ht₀
    have hp : axisMomentum t ∈ Bg.momentumStrip h := fun i => by
      fin_cases i <;> simpa [axisMomentum] using hh
    have h4 := fourthOrderExpansion ht H₀ hz H₂ H₄
      (show ‖axisMomentum t‖ ≤ h / 4 by simpa [axisMomentum_norm] using ht'.le)
    rw [← hcos (axisMomentum t) hp, axisMomentum_norm, axisMomentum_square] at h4
    have H := h4.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))
    rw [show waveSymbol κ (axisMomentum t) / (t : ℂ) ^ 2 - (driftAffine κ : ℂ) =
        (waveSymbol κ (axisMomentum t) - (driftAffine κ : ℂ) * (t : ℂ) ^ 2) /
          (t : ℂ) ^ 2 by field_simp,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_iff₀ (sq_pos_of_pos (abs_pos.mpr ht₀))).mpr
    exact H.trans_eq (by ring)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hest ?_
  have H : Continuous (fun t : ℝ => M₄ * B * |t| ^ 2) := by fun_prop
  simpa using (H.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

theorem affine_of_axis_quotient {κ κ' : Lattice → ℝ} {h h' L : ℝ}
    (hh : 0 < h) (hh' : 0 < h') (hL : 0 < L)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hs' : Summable (fun x => |κ' x| * Real.exp (h' * latticeSize x)))
    (ht : ∀ x, κ (quarterTurn x) = κ x) (ht' : ∀ x, κ' (quarterTurn x) = κ' x)
    (hz : (∑' x, κ x) = 0) (hz' : (∑' x, κ' x) = 0)
    {D : ℝ → ℂ} (hD : Tendsto D (𝓝[≠] (0 : ℝ)) (𝓝 1))
    (he : (fun t : ℝ => waveSymbol κ' (axisMomentum t)) =ᶠ[𝓝[≠] 0]
      fun t => (L : ℂ) ^ 2 * waveSymbol κ (axisMomentum (t / L)) / D t) :
    driftAffine κ' = driftAffine κ := by
  have hscale : Tendsto (fun t : ℝ => t / L) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hd : Continuous (fun t : ℝ => t / L) := by fun_prop
    have hp : Set.MapsTo (fun t : ℝ => t / L) ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℝ) := by
      intro t ht
      have ht' : t ≠ 0 := ht
      exact div_ne_zero ht' hL.ne'
    simpa using (hd.continuousWithinAt (x := 0)).tendsto_nhdsWithin hp
  have h₁ := quadraticLimit hh' hs' ht' hz'
  have h₂ := (quadraticLimit hh hs ht hz).comp hscale
  have h₃ := h₂.div hD (one_ne_zero : (1 : ℂ) ≠ 0)
  have he' : (fun t : ℝ => waveSymbol κ' (axisMomentum t) / (t : ℂ) ^ 2) =ᶠ[𝓝[≠] 0]
      fun t => (waveSymbol κ (axisMomentum (t / L)) / ((t / L : ℝ) : ℂ) ^ 2) / D t := by
    filter_upwards [he, self_mem_nhdsWithin] with t ht hn
    rw [ht, Complex.ofReal_div]
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have H := tendsto_nhds_unique_of_eventuallyEq h₁ h₃ he'
  simpa only [div_one, Complex.ofReal_inj] using H

end SigmaModel.DriftSchur
