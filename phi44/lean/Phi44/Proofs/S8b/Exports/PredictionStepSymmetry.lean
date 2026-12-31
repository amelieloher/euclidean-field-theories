module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8a.StepA.BlockActions
import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S7.Ref.Form
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Symmetries of a conditional test wave

The linear part of the prediction in Proposition 8.22, paper line 2668,
remains in the folded translation sector after one observation.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex Finset
open scoped Matrix

private theorem exports_fold_scaleSite_val {s N : ℕ} [NeZero s] [NeZero N] (y : TorusSite N) (k : Fin 4) :
    (scaleSite s y k).val = (y k).val * s := by
  rw [scaleSite, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.mul_comm s N]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (y k)) (NeZero.pos s)

private theorem exports_alias_scale_character {s N : ℕ} [NeZero s] [NeZero N]
    (j a : TorusSite N) (k : Fin 4 → Fin s) :
    formWave (covariance_aliasIndex j k) (scaleSite s a) = formWave j a := by
  let n : ℕ := ∑ d, (k d).val * (a d).val
  have he : wavePhase (covariance_aliasIndex j k) (scaleSite s a) = wavePhase j a + 2 * Real.pi * n := by
    simp only [wavePhase, covariance_aliasIndex_val, exports_fold_scaleSite_val, n]
    push_cast
    have h : (∑ d : Fin 4, ((j d).val + N * (k d).val : ℝ) * ((a d).val * s)) =
        (s : ℝ) * (∑ d : Fin 4, ((j d).val : ℝ) * (a d).val) +
          (s : ℝ) * N * (∑ d : Fin 4, ((k d).val : ℝ) * (a d).val) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s), Nat.cast_ne_zero.mpr (NeZero.ne N)]
  unfold formWave
  rw [he, ofReal_add, add_mul, exp_add]
  have hphase : (((2 * Real.pi * n : ℝ) : ℂ) * I) = (n : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [hphase, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]


private theorem exports_fold_scale_character {b N : ℕ} [NeZero b] [NeZero N]
    (p : TorusSite (b * N)) (a : TorusSite N) :
    Complex.exp (-(wavePhase p (scaleSite b a) * Complex.I)) =
      Complex.exp (-(wavePhase (foldMomentum p : TorusSite N) a * Complex.I)) := by
  obtain ⟨k, hk⟩ := exports_aliasIndex_exists p
  have hh := exports_alias_scale_character (foldMomentum p : TorusSite N) a k
  rw [hk] at hh
  have hc := congrArg (starRingEnd ℂ) hh
  simpa only [formWave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg] using hc

private theorem exports_gibbs_transport_integral {X : Type*} [Fintype X]
    (e : (X → ℝ) ≃ᵐ (X → ℝ)) (he : MeasurePreserving e volume volume)
    (H W : (X → ℝ) → ℝ) (hw : ∀ φ, W (e φ) = H φ) (F : (X → ℝ) → ℂ) :
    (∫ φ, F φ ∂gibbsLaw W) = ∫ φ, F (e φ) ∂gibbsLaw H := by
  have hZ : (∫ φ, Real.exp (-W φ)) = ∫ φ, Real.exp (-H φ) := by
    simpa only [hw] using (he.integral_comp' (fun φ => Real.exp (-W φ))).symm
  simp only [gibbsLaw, integral_tilted, hZ]
  simpa only [hw] using (he.integral_comp' (fun φ =>
    (Real.exp (-W φ) / ∫ ψ, Real.exp (-H ψ)) • F φ)).symm

private theorem exports_block_shift_mulVec {b N : ℕ} [NeZero b] [NeZero N]
    (a : TorusSite N) (φ : TorusField (b * N)) :
    blockAvg b N *ᵥ (fun x => φ (x + scaleSite b a)) =
      fun y => (blockAvg b N *ᵥ φ) (y + a) := by
  funext y
  change (∑ x, blockAvg b N y x * φ (x + scaleSite b a)) =
    ∑ x, blockAvg b N (y + a) x * φ x
  exact Fintype.sum_equiv (Equiv.addRight (scaleSite b a)) _ _
    (fun x => by rw [Equiv.coe_addRight, stepA_block_translate])

/-- The conditional mean of a wave is odd and has the folded
translation character. -/
public theorem exports_step_wave_symmetries {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : IsRegularEnergy H) (p : TorusSite (b * N)) :
    let F := condExpStep b H (wave p)
    (∀ y, F (-y) = -F y) ∧
      ∀ a y, F (fun x => y (x + a)) =
        Complex.exp (-(wavePhase (foldMomentum p : TorusSite N) a * Complex.I)) * F y := by
  intro F
  constructor
  · intro y
    let e : TorusField (b * N) ≃ᵐ TorusField (b * N) := MeasurableEquiv.neg _
    have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg _
    have hpot (φ : TorusField (b * N)) :
        conditionalPotential b H (-y) (e φ) = conditionalPotential b H y φ := by
      change conditionalPotential b H (-y) (-φ) = conditionalPotential b H y φ
      simp only [conditionalPotential, hH.2.1, Matrix.mulVec_neg, Pi.neg_apply, neg_sub_neg,
        ← neg_sub (y _) _, Even.neg_pow (by decide : Even 2)]
    change (∫ φ, wave p φ ∂gibbsLaw (conditionalPotential b H (-y))) =
      -(∫ φ, wave p φ ∂gibbsLaw (conditionalPotential b H y))
    rw [exports_gibbs_transport_integral e he _ _ hpot]
    simp only [e, MeasurableEquiv.neg_apply, wave, Pi.neg_apply, ofReal_neg, mul_neg,
      Finset.sum_neg_distrib, integral_neg]
  · intro a y
    let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite (b * N) => ℝ)
      (Equiv.addRight (scaleSite b a)).symm
    have he : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
    have he' (φ : TorusField (b * N)) : e φ = fun x => φ (x + scaleSite b a) := by
      funext x
      simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
      rfl
    have hpot (φ : TorusField (b * N)) :
        conditionalPotential b H (fun x => y (x + a)) (e φ) = conditionalPotential b H y φ := by
      rw [he']
      unfold conditionalPotential
      rw [hH.2.2.1.1, exports_block_shift_mulVec]
      congr 2
      exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
    change (∫ φ, wave p φ ∂gibbsLaw (conditionalPotential b H (fun x => y (x + a)))) = _
    rw [exports_gibbs_transport_integral e he _ _ hpot]
    simp only [he', exports_wave_translate, exports_fold_scale_character, integral_const_mul, F, condExpStep,
      conditionalLaw]

end Phi44.Proofs
