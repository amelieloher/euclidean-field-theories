module

public import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Orthogonality of different wave momenta

The translation invariance used for the variance split in `e.waves`
at paper lines 2614–2619.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Translation of the field preserves Gibbs expectations if the potential is invariant. -/
public theorem exports_gibbs_integral_translate (H : TorusField N → ℝ)
    (hH : ∀ (y : TorusSite N) (φ : TorusField N), H (fun x => φ (x + y)) = H φ)
    (y : TorusSite N) (F : TorusField N → ℂ) :
    (∫ φ, F (fun x => φ (x + y)) ∂gibbsLaw H) = ∫ φ, F φ ∂gibbsLaw H := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight y).symm
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have he (φ : TorusField N) : e φ = fun x => φ (x + y) := by
    funext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  simp only [gibbsLaw, integral_tilted]
  have ht := hpres.integral_comp' (fun φ => (Real.exp (-H φ) /
    ∫ ψ, Real.exp (-H ψ)) • F φ)
  simpa only [Function.comp_def, he, hH] using ht

/-- The bare Gibbs energy is invariant under lattice translations. -/
public theorem exports_gibbsEnergy_translate (mass g : ℝ) (y : TorusSite N) (φ : TorusField N) :
    gibbsEnergy N mass g (fun x => φ (x + y)) = gibbsEnergy N mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  simpa only [add_right_comm] using
    Fintype.sum_equiv (Equiv.addRight y) _ (fun x =>
      1 / 2 * ∑ k, (φ (x + unitSite k) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)
      (fun x => by dsimp)

/-- A pair of different normalized waves has zero pairing under an invariant Gibbs law. -/
public theorem exports_wave_orthogonal (H : TorusField N → ℝ)
    (hH : ∀ (y : TorusSite N) (φ : TorusField N), H (fun x => φ (x + y)) = H φ)
    {j k : TorusSite N} (hjk : j ≠ k)
    (hj : MemLp (wave j) 2 (gibbsLaw H)) (hk : MemLp (wave k) 2 (gibbsLaw H)) :
    l2Inner (gibbsLaw H) (wave j) (wave k) = 0 := by
  let J := l2Inner (gibbsLaw H) (wave j) (wave k)
  have hc : MemLp (fun φ => conj (wave j φ)) 2 (gibbsLaw H) :=
    hj.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hj.aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_conj (wave j φ)).symm)
  have hi : Integrable (fun φ => conj (wave j φ) * wave k φ) (gibbsLaw H) :=
    hc.integrable_mul hk
  let χ (l y : TorusSite N) := Complex.exp (wavePhase l y * Complex.I)
  let χ' (l y : TorusSite N) := Complex.exp (-(wavePhase l y * Complex.I))
  have hχ (y : TorusSite N) : χ j y * χ' k y * J = J := by
    have hh := exports_gibbs_integral_translate H hH y (fun φ => conj (wave j φ) * wave k φ)
    have he (φ : TorusField N) :
        conj (wave j (fun x => φ (x + y))) * wave k (fun x => φ (x + y)) =
          (χ j y * χ' k y) * (conj (wave j φ) * wave k φ) := by
      simp only [exports_wave_translate, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_neg, χ, χ']
      ring
    simp_rw [he] at hh
    rw [integral_const_mul] at hh
    exact hh
  have hsum : ∑ y, χ j y * χ' k y = 0 := by
    simpa only [χ, χ', ite_eq_right (hnc := hjk)] using (torusFourier N).1 j k
  have hh : (∑ y, χ j y * χ' k y) * J = (Fintype.card (TorusSite N) : ℂ) * J := by
    simp only [Finset.sum_mul, hχ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [hsum, zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by simp [Fintype.card_fin, ZMod.card, NeZero.ne N])

end Phi44.Proofs
