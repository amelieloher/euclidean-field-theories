module

public import Phi44.Proofs.S9.Griffiths.Tilt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Differentiation for finite-volume Gibbs means and comparison along a segment.
The two neighbouring tilts dominate the derivatives of the unnormalised integrals. -/

public noncomputable section

open MeasureTheory MvPolynomial Filter Set
open scoped NNReal Topology

namespace Phi44.Proofs.Griffiths

variable {V : Type*}

/-- Monomials indexed by a list with repetitions are represented by products of variables. -/
@[expose] def spinProduct {n : ℕ} (xs : Fin n → V) : MvPolynomial V ℝ≥0 := ∏ i, X (xs i)

theorem evalPos_spinProduct {n : ℕ} (xs : Fin n → V) (z : V → ℝ) :
    evalPos z (spinProduct xs) = ∏ i, z (xs i) := by
  simp only [spinProduct, map_prod, evalPos, coe_eval₂Hom, eval₂_X]

theorem evalPos_C (z : V → ℝ) (c : ℝ≥0) : evalPos z (C c) = (c : ℝ) := by
  change eval₂ NNReal.toRealHom z (C c) = _
  rw [eval₂_C, NNReal.coe_toRealHom]

theorem evalPos_X (z : V → ℝ) (i : V) : evalPos z (X i) = z i := by
  change eval₂ NNReal.toRealHom z (X i) = _
  rw [eval₂_X]

/-- The integrable monomial moments suffice for every finite polynomial observable. -/
theorem integrable_evalPos {μ : Measure (V → ℝ)}
    (h : ∀ (n : ℕ) (xs : Fin n → V), Integrable (fun z => ∏ i, z (xs i)) μ)
    (p : MvPolynomial V ℝ≥0) : Integrable (fun z => evalPos z p) μ := by
  have H (p : MvPolynomial V ℝ≥0) : ∀ (n : ℕ) (xs : Fin n → V),
      Integrable (fun z => evalPos z p * ∏ i, z (xs i)) μ := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro n xs
      simpa only [evalPos_C] using
        (h n xs).const_mul (a : ℝ)
    | add p q hp hq =>
      intro n xs
      have hh := (hp n xs).add (hq n xs)
      convert hh using 1
      ext z
      rw [Pi.add_apply, map_add, add_mul]
    | mul_X p i hp =>
      intro n xs
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_mul, evalPos_X,
        mul_assoc] using hp (n + 1) (Fin.cons i xs)
  simpa only [Fin.prod_univ_zero, mul_one] using H p 0 Fin.elim0

variable [Fintype V]

private theorem integral_spinTilt_eq (L F : (V → ℝ) → ℝ) :
    (∫ z, F z ∂spinTilt L) = (∫ z, Real.exp (L z) * F z) / ∫ z, Real.exp (L z) := by
  rw [spinTilt, integral_tilted, ← integral_div]
  congr 1
  funext z
  rw [smul_eq_mul]
  ring

private theorem hasDerivAt_weighted_integral (B H F : (V → ℝ) → ℝ)
    (hB : Continuous B) (hH : Continuous H) (hF : Continuous F)
    (t : ℝ)
    (hi : Integrable (fun z => Real.exp (B z + t * H z) * F z))
    (hminus : Integrable (fun z => Real.exp (B z + (t - 1) * H z) * (F z * H z)))
    (hplus : Integrable (fun z => Real.exp (B z + (t + 1) * H z) * (F z * H z))) :
    HasDerivAt (fun s : ℝ => ∫ z, Real.exp (B z + s * H z) * F z)
      (∫ z, Real.exp (B z + t * H z) * (F z * H z)) t := by
  let L : ℝ → (V → ℝ) → ℝ := fun s z => B z + s * H z
  have hc (s : ℝ) : Continuous (L s) := hB.add (continuous_const.mul hH)
  have hw (s : ℝ) : Continuous (fun z => Real.exp (L s z)) := Real.continuous_exp.comp (hc s)
  let bound := fun z => ‖Real.exp (L (t - 1) z) * (F z * H z)‖ +
      ‖Real.exp (L (t + 1) z) * (F z * H z)‖
  have hbound : Integrable bound := hminus.norm.add hplus.norm
  have hmf (s : ℝ) : AEStronglyMeasurable (fun z => Real.exp (L s z) * F z) volume := by
    exact ((hw s).mul hF).aestronglyMeasurable
  have hmder : AEStronglyMeasurable (fun z => Real.exp (L t z) * (F z * H z)) volume := by
    exact ((hw t).mul (hF.mul hH)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => Real.exp (L s z) * F z) (F' := fun s z => Real.exp (L s z) * (F z * H z))
    (Ioo_mem_nhds (sub_lt_self t zero_lt_one) (lt_add_of_pos_right t zero_lt_one))
    (Eventually.of_forall hmf) hi hmder
    (Eventually.of_forall fun z s hs => ?_) hbound
    (Eventually.of_forall fun z s _ => ?_)).2
  · have hle : Real.exp (L s z) ≤ Real.exp (L (t - 1) z) + Real.exp (L (t + 1) z) := by
      by_cases h : 0 ≤ H z
      · exact (Real.exp_le_exp.mpr (add_le_add_right
          (mul_le_mul_of_nonneg_right hs.2.le h) (B z))).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
      · exact (Real.exp_le_exp.mpr (add_le_add_right
          (mul_le_mul_of_nonpos_right hs.1.le (le_of_not_ge h)) (B z))).trans
            (le_add_of_nonneg_right (Real.exp_nonneg _))
    dsimp only [bound]
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← add_mul]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · have hlin : HasDerivAt (fun u : ℝ => L u z) (H z) s := by
      simpa only [L, one_mul, zero_add, id_eq] using
        ((hasDerivAt_id s).mul_const (H z)).const_add (B z)
    convert hlin.exp.mul_const (F z) using 1
    ring

private theorem hasDerivAt_mean (B H F : (V → ℝ) → ℝ)
    (hB : Continuous B) (hH : Continuous H) (hF : Continuous F)
    (hμ : ∀ t : ℝ, IsProbabilityMeasure (spinTilt (fun z => B z + t * H z)))
    (hiF : ∀ t : ℝ, Integrable F (spinTilt (fun z => B z + t * H z)))
    (hiH : ∀ t : ℝ, Integrable H (spinTilt (fun z => B z + t * H z)))
    (hiFH : ∀ t : ℝ, Integrable (fun z => F z * H z) (spinTilt (fun z => B z + t * H z)))
    (t : ℝ) :
    let μ := spinTilt (fun z => B z + t * H z)
    HasDerivAt (fun s : ℝ => ∫ z, F z ∂spinTilt (fun x => B x + s * H x))
      ((∫ z, F z * H z ∂μ) - (∫ z, F z ∂μ) * (∫ z, H z ∂μ)) t := by
  let L : ℝ → (V → ℝ) → ℝ := fun s z => B z + s * H z
  have he (s : ℝ) : Integrable (fun z => Real.exp (L s z)) :=
    integrable_exp_of_spinTilt _ (hμ s)
  have hu (s : ℝ) {G : (V → ℝ) → ℝ} (h : Integrable G (spinTilt (L s))) :
      Integrable (fun z => Real.exp (L s z) * G z) :=
    (integrable_tilted_iff (he s) G).mp h
  have hnum := hasDerivAt_weighted_integral B H F hB hH hF t (hu t (hiF t))
    (hu (t - 1) (hiFH (t - 1))) (hu (t + 1) (hiFH (t + 1)))
  have hden := hasDerivAt_weighted_integral B H (fun _ => 1) hB hH continuous_const t
    (by simpa only [mul_one] using he t)
    (by simpa only [one_mul] using hu (t - 1) (hiH (t - 1)))
    (by simpa only [one_mul] using hu (t + 1) (hiH (t + 1)))
  simp only [mul_one, one_mul] at hden
  have hZ : (∫ z, Real.exp (L t z)) ≠ 0 := (integral_exp_pos (he t)).ne'
  simp only [integral_spinTilt_eq]
  convert hnum.div hden hZ using 1
  field_simp

/-- Increasing the coefficient of a polynomial with nonnegative coefficients
increases all such polynomial means, provided the tilted moments exist along
the affine line. -/
theorem integral_eval_le_along (E : (V → ℝ) → ℝ) (hE : EvenEnergy E)
    (q d p : MvPolynomial V ℝ≥0)
    (hμ : ∀ t : ℝ, IsProbabilityMeasure
      (spinTilt (fun z => evalPos z q - E z + t * evalPos z d)))
    (hi : ∀ (t : ℝ) (r : MvPolynomial V ℝ≥0),
      Integrable (fun z => evalPos z r)
        (spinTilt (fun z => evalPos z q - E z + t * evalPos z d))) :
    (∫ z, evalPos z p ∂spinTilt (fun x => evalPos x q - E x)) ≤
      ∫ z, evalPos z p ∂spinTilt (fun x => evalPos x q - E x + evalPos x d) := by
  let L : ℝ → (V → ℝ) → ℝ := fun t z => evalPos z q - E z + t * evalPos z d
  let m := fun t => ∫ z, evalPos z p ∂spinTilt (L t)
  let c := fun t => (∫ z, evalPos z p * evalPos z d ∂spinTilt (L t)) -
    (∫ z, evalPos z p ∂spinTilt (L t)) * (∫ z, evalPos z d ∂spinTilt (L t))
  have hpd (t : ℝ) : Integrable (fun z => evalPos z p * evalPos z d) (spinTilt (L t)) := by
    simpa only [map_mul] using hi t (p * d)
  have hm (t : ℝ) : HasDerivAt m (c t) t :=
    hasDerivAt_mean _ _ _ ((continuous_evalPos q).sub hE.continuous)
      (continuous_evalPos d) (continuous_evalPos p) hμ (fun s => hi s p)
      (fun s => hi s d) hpd t
  have hc (t : ℝ) (ht : 0 ≤ t) : 0 ≤ c t := by
    let qt := q + C t.toNNReal * d
    have hqt : (fun z => evalPos z qt - E z) = L t := by
      funext z
      simp only [qt, L, map_add, map_mul]
      rw [evalPos_C, Real.coe_toNNReal t ht]
      ring
    have hi0 : IsProbabilityMeasure (spinTilt (fun z => evalPos z qt - E z)) := hqt ▸ hμ t
    have hp0 : Integrable (fun z => evalPos z p) (spinTilt (fun z => evalPos z qt - E z)) :=
      hqt ▸ hi t p
    have hd0 : Integrable (fun z => evalPos z d) (spinTilt (fun z => evalPos z qt - E z)) :=
      hqt ▸ hi t d
    have hpd0 : Integrable (fun z => evalPos z p * evalPos z d)
        (spinTilt (fun z => evalPos z qt - E z)) := hqt ▸ hpd t
    have hh := integral_eval_mul_le E hE p d qt hi0 hp0 hd0 hpd0
    rw [hqt] at hh
    exact sub_nonneg.mpr hh
  have hmono : MonotoneOn m (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ => (hm t).continuousAt.continuousWithinAt)
      (fun t _ => (hm t).hasDerivWithinAt)
    intro t ht
    exact hc t ((interior_subset ht).1)
  have hh := hmono (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  simpa only [m, L, zero_mul, one_mul, add_zero] using hh

end Phi44.Proofs.Griffiths
