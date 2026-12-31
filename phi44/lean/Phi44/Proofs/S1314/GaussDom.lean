module

public import Phi44.Statements.S1314.Source
import Phi44.Proofs.S1314.GaussDom.Maximum
import Mathlib.Tactic.Ring

/-! Gaussian domination of Fröhlich, Simon and Spencer, cited at paper line
4611. Expand the shift in the gradient energy and apply the partition bound. -/

open MeasureTheory Matrix
open scoped ENNReal

namespace Phi44.Proofs

open GaussDom

private theorem gradient_pairing {n : ℕ} [NeZero n] (w φ : TorusField n) :
    (∑ e : Bond n, (w e.head - w e.1) * (φ e.head - φ e.1)) =
      (-laplacian n *ᵥ w) ⬝ᵥ φ := by
  have hdir (a : TorusSite n) :
      ∑ x, (w (x + a) - w x) * (φ (x + a) - φ x) =
        ∑ x, (2 * w x - w (x + a) - w (x - a)) * φ x := by
    let A (x : TorusSite n) := (w x - w (x - a)) * φ x
    let B (x : TorusSite n) := (w x - w (x + a)) * φ x
    calc
      _ = ∑ x, (A (x + a) + B x) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [A, B, add_sub_cancel_right]
        ring
      _ = ∑ x, (A x + B x) := by
        simp only [Finset.sum_add_distrib]
        rw [show (∑ x, A (x + a)) = ∑ x, A x from Equiv.sum_comp (Equiv.addRight a) A]
      _ = _ := Finset.sum_congr rfl fun x _ => by dsimp only [A, B]; ring
  simp only [Fintype.sum_prod_type, Bond.head, dotProduct, neg_mulVec, Pi.neg_apply,
    laplacian_mulVec_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x k =>
    -(w (x + unitSite k) + w (x - unitSite k) - 2 * w x) * φ x)]
  apply Finset.sum_congr rfl
  intro k _
  rw [hdir (unitSite k)]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem shifted_energy_eq {n : ℕ} [NeZero n] (mass g : ℝ)
    (w φ : TorusField n) :
    shiftedGradientEnergy mass g w φ =
      gibbsEnergy n mass g φ - ((-laplacian n *ᵥ w) ⬝ᵥ φ) +
        ((-laplacian n *ᵥ w) ⬝ᵥ w) / 2 := by
  rw [← shiftedGradientEnergy_zero, ← gradient_pairing, ← gradient_pairing]
  simp only [shiftedGradientEnergy, Pi.sub_apply, Pi.zero_apply, sub_zero]
  have h (e : Bond n) :
      (φ e.head - w e.head - (φ e.1 - w e.1)) ^ 2 =
        (φ e.head - φ e.1) ^ 2 -
          2 * ((w e.head - w e.1) * (φ e.head - φ e.1)) + (w e.head - w e.1) ^ 2 := by
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring_nf

/-- The torus Gibbs law has the Gaussian exponential bound of paper line 4611. -/
public theorem torusGaussianDomination : TorusGaussianDomination.Stmt := by
  intro g hg n inst hn _hn4 mass v w _hv hw
  let c := (v ⬝ᵥ w) / 2
  let E := gibbsEnergy n mass g
  let Z := ∫ φ, Real.exp (-E φ)
  have he (φ : TorusField n) :
      shiftedGradientEnergy mass g w φ = E φ - (v ⬝ᵥ φ) + c := by
    rw [shifted_energy_eq, hw]
  have hweight (φ : TorusField n) :
      Real.exp (-E φ + (v ⬝ᵥ φ)) =
        Real.exp c * Real.exp (-shiftedGradientEnergy mass g w φ) := by
    rw [← Real.exp_add, he]
    congr 1
    ring
  have hZ : Integrable (fun φ => Real.exp (-E φ)) := by
    simpa only [E, shiftedGradientEnergy_zero] using
      integrable_shiftedGradientWeight mass g hg (0 : TorusField n)
  have hI : Integrable (fun φ => Real.exp (-E φ + (v ⬝ᵥ φ))) := by
    simp_rw [hweight]
    exact (integrable_shiftedGradientWeight mass g hg w).const_mul _
  have hbound := shiftedGradientPartition_le_zero hn mass g hg w
  rw [shiftedGradientPartition_eq_ofReal mass g hg,
    shiftedGradientPartition_eq_ofReal mass g hg] at hbound
  simp only [shiftedGradientEnergy_zero] at hbound
  have hR : (∫ φ, Real.exp (-shiftedGradientEnergy mass g w φ)) ≤ Z := by
    simpa only [ENNReal.toReal_ofReal
      (integral_nonneg fun _ => Real.exp_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [torusGibbs]
  constructor
  · apply (integrable_tilted_iff hZ _).2
    simpa only [smul_eq_mul, ← Real.exp_add] using hI
  · rw [integral_exp_tilted]
    change (∫ φ, Real.exp (-E φ + (v ⬝ᵥ φ))) / Z ≤ Real.exp c
    simp_rw [hweight, integral_const_mul]
    exact (div_le_iff₀ (integral_exp_pos hZ)).2
      (mul_le_mul_of_nonneg_left hR (Real.exp_nonneg _))

end Phi44.Proofs
