module

public import SigmaModel.Proofs.Drift.FoldedJets.Numerator
public import SigmaModel.Proofs.Drift.FoldedJets.TaylorUniqueness

/-!
# Coefficients of the scaled Step numerator, L1926 and L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput Asymptotics Filter
open scoped Topology

theorem square_mul_coeff (f : ℝ → ℝ) (j : ℕ) (hf : ContDiffAt ℝ (j+2) f 0) :
    ((j+2).factorial : ℝ)⁻¹ * iteratedDeriv (j+2) (fun g => g^2*f g) 0 =
      (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0 := by
  have h := iteratedDeriv_fun_mul (contDiffAt_id.pow 2 :
    ContDiffAt ℝ (j+2) (fun g : ℝ => g^2) 0) hf
  simp only [id_eq] at h
  rw [h]
  simp_rw [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single 2]
  · simp only [ite_true, Nat.add_sub_cancel]
    have hc := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ j+2 by omega)
    have hc' : ((j+2).choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) * (j.factorial : ℝ) =
        (j+2).factorial := by
      exact_mod_cast (by simpa only [Nat.add_sub_cancel] using hc)
    field_simp
    linear_combination (iteratedDeriv j f 0) * hc'
  · intro b _ hb
    simp [hb]
  · exact fun hn => (hn (Finset.mem_range.mpr (by omega))).elim

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
  {n : ℕ} (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

theorem numerator_scaled_coefficients
    (hM : LowExpansionAux.FormalInput.FieldMass I)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K)
    (W : ℝ → ℝ) (hW : ContDiffAt ℝ 6 W 0)
    (hrem : (fun g => g^2*W g - ∑ y, numeratorPath I φ y g) =O[𝓝 0] fun g => g^7)
    (j : ℕ) (hj : j ≤ 4) :
    (j.factorial : ℝ)⁻¹ * iteratedDeriv j W 0 =
      ∑ y, (I.term j y).eval φ := by
  have hN (y : Y) := numerator_taylor I φ hM he ht ha y
  have hNs : ContDiffAt ℝ 6 (fun g => ∑ y, numeratorPath I φ y g) 0 :=
    ContDiffAt.sum fun y _ => (hN y).smooth.of_le (by norm_num)
  have hdiff := iterated_deriv_zero_of_high_order (r := 6) (p := 7)
    ((contDiffAt_id.pow 2 |>.mul hW).sub hNs) hrem (by decide : 6 < 7)
      (j+2) (by omega)
  have hj' : ((j+2 : ℕ) : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (show j+2 ≤ 6 by omega)
  rw [iteratedDeriv_fun_sub ((contDiffAt_id.pow 2 |>.mul hW).of_le hj')
    (hNs.of_le hj')] at hdiff
  rw [sub_eq_zero] at hdiff
  simp only [id_eq] at hdiff
  rw [← square_mul_coeff W j (hW.of_le hj'), hdiff]
  rw [iteratedDeriv_fun_sum (fun y _ => (hN y).smooth.of_le (by
    exact_mod_cast (show j+2 ≤ 7 by omega))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => ((hN y).coeff (j+2) (by omega)).2.symm

end SigmaModel.DriftFoldedJets
