module

public import Phi44.Defs.S1011.TwoTori
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8b.Shoot.Admissible

/-!
# Reading the smaller torus at the larger torus's levels

The common-side and mass identifications at paper line 3600 and the
admissibility transfer at line 3688.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

theorem schedAt_prime (b M i : ℕ) (θ : ℝ) (hM : 1 ≤ M) (hi : 1 ≤ i) :
    schedAt b (M - 1) θ (i - 1) = schedAt b M θ i := by
  have he : ((i - 1 : ℕ) : ℤ) - ((M - 1 : ℕ) : ℤ) = (i : ℤ) - M := by omega
  unfold schedAt
  rw [he]

private theorem transported_law {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H F : TorusField N → ℝ) :
    (Integrable (transportEnergy e F) (gibbsLaw (transportEnergy e H)) ↔ Integrable F (gibbsLaw H)) ∧
      (∫ x, transportEnergy e F x ∂gibbsLaw (transportEnergy e H)) = ∫ x, F x ∂gibbsLaw H := by
  subst N'
  exact ⟨Iff.rfl, rfl⟩

/-- Integrability and expectations are invariant under the common-side identification. -/
theorem primeEnergy_integral {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (M i : ℕ) (hi : 1 ≤ i) (F : TorusField (D.levSide (M - 1) (i - 1)) → ℝ) :
    let F' := transportEnergy (prime_side_eq D.Q D.b M i hi) F
    (Integrable F' (gibbsLaw (primeEnergy T M i)) ↔ Integrable F (T.law (M - 1) (i - 1))) ∧
      (∫ x, F' x ∂gibbsLaw (primeEnergy T M i)) = ∫ x, F x ∂T.law (M - 1) (i - 1) := by
  simp only [primeEnergy, dite_eq_left hi, TunedFlow.law, levelLaw]
  exact transported_law (prime_side_eq D.Q D.b M i hi) _ F

/-- The base Hessian is the only clause of admissibility that changes when
an energy is compared at a different level on an equal-side torus. -/
theorem stepAdmissible_change_level {b N i j : ℕ} [NeZero b] [NeZero N]
    (K : AdmConstants) (H : TorusField N → ℝ) (ν t a δ : ℝ)
    (hH : IsAdmissible K b j N a H) (hbase : AdmBase K b j N a H ν t)
    (ht : t ≤ K.θ / (b : ℝ) ^ 2)
    (hδ : 0 ≤ δ) (he : a + δ ≤ 1) (hΛ : 0 ≤ K.Λ') (hς : 0 ≤ K.ς)
    (hcov : ∀ x y, |(refCov b j N ν t)⁻¹ x y - (refCov b i N ν t)⁻¹ x y| ≤
      δ * Real.exp (-K.ϱ' * torusDist x y)) :
    IsStepAdmissible K b i N (a + δ) H := by
  have ha : a ≤ a + δ := le_add_of_nonneg_right hδ
  have hm := shooting_admissible_size_mono hH ha he hΛ hς
  obtain ⟨hν, htpos, h2, h4, h5⟩ := hbase
  have hnew : AdmBase K b i N (a + δ) H ν t := by
    refine ⟨hν, htpos, ?_, ?_, ?_⟩
    · intro x y
      calc
        _ ≤ |hessian H 0 x y - (refCov b j N ν t)⁻¹ x y| +
            |(refCov b j N ν t)⁻¹ x y - (refCov b i N ν t)⁻¹ x y| := abs_sub_le _ _ _
        _ ≤ a * env K.ϱ' 1 ![x, y] + δ * env K.ϱ' 1 ![x, y] :=
          add_le_add (h2 x y) ((hcov x y).trans
            (mul_le_mul_of_nonneg_left (stepA_exp_le_env le_rfl x y) hδ))
        _ = _ := by rw [add_mul]
    · intro xs
      exact (h4 xs).trans (by
        have ha0 := hH.1.1.le
        have henv : 0 ≤ env K.ϱ' (1 : TorusField N) xs :=
          Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
        gcongr)
    · intro z xs
      exact (h5 z xs).trans (by
        have ha0 := hH.1.1.le
        have henv : 0 ≤ envGrowth K.ϱ' (1 : TorusField N) xs z :=
          Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
        gcongr)
  exact ⟨⟨hm.1, hm.2.1, ⟨ν, t, hnew⟩, hm.2.2.2⟩, ν, t, ht, hnew⟩

end Phi44.Proofs.Cum
