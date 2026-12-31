module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.Foundations.S7.RefZ4.Folding
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows

/-!
# The covariance correction before expanding the link Fourier series

The diagonal term of the conditioned covariance in the folded coordinates
unfolds to the fine covariance. Its subtracted term is the pointwise
Woodbury product of the two links and the coarse covariance.
-/

open MeasureTheory

namespace Phi44.Proofs

private theorem phase_cos_translate (q : Fin 4 → ℝ) (v z : Site) :
    Real.cos (∑ j, (q j + 2 * Real.pi * (v j : ℝ)) * (z j : ℝ)) =
      Real.cos (∑ j, q j * (z j : ℝ)) := by
  have h : (∑ j, (q j + 2 * Real.pi * (v j : ℝ)) * (z j : ℝ)) =
      (∑ j, q j * (z j : ℝ)) + ((∑ j, (v j * z j : ℤ)) : ℝ) * (2 * Real.pi) := by
    push_cast
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  simpa only [Int.cast_sum] using
    Real.cos_add_int_mul_two_pi (∑ j, q j * (z j : ℝ)) (∑ j, v j * z j : ℤ)

private theorem integrable_cos_mul {f : (Fin 4 → ℝ) → ℝ} (hf : IntegrableOn f momentumBox)
    {phase : (Fin 4 → ℝ) → ℝ} (hm : Measurable phase) :
    IntegrableOn (fun q => f q * Real.cos (phase q)) momentumBox := by
  exact hf.mul_bdd ((Real.continuous_cos.measurable.comp hm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Real.abs_cos_le_one _)

/-- The real Fourier integral of the diagonal covariance in alias coordinates
agrees with the ordinary fine-lattice covariance kernel. -/
public theorem referenceChain_diagonalCov_integral (b : ℕ) [NeZero b] (hb : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
    (2 * Real.pi)⁻¹ ^ 4 * ((b : ℝ) ^ 4)⁻¹ *
      (∫ q in momentumBox, ∑ k : Fin 4 → Fin b, ∑ k' : Fin 4 → Fin b,
        (if k = k' then refSymbol b m ν t (aliasMomentum b q k) else 0) *
          Real.cos (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ)))) =
      refCovKernelZ4 b m ν t (x - y) := by
  classical
  let F (p : Fin 4 → ℝ) := refSymbol b m ν t p * Real.cos (∑ j, p j * ((x - y) j : ℝ))
  have hi : IntegrableOn F momentumBox :=
    integrable_cos_mul (referenceChainSymbolsIntegrable b m hν ht).1 (by fun_prop)
  have he (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) :
      (∑ k' : Fin 4 → Fin b, (if k = k' then refSymbol b m ν t (aliasMomentum b q k) else 0) *
          Real.cos (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ)))) =
        F (aliasMomentum b q k) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, F]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply, Int.cast_sub, mul_sub]
  simp_rw [he]
  rw [referenceChain_integral_foldAliases hb F hi
    (fun p v => by dsimp only [F]; rw [referenceChain_refSymbolTranslate b hb, phase_cos_translate])]
  rw [smul_eq_mul, mul_assoc, ← mul_assoc (((b : ℝ) ^ 4)⁻¹),
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))), one_mul]
  rfl

/-- The covariance correction from line 611, written as one coarse-frequency
integral with the two link multipliers from the conditional mean. -/
public theorem referenceChain_reverse_integral (b : ℕ) [NeZero b] (hb : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
    refCovKernelZ4 b m ν t (x - y) - refGammaZ4 b m ν t x y =
      (2 * Real.pi)⁻¹ ^ 4 * ((b : ℝ) ^ 2)⁻¹ *
        ∫ q in momentumBox, ∑ k : Fin 4 → Fin b, ∑ k' : Fin 4 → Fin b,
          (linkSymbol b m ν t q k * refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q *
            linkSymbol b m ν t q k') *
          Real.cos (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ))) := by
  classical
  let P (k k' : Fin 4 → Fin b) (q : Fin 4 → ℝ) :=
    ∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ))
  let D (k k' : Fin 4 → Fin b) (q : Fin 4 → ℝ) :=
    if k = k' then refSymbol b m ν t (aliasMomentum b q k) else 0
  let G (k k' : Fin 4 → Fin b) (q : Fin 4 → ℝ) := gammaSymbol b m ν t q k k'
  let H (k k' : Fin 4 → Fin b) (q : Fin 4 → ℝ) :=
    linkSymbol b m ν t q k * refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q * linkSymbol b m ν t q k'
  have hP (k k') : Measurable (P k k') := by unfold P aliasMomentum; fun_prop
  have hD (k k') : IntegrableOn (D k k') momentumBox := by
    unfold D
    split_ifs
    · exact referenceChain_integrable_alias_cov m hν ht k
    · exact integrable_zero _ _ _
  have hG (k k') : IntegrableOn (G k k') momentumBox :=
    (referenceChainSymbolsIntegrable b m hν ht).2.2.1 k k'
  have hterm (k k' : Fin 4 → Fin b) (q : Fin 4 → ℝ) :
      (D k k' q - G k k' q) * Real.cos (P k k' q) =
      (b : ℝ) ^ 2 * (H k k' q * Real.cos (P k k' q)) := by
    have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
    have hdenom : 0 < linkDenom b m ν t q := by
      unfold linkDenom
      exact add_pos_of_pos_of_nonneg (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _)
        (Finset.sum_nonneg fun l _ =>
          mul_nonneg (sq_nonneg _) (referenceChain_refSymbol_nonneg m hν₀ ht.1 _))
    change (_ - gammaSymbol _ _ _ _ _ _ _) * _ = _
    rw [referenceChain_gammaSymbol_sub b hb _ _ _ _ _ _ hdenom.ne', mul_assoc]
  rw [← referenceChain_diagonalCov_integral b hb m hν ht x y, refGammaZ4]
  change ((2 * Real.pi)⁻¹ ^ 4 * ((b : ℝ) ^ 4)⁻¹) *
      (∫ q in momentumBox, ∑ k, ∑ k', D k k' q * Real.cos (P k k' q)) -
    ((2 * Real.pi)⁻¹ ^ 4 * ((b : ℝ) ^ 4)⁻¹) *
      (∫ q in momentumBox, ∑ k, ∑ k', G k k' q * Real.cos (P k k' q)) = _
  rw [← mul_sub]
  rw [← integral_sub
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
      integrable_cos_mul (hD k k') (hP k k'))
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
      integrable_cos_mul (hG k k') (hP k k'))]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul, hterm, ← Finset.mul_sum, integral_const_mul]
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  change _ = _ * (∫ q in momentumBox, ∑ k, ∑ k', H k k' q * Real.cos (P k k' q))
  field_simp [hb₀]

end Phi44.Proofs
