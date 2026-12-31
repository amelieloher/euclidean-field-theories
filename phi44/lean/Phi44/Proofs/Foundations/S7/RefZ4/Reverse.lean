module

public import Phi44.Defs.S7.ReferenceZ4
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Phi44.Proofs.Foundations.S7.RefZ4.Contractions
import Phi44.Proofs.Foundations.S7.RefZ4.ReverseIntegral
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability

/-!
# Reverse covariance identity on `ℤ⁴`

The two absolutely summable link series can be exchanged with the integral
of the coarse covariance, including at the mass-zero pole.
-/

open Complex MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs

private theorem box_eq : momentumBox = brillouinZone := by
  rw [momentumBox, brillouinZone, Set.pi_univ_Icc]

private theorem covariance_coeff (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : Site) :
    (fourierCoeff4 (fun q => (refSymbol b m ν t q : ℂ)) z).re = refCovKernelZ4 b m ν t z := by
  have hi : IntegrableOn (fun q => (refSymbol b m ν t q : ℂ) * exp (momentumDot q z * I)) momentumBox := by
    have hc : IntegrableOn (fun q => (refSymbol b m ν t q : ℂ)) momentumBox :=
      (referenceChainSymbolsIntegrable b m hν ht).1.ofReal
    exact hc.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by unfold momentumDot; fun_prop))
      (Filter.Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le)
  rw [fourierCoeff4, refCovKernelZ4, ← box_eq, re_ofReal_mul]
  change ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * RCLike.re
    (∫ q in momentumBox, (refSymbol b m ν t q : ℂ) * exp (momentumDot q z * I)) = _
  rw [← integral_re hi]
  congr 1
  apply setIntegral_congr_fun (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  intro q _
  change ((refSymbol b m ν t q : ℂ) * exp (momentumDot q z * I)).re = _
  simp only [re_ofReal_mul, exp_ofReal_mul_I_re, momentumDot]

private theorem linkRow_measurable (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site) :
    AEStronglyMeasurable (referenceChainLinkRow b m ν t x) (volume.restrict momentumBox) := by
  have hs : IntegrableOn (fun q : Fin 4 → ℝ =>
      ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
        exp (momentumDot (aliasMomentum b q k) x * I)) momentumBox := by
    refine integrable_finsetSum _ fun k _ => ?_
    have hi : IntegrableOn (fun q => (linkSymbol b m ν t q k : ℂ)) momentumBox :=
      ((referenceChainSymbolsIntegrable b m hν ht).2.2.2.1 k).ofReal
    exact hi.mul_bdd (c := 1)
      (Measurable.aestronglyMeasurable (by unfold momentumDot aliasMomentum; fun_prop))
      (Filter.Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le)
  exact hs.aestronglyMeasurable.const_mul _

private theorem row_product_real (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (x y : Site)
    (q : Fin 4 → ℝ) :
    (referenceChainLinkRow b m ν t x q * (refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q : ℂ) *
        conj (referenceChainLinkRow b m ν t y q)).re =
      ((b : ℝ) ^ 2)⁻¹ * ∑ k : Fin 4 → Fin b, ∑ k' : Fin 4 → Fin b,
        (linkSymbol b m ν t q k * refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q *
          linkSymbol b m ν t q k') *
          Real.cos (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ))) := by
  let a (k : Fin 4 → Fin b) := linkSymbol b m ν t q k
  let u (k : Fin 4 → Fin b) := momentumDot (aliasMomentum b q k) x
  let v (k : Fin 4 → Fin b) := momentumDot (aliasMomentum b q k) y
  let C := refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q
  have h (k k') : (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ))) =
      u k - v k' := by simp only [u, v, momentumDot, Finset.sum_sub_distrib]
  simp_rw [h]
  unfold referenceChainLinkRow
  change (((b : ℂ)⁻¹ * ∑ k, (a k : ℂ) * exp (u k * I)) * (C : ℂ) *
    conj ((b : ℂ)⁻¹ * ∑ k, (a k : ℂ) * exp (v k * I))).re = _
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  have hb : (b : ℂ)⁻¹ * (b : ℂ)⁻¹ = (((b : ℝ) ^ 2)⁻¹ : ℂ) := by push_cast; rw [sq, mul_inv]
  rw [show ∀ (U W : ℂ), (b : ℂ)⁻¹ * U * (C : ℂ) * ((b : ℂ)⁻¹ * W) =
    ((b : ℂ)⁻¹ * (b : ℂ)⁻¹) * (U * W * (C : ℂ)) from fun _ _ => by ring, hb]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
  rw [re_ofReal_mul]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum, Complex.re_sum, map_mul, conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [← exp_conj]
  have hc : conj ((v k' : ℂ) * I) = -((v k' : ℂ) * I) := by simp
  rw [hc]
  have hmul :
      (a k : ℂ) * exp (u k * I) * ((a k' : ℂ) * exp (-((v k' : ℂ) * I))) * (C : ℂ) =
        ((a k * C * a k' : ℝ) : ℂ) * exp (((u k - v k' : ℝ) : ℂ) * I) := by
    push_cast
    rw [sub_mul, sub_eq_add_neg, exp_add]
    ring
  rw [hmul, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- On the lattice, the long covariance minus the conditioned covariance
is the absolutely convergent contraction of the two links. -/
public theorem referenceChain_hasSum_reverse (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹)
    (x y : Site) :
    HasSum (fun z : Site × Site =>
      refJZ4 b m ν t x z.1 * refCovKernelZ4 b (m + 1) ν ((b : ℝ) ^ 2 * t) (z.1 - z.2) *
        refJZ4 b m ν t y z.2)
      (refCovKernelZ4 b m ν t (x - y) - refGammaZ4 b m ν t x y) := by
  have hb₀ : 0 < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b))
  have ht₀ : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ hb₁)⟩
  have ht₁ : (b : ℝ) ^ 2 * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hb₀.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hb₀.le).trans_eq (mul_inv_cancel₀ hb₀.ne')⟩
  let K (z : Site) : ℂ := refJZ4 b m ν t x z
  let L (w : Site) : ℂ := refJZ4 b m ν t y w
  let A := referenceChainLinkRow b m ν t x
  let B := referenceChainLinkRow b m ν t y
  let C (q : Fin 4 → ℝ) : ℂ := refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q
  obtain ⟨hk, hka⟩ := referenceChain_hasSum_linkRow b hb m hν ht₀ x
  obtain ⟨hl, hlb⟩ := referenceChain_hasSum_linkRow b hb m hν ht₀ y
  have hka' : ∀ᵐ q ∂volume.restrict brillouinZone,
      HasSum (fun z => K z * exp (momentumDot q z * I)) (A q) := by rwa [← box_eq]
  have hlb' : ∀ᵐ q ∂volume.restrict brillouinZone,
      HasSum (fun w => L w * exp (momentumDot q (-w) * I)) (conj (B q)) := by
    rw [← box_eq]
    filter_upwards [hlb] with q hq
    have hh := Complex.conjCLE.toContinuousLinearMap.hasSum hq
    change HasSum (fun w => conj ((refJZ4 b m ν t y w : ℂ) * exp (momentumDot q w * I))) (conj (B q)) at hh
    simpa only [map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg,
      momentumDot, Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib, ofReal_neg, neg_mul, L, B]
      using hh
  have hC : IntegrableOn C momentumBox := (referenceChainSymbolsIntegrable b (m + 1) hν ht₁).1.ofReal
  have hC' : IntegrableOn C brillouinZone := by rwa [← box_eq]
  have hK : Summable (fun z => ‖K z‖) := by simpa only [K, Complex.norm_real] using hk
  have hL : Summable (fun w => ‖L w‖) := by simpa only [L, Complex.norm_real] using hl
  have hs := referenceChain_hasSum_fourierSandwich K L A (conj ∘ B) C hK hL hC' hka' hlb'
  have hr := Complex.reCLM.hasSum hs
  have hboundA : ∀ᵐ q ∂volume.restrict momentumBox, ‖A q‖ ≤ ∑' z, ‖K z‖ := by
    filter_upwards [hka] with q hq
    have he (z : Site) : ‖K z * exp (momentumDot q z * I)‖ = ‖K z‖ := by simp
    change HasSum (fun z => K z * exp (momentumDot q z * I)) (A q) at hq
    rw [← hq.tsum_eq]
    exact (norm_tsum_le_tsum_norm (by simp_rw [he]; exact hK)).trans_eq (by simp_rw [he])
  have hboundB : ∀ᵐ q ∂volume.restrict momentumBox, ‖conj (B q)‖ ≤ ∑' z, ‖L z‖ := by
    filter_upwards [hlb] with q hq
    have he (z : Site) : ‖L z * exp (momentumDot q z * I)‖ = ‖L z‖ := by simp
    change HasSum (fun z => L z * exp (momentumDot q z * I)) (B q) at hq
    rw [norm_conj, ← hq.tsum_eq]
    exact (norm_tsum_le_tsum_norm (by simp_rw [he]; exact hL)).trans_eq (by simp_rw [he])
  have hA := linkRow_measurable b m hν ht₀ x
  have hB := linkRow_measurable b m hν ht₀ y
  have hi : IntegrableOn (fun q => A q * C q * conj (B q)) momentumBox :=
    (hC.bdd_mul hA hboundA).mul_bdd
      (Complex.continuous_conj.comp_aestronglyMeasurable hB) hboundB
  have hresult : (fourierCoeff4 (fun q => A q * C q * (conj ∘ B) q) 0).re =
      refCovKernelZ4 b m ν t (x - y) - refGammaZ4 b m ν t x y := by
    rw [referenceChain_reverse_integral b hb m hν ht₀ x y, fourierCoeff4, ← box_eq, re_ofReal_mul]
    simp only [momentumDot, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, ofReal_zero,
      zero_mul, exp_zero, mul_one]
    change ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * RCLike.re (∫ q in momentumBox, A q * C q * conj (B q)) = _
    rw [← integral_re hi, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
    intro q _
    exact row_product_real b m ν t x y q
  rw [← hresult]
  simp only [Complex.reCLM_apply, Function.comp_apply] at hr
  refine hr.congr_fun fun z => ?_
  simp only [K, L, C, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, covariance_coeff b (m + 1) hν ht₁]

end Phi44.Proofs
