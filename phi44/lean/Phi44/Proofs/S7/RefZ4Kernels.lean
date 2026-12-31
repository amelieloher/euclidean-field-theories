module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.S7.RefAlias
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Periodization and mass-zero limits of the reference chain

At fixed positive mass the five kernels periodize by Poisson summation
(paper lines 660 and 1667). The mass-zero kernels are the limits of their
Fourier integrals by dominated convergence (line 790).
-/

open Filter MeasureTheory Complex
open scoped Matrix Topology

namespace Phi44.Proofs

open RefZ4Fourier

private theorem coeff_re {F : (Fin 4 → ℝ) → ℂ} (hF : Continuous F) (z : Site) :
    (fourierCoeff4 F z).re = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ q in momentumBox, (F q * phase q z).re := by
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hp : Continuous (fun q => phase q z) := by unfold phase momentumDot; fun_prop
  have hi : IntegrableOn (fun q => F q * phase q z) momentumBox :=
    (hF.mul hp).continuousOn.integrableOn_compact hc
  have he : brillouinZone = momentumBox := by rw [brillouinZone, momentumBox, Set.pi_univ_Icc]
  rw [fourierCoeff4, he, re_ofReal_mul]
  congr 1
  exact (integral_re hi).symm

private theorem coeff_real {S : (Fin 4 → ℝ) → ℝ} (hS : Continuous (fun q => (S q : ℂ))) (z : Site) :
    (fourierCoeff4 (fun q => (S q : ℂ)) z).re = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ q in momentumBox, S q * Real.cos (∑ j, q j * (z j : ℝ)) := by
  simp only [coeff_re hS, phase, momentumDot, re_ofReal_mul, exp_ofReal_mul_I_re]

private theorem phase_pair_re (p r : Fin 4 → ℝ) (x y : Site) (a : ℝ) :
    ((a : ℂ) * phase p x * phase r (-y)).re =
      a * Real.cos (∑ j, (p j * (x j : ℝ) - r j * (y j : ℝ))) := by
  rw [mul_assoc, re_ofReal_mul]
  unfold phase momentumDot
  rw [← exp_add, ← add_mul, ← ofReal_add, exp_ofReal_mul_I_re]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

private theorem phase_mean_re (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    (x y : Site) (a : ℝ) :
    ((a : ℂ) * phase (aliasMomentum s q k) x * phase q (-y)).re =
      a * Real.cos (∑ j, aliasMomentum s q k j * ((x j : ℝ) - (s : ℝ) * (y j : ℝ))) := by
  rw [← phase_fold s q k (-y), smul_neg, phase_pair_re]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_sub]

private theorem gamma_coeff {b : ℕ} [NeZero b] (m : ℕ) (ν t : ℝ) (x y z : Site)
    (hc : Continuous (gammaMultiplier b m ν t x y)) :
    (fourierCoeff4 (gammaMultiplier b m ν t x y) z).re =
      refGammaZ4 b m ν t (x + (b : ℤ) • z) y := by
  rw [coeff_re hc, refGammaZ4, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [gammaMultiplier, mul_assoc, ← ofReal_natCast, ← ofReal_pow, ← ofReal_inv,
    re_ofReal_mul, Finset.sum_mul, re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have he : phase (aliasMomentum b q k) (x + (b : ℤ) • z) =
      phase (aliasMomentum b q k) x * phase q z := by rw [phase_add, phase_fold]
  rw [← phase_pair_re (aliasMomentum b q k) (aliasMomentum b q l), he]
  ring_nf
  rw [mul_comm _ ((gammaSymbol b m ν t q k l : ℝ) : ℂ), re_ofReal_mul]

private theorem link_coeff {b : ℕ} [NeZero b] (m : ℕ) (ν t : ℝ) (x y z : Site)
    (hc : Continuous (linkMultiplier b m ν t x y)) :
    (fourierCoeff4 (linkMultiplier b m ν t x y) z).re =
      refJZ4 b m ν t (x + (b : ℤ) • z) y := by
  rw [coeff_re hc, refJZ4, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [linkMultiplier, mul_assoc, ← ofReal_natCast, ← ofReal_inv,
    re_ofReal_mul, Finset.sum_mul, re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← phase_mean_re b q k, phase_add, phase_fold]
  ring_nf
  rw [mul_comm _ ((linkSymbol b m ν t q k : ℝ) : ℂ), re_ofReal_mul]

private theorem mean_coeff {b : ℕ} [NeZero b] (i m : ℕ) (ν t : ℝ) (x y z : Site)
    (hc : Continuous (meanMultiplier b i m ν t x y)) :
    (fourierCoeff4 (meanMultiplier b i m ν t x y) z).re =
      condMeanZ4 b i m ν t (x + ((b ^ (m - i) : ℕ) : ℤ) • z) y := by
  rw [coeff_re hc, condMeanZ4, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [meanMultiplier, mul_assoc, ← ofReal_natCast, ← ofReal_pow, ← ofReal_inv,
    re_ofReal_mul, Finset.sum_mul, re_sum]
  rw [← Nat.cast_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← phase_mean_re (b ^ (m - i)) q k, phase_add, phase_fold]
  ring_nf
  rw [mul_comm _ ((condMeanSymbol b i m ν t q k : ℝ) : ℂ), re_ofReal_mul]

private theorem poisson_hasSum (h : TorusPoissonSummation.Stmt) {F : (Fin 4 → ℝ) → ℂ}
    (hc : Continuous F) (hp : ∀ q j, F (Function.update q j (q j + 2 * Real.pi)) = F q)
    (hs : Summable (fun z : Site => ‖fourierCoeff4 F z‖)) (N : ℕ) [NeZero N] (z : Site) :
    HasSum (fun v : Site => (fourierCoeff4 F (z + (N : ℤ) • v)).re)
      (((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N, F (torusMomentum j) * phase (torusMomentum j) z).re := by
  have hh := h F hc hp hs N z
  have hsum := (hs.comp_injective (refZ4_period_injective N z)).of_norm
  rw [show (fun j : TorusSite N => F (torusMomentum j) * phase (torusMomentum j) z) =
      (fun j => F (torusMomentum j) * exp (momentumDot (torusMomentum j) z * I)) from rfl, hh]
  exact Complex.hasSum_re hsum.hasSum

private theorem coarse_offset (s N : ℕ) (x v : Site) :
    x + (s : ℤ) • ((N : ℤ) • v) = x + ((s * N : ℕ) : ℤ) • v := by
  rw [smul_smul, Nat.cast_mul]

/-- Poisson periodization for the reference chain, including the subsequent mass-zero limits. -/
public theorem referenceZ4Limit (h1 : Phi44.TorusPoissonSummation.Stmt)
    (h2 : Phi44.GaussianReference.planeWave.Stmt) (_h3 : Phi44.ReferenceChain.onZ4.Stmt) :
    Phi44.ReferenceZ4.limit.Stmt := by
  intro b _ hb ho m ν hν
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  refine ⟨fun _ ht => referenceChainSymbolsIntegrable b m hν ht, ?_,
    refZ4_kernels_massLimit b m hν⟩
  intro N _ hN t ht
  have ha := gaussianReferenceAlias_of torusFourier h1 contourShiftPeriodic h2
  obtain ⟨⟨hc, hcs⟩, ⟨hi, his⟩⟩ := covarianceData b ho m hν'.le ht.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hh := poisson_hasSum h1 hc (fun q j => by rw [refSymbol_periodic b m ho]) hcs N
      (torusLift x - torusLift y)
    rw [← covEntry ha hb ho hN m hν ht.1] at hh
    simpa only [coeff_real hc, refCovKernelZ4, ofReal_re] using hh
  · intro x y
    have hh := poisson_hasSum h1 hi (fun q j => by rw [refSymbol_periodic b m ho]) his N
      (torusLift x - torusLift y)
    rw [← invEntry ha hb ho hN m hν ht.1] at hh
    simpa only [coeff_real hi, refInvZ4, ofReal_re] using hh
  · intro x y
    obtain ⟨hg, hgp, hgs⟩ := gammaData b ho m hν'.le ht.1 (torusLift x) (torusLift y)
    have hh := poisson_hasSum h1 hg hgp hgs N 0
    simp only [zero_add, phase, momentumDot, Pi.zero_apply, Int.cast_zero, mul_zero,
      Finset.sum_const_zero, ofReal_zero, zero_mul, exp_zero, mul_one] at hh
    rw [← gammaEntry h2 ha hb ho hN m hν ht.1] at hh
    simpa only [gamma_coeff _ _ _ _ _ _ hg, coarse_offset, ofReal_re] using hh
  · intro x y
    obtain ⟨hj, hjp, hjs⟩ := linkData b ho m hν'.le ht.1 (torusLift x) (torusLift y)
    have hh := poisson_hasSum h1 hj hjp hjs N 0
    have hz (q : Fin 4 → ℝ) : phase q 0 = 1 := by simp [phase, momentumDot]
    simp only [zero_add, hz, mul_one] at hh
    rw [← linkEntry ha hb ho hN m hν ht.1] at hh
    simpa only [link_coeff _ _ _ _ _ _ hj, coarse_offset, ofReal_re] using hh
  · intro i _ x y
    obtain ⟨hj, hjp, hjs⟩ := meanData b ho i m hν'.le ht.1 (torusLift x) (torusLift y)
    have hh := poisson_hasSum h1 hj hjp hjs N 0
    have hz (q : Fin 4 → ℝ) : phase q 0 = 1 := by simp [phase, momentumDot]
    simp only [zero_add, hz, mul_one] at hh
    rw [← meanEntry ha hb ho hN i m hν ht.1] at hh
    simpa only [mean_coeff _ _ _ _ _ _ _ hj, coarse_offset, ofReal_re] using hh

end Phi44.Proofs
