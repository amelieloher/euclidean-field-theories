module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Phi44.Proofs.S8a.StepCCont.Hessian
import Phi44.Proofs.S8a.StepCCont.Lattice
import Phi44.Proofs.S7.Entry.Jets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Removing the trial mass before applying Lemma 8.5

The fitted mass becomes zero, while the stiffness, the coupling and all
four remainder bounds stay the same (paper lines 1863–1865).
-/

open Matrix MeasureTheory Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν t r g θ ρ ε : ℝ} {H : TorusField N → ℝ}

private theorem mass_hessian (hT : (refInvDerivT b m N ν t).IsSymm) (z : TorusField N)
    (x y : TorusSite N) :
    hessian (massQuad b m N ν t) z x y = refInvDerivT b m N ν t x y := by
  let T := refInvDerivT b m N ν t
  have he : massQuad b m N ν t = Entry.siteEnergy T (fun _ => 0) := by
    funext w
    simp [massQuad, T, Entry.siteEnergy, div_eq_mul_inv, mul_comm]
  rw [he]
  change iteratedFDeriv ℝ 2 (Entry.siteEnergy T (fun _ => 0)) z
    (fun i => Pi.single (![x, y] i) 1) = _
  rw [Entry.siteEnergy_second T contDiff_const]
  simp [dotProduct, mulVec, Pi.single_apply, hT.apply y x, T]

/-- The input to Lemma 8.5 in Step 1 is the energy with its fitted mass
term removed. Its remainder has the original size even with a nonzero
mass allowance in the input window. -/
public theorem stepCCont_remove_mass
    (hc : RemainderLE b m N ρ θ t H ν r g ε)
    (hT : (refInvDerivT b m N ν t).IsSymm)
    (hTot : matrixTotal (refInvDerivT b m N ν t) ≠ 0) :
    RemainderLE b m N ρ θ t (fun z => H z - ν * r * massQuad b m N ν t z) ν 0 g ε := by
  obtain ⟨⟨hb, ho, hN, hθ, hCoords⟩, h2, h4, h6, h8⟩ := hc
  obtain ⟨⟨ht, hir, hH, he, hs, hi⟩, hν, hi4, hi6, hPsi, hr, hg⟩ := hCoords
  let Q := massQuad b m N ν t
  let K := fun z => H z - ν * r * Q z
  let T := refInvDerivT b m N ν t
  have hQ : ContDiff ℝ ∞ Q := stepCCont_quadratic_smooth T
  have hK : ContDiff ℝ 8 K := hH.sub (contDiff_const.mul (hQ.of_le (by simp)))
  have hHigher (k : ℕ) (hk : 3 ≤ k) (hk8 : k ≤ 8) (z : TorusField N) (xs : Fin k → TorusSite N) :
      derivEntry k K z xs = derivEntry k H z xs := by
    have hh : ContDiff ℝ k H := hH.of_le (by exact_mod_cast hk8)
    have hq : ContDiff ℝ k Q := hQ.of_le (by simp)
    change iteratedFDeriv ℝ k (fun w => H w - (ν * r) • Q w) z
      (fun i => Pi.single (xs i) 1) = _
    rw [fun_iteratedFDeriv_sub_apply hh.contDiffAt (hq.const_smul _).contDiffAt, _root_.sub_apply,
      iteratedFDeriv_const_smul_apply' hq.contDiffAt]
    have hz : iteratedFDeriv ℝ k Q z = 0 := stepCCont_quad_deriv_zero hk T z
    rw [hz]
    simp only [smul_zero, _root_.zero_apply, sub_zero, derivEntry]
  have hPoint (z : TorusField N) (x y : TorusSite N) :
      hessian K z x y = hessian H z x y - (ν * r) * T x y := by
    have hh : ContDiff ℝ 2 H := hH.of_le (by norm_num)
    have hq : ContDiff ℝ 2 Q := hQ.of_le (by simp)
    change iteratedFDeriv ℝ 2 (fun w => H w - (ν * r) • Q w) z
      (fun i => Pi.single (![x, y] i) 1) = _
    rw [fun_iteratedFDeriv_sub_apply hh.contDiffAt (hq.const_smul _).contDiffAt, _root_.sub_apply,
      iteratedFDeriv_const_smul_apply' hq.contDiffAt, _root_.smul_apply, smul_eq_mul]
    exact congrArg (fun w => hessian H z x y - (ν * r) * w) (mass_hessian hT z x y)
  have hI (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) (xs : Fin 2 → TorusSite N) :
      Integrable (fun z => derivEntry 2 K z xs) (refLaw b m N p t) := by
    have h := fun z => hPoint z (xs 0) (xs 1)
    have hx : ![xs 0, xs 1] = xs := by ext i; fin_cases i <;> rfl
    simp only [hessian, of_apply, hx] at h
    simp_rw [h]
    let := stepCCont_refLaw_probability (b := b) (m := m) (N := N) (ν := p) (t := t)
    exact (hi p hp xs).sub (integrable_const _)
  have hB : coordB b m N t K ν = coordB b m N t H ν - (ν * r) • T := by
    let := stepCCont_refLaw_probability (b := b) (m := m) (N := N) (ν := ν) (t := t)
    ext x y
    simp only [coordB, refAvgHessian, Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hPoint]
    have hiH : Integrable (fun φ => hessian H φ x y) (refLaw b m N ν t) := hi ν hν ![x, y]
    rw [integral_sub hiH (integrable_const (ν * r * T x y)),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have h4eq : refAvgDeriv b m N ν t 4 K = refAvgDeriv b m N ν t 4 H := by
    funext xs
    unfold refAvgDeriv
    simp_rw [hHigher 4 (by decide) (by decide)]
  have h6eq : refAvgDeriv b m N ν t 6 K = refAvgDeriv b m N ν t 6 H := by
    funext xs
    unfold refAvgDeriv
    simp_rw [hHigher 6 (by decide) (by decide)]
  have hTotK : matrixTotal (coordB b m N t K ν) = 0 := by
    rw [hB]
    simpa only [matrixTotal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      sum_sub_distrib, ← mul_sum] using sub_eq_zero.mpr hr.symm
  have hSecondK : secondMoment (coordB b m N t K ν) = 0 := by
    rw [hB]
    change secondMoment (coordB b m N t H ν) -
      matrixTotal (coordB b m N t H ν) * secondMoment T / matrixTotal T = 0 at hPsi
    have htT : matrixTotal T ≠ 0 := hTot
    rw [← hr, show ν * r * matrixTotal T * secondMoment T / matrixTotal T =
      (ν * r) * secondMoment T by field_simp [htT]] at hPsi
    simpa only [secondMoment, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_sub, sum_sub_distrib, mul_left_comm (firstCoordSq _) (ν * r), ← mul_sum] using hPsi
  have hEven (z : TorusField N) : K (-z) = K z := by
    have hEvenQ : Q (-z) = Q z := by
      change 1 / 2 * ((-z) ⬝ᵥ (T *ᵥ (-z))) = 1 / 2 * (z ⬝ᵥ (T *ᵥ z))
      simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    change H (-z) - ν * r * Q (-z) = H z - ν * r * Q z
    rw [he, hEvenQ]
  obtain ⟨hsQ1, hsQ2, hsQ3⟩ := stepCCont_massQuad_lattice (b := b) (m := m) (N := N) (ν := ν) (t := t)
  have hSymK : IsLatticeSymmetric K :=
    ⟨fun a z => congrArg₂ (· - ν * r * ·) (hs.1 a z) (hsQ1 a z),
      fun σ z => congrArg₂ (· - ν * r * ·) (hs.2.1 σ z) (hsQ2 σ z),
      fun i z => congrArg₂ (· - ν * r * ·) (hs.2.2 i z) (hsQ3 i z)⟩
  have hCoordK : IsCoords b m N θ t K ν 0 g := by
    refine ⟨⟨ht, hir, hK, hEven, hSymK, hI⟩, hν, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hHigher 4 (by decide) (by decide)] using hi4
    · simpa only [hHigher 6 (by decide) (by decide)] using hi6
    · simp only [coordPsi, shapeDefect, hSecondK, hTotK, zero_mul, zero_div, sub_zero]
    · simp only [hTotK, mul_zero, zero_mul]
    · rwa [h4eq]
  change RemainderLE b m N ρ θ t K ν 0 g ε
  refine ⟨⟨hb, ho, hN, hθ, hCoordK⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [coordF2, hB, mul_zero, zero_smul, sub_zero] using h2
  · simpa only [coordF4, h4eq] using h4
  · simpa only [h6eq] using h6
  · simpa only [hHigher 8 (by decide) le_rfl] using h8

end Phi44.Proofs
