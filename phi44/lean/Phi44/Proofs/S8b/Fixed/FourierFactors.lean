module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S8b.Fixed.MomentumIntegral
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Phi44.Proofs.S7.RefZ4Kernels.Torus

/-! Real square-root Fourier factors for the common Gaussian draws
at the two scheduled masses (paper line 2436). -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs.Fixed

/-- Sampling the covariance multiplier is unchanged by taking the centered lift. -/
public theorem refSymbol_centered {b N : ℕ} [NeZero b] [NeZero N]
    (ho : Odd b) (m : ℕ) (ν t : ℝ) (j : TorusSite N) :
    refSymbol b m ν t (torusMomentum j) = refSymbol b m ν t (centeredMomentum j) := by
  let v : Site := fun k => if (j k).val ≤ N / 2 then 0 else N
  let w : Site := fun k => if (j k).val ≤ N / 2 then 0 else 1
  have he (k : Fin 4) : (v k : ℝ) = (N : ℝ) * (w k : ℝ) := by
    by_cases h : (j k).val ≤ N / 2 <;> simp [v, w, h]
  have hq : torusMomentum j = fun k => centeredMomentum j k + 2 * Real.pi * (w k : ℝ) := by
    funext k
    have hu := congrArg (fun a : ℤ => (a : ℝ)) (ZMod.val_eq_ite_valMinAbs (j k))
    push_cast at hu
    have hv : ((j k).val : ℝ) = ((j k).valMinAbs : ℝ) + (v k : ℝ) := by
      by_cases h : (j k).val ≤ N / 2 <;> simpa [v, h] using hu
    rw [he] at hv
    simp only [torusMomentum, centeredMomentum, hv]
    have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN₀]
  rw [hq, referenceChain_refSymbolTranslate b ho]

private noncomputable def spectralFactor {N : ℕ} [NeZero N] (σ : TorusSite N → ℝ) :
    Matrix (TorusSite N) (TorusSite N ⊕ TorusSite N) ℝ :=
  fun x => Sum.elim
    (fun j => (N : ℝ)⁻¹ ^ 2 * σ j * Real.cos (momentumDot (torusMomentum j) (torusLift x)))
    (fun j => (N : ℝ)⁻¹ ^ 2 * σ j * Real.sin (momentumDot (torusMomentum j) (torusLift x)))

private theorem spectralFactor_mul_transpose {N : ℕ} [NeZero N] (σ : TorusSite N → ℝ)
    (x y : TorusSite N) :
    (spectralFactor σ * (spectralFactor σ)ᵀ) x y =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, (σ j) ^ 2 *
        Real.cos (momentumDot (torusMomentum j) (torusLift x - torusLift y)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply, spectralFactor, Sum.elim_inl, Sum.elim_inr]
  have h : momentumDot (torusMomentum j) (torusLift x - torusLift y) =
      momentumDot (torusMomentum j) (torusLift x) -
        momentumDot (torusMomentum j) (torusLift y) := by
    simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
  rw [h, Real.cos_sub]
  ring

private theorem spectralFactor_sub {N : ℕ} [NeZero N] (σ σ' : TorusSite N → ℝ) :
    spectralFactor σ - spectralFactor σ' = spectralFactor (σ - σ') := by
  ext x j
  cases j <;> simp [spectralFactor, sub_mul, mul_sub]

/-- Covariance factors with the same Fourier coordinates at both masses.
The diagonal increment covariance is exactly the normalized spectral sum. -/
public theorem refCov_mass_factors {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t t' : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (ht' : 0 < t')
    (hpos : ∀ j : TorusSite N,
      0 ≤ refSymbol b m ν t (centeredMomentum j) ∧ 0 ≤ refSymbol b m ν t' (centeredMomentum j)) :
    ∃ S T : Matrix (TorusSite N) (TorusSite N ⊕ TorusSite N) ℝ,
      S * Sᵀ = refCov b m N ν t ∧ T * Tᵀ = refCov b m N ν t' ∧
      ∀ x : TorusSite N, ((T - S) * (T - S)ᵀ) x x =
        (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
          (√(refSymbol b m ν t (centeredMomentum j)) - √(refSymbol b m ν t' (centeredMomentum j))) ^ 2 := by
  let σ (u : ℝ) (j : TorusSite N) := √(refSymbol b m ν u (centeredMomentum j))
  have hfac (u : ℝ) (hu : 0 < u) (hp : ∀ j : TorusSite N,
      0 ≤ refSymbol b m ν u (centeredMomentum j)) :
      spectralFactor (σ u) * (spectralFactor (σ u))ᵀ = refCov b m N ν u := by
    ext x y
    rw [spectralFactor_mul_transpose]
    have he := congrArg Complex.re (RefZ4Fourier.covEntry ha hb ho hN m hν hu x y)
    have hcast : ((N : ℂ) ^ 4)⁻¹ = (((N : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) := by push_cast; rw [inv_pow]
    rw [hcast] at he
    simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum, RefZ4Fourier.phase,
      Complex.exp_ofReal_mul_I_re] at he
    simp_rw [σ, Real.sq_sqrt (hp _), ← refSymbol_centered ho]
    exact he.symm
  refine ⟨spectralFactor (σ t), spectralFactor (σ t'), hfac t ht (fun j => (hpos j).1),
    hfac t' ht' (fun j => (hpos j).2), fun x => ?_⟩
  rw [spectralFactor_sub, spectralFactor_mul_transpose]
  simp only [sub_self, momentumDot, Int.cast_zero, mul_zero, sum_const_zero,
    Real.cos_zero, mul_one, Pi.sub_apply, σ]
  congr 1
  exact sum_congr rfl fun j _ => by ring

end Phi44.Proofs.Fixed
