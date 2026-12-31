module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S7.Ref.RealSymbol

/-! The precision-to-covariance comparison at positive stop mass (paper line 2989).
Adapted from `Phi44/Proofs/S1011/Cov/ReferenceComparison.lean`. -/

namespace Phi44.Proofs

open Complex

private theorem chi_abs_sub_le_of_inv_sub_le {u v A E : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hvA : v ≤ A) (hE : E ≤ (2 * A)⁻¹) (h : |u⁻¹ - v⁻¹| ≤ E) :
    |u - v| ≤ 2 * A ^ 2 * E := by
  have hA := hv.trans_le hvA
  have ha : (2 * A)⁻¹ ≤ u⁻¹ := by
    have hl := (abs_le.mp h).1
    have hv' := inv_anti₀ hv hvA
    have hh : A⁻¹ = 2 * (2 * A)⁻¹ := by field_simp [hA.ne']
    linarith only [hl, hv', hE, hh]
  have huA : u ≤ 2 * A :=
    (inv_le_inv₀ (by positivity) hu).mp ha
  have hprod : u * v ≤ 2 * A ^ 2 := by
    calc
      _ ≤ (2 * A) * A := mul_le_mul huA hvA hv.le (by positivity)
      _ = _ := by ring
  have hE0 := (abs_nonneg _).trans h
  have heq : u - v = -(u * v * (u⁻¹ - v⁻¹)) := by field_simp [hu.ne', hv.ne']; ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hu.le hv.le)]
  exact mul_le_mul hprod h (abs_nonneg _) (by positivity)

/-- The finite-torus comparison at positive terminal mass.
The returned constant is independent of the level, the size of the torus, and the mass. -/
public theorem chi_ref_symbol_comparison
    (ha : GaussianReference.alias.Stmt) (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ) {ν t δ u E : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (j : TorusSite N)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hu : 0 < u)
    (hE : E ≤ (2 * (36 / δ))⁻¹)
    (herr : ‖((u⁻¹ : ℝ) : ℂ) - (convSymbol (refCov b m N ν t) j)⁻¹‖ ≤ E) :
    let a := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
      aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
    |u - a| ≤ 2 * (36 / δ) ^ 2 * E := by
  intro a
  have hsym : convSymbol (refCov b m N ν t) j = (a : ℂ) := by
    simpa only [convSymbol, a, wavePhase, Pi.zero_apply, ZMod.val_zero, mul_zero, Nat.cast_zero, ofReal_zero,
      Finset.sum_const_zero, zero_div, zero_mul, exp_zero, mul_one] using
      ha b hb hodd N hN m ν hν t ht.1 j 0
  have hω : 0 ≤ omegaSymbol (torusMomentum j) := by
    unfold omegaSymbol
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hw : 0 < omegaSymbol (torusMomentum j) + t := by linarith only [hδ, hδt, hω]
  obtain ⟨hl, hh⟩ := refCov_symbol_bounds hp hf hb hodd m hν ht j
  have hpos : 0 < a := (div_pos (by norm_num) hw).trans_le hl
  have hA : a ≤ 36 / δ :=
    hh.trans (div_le_div_of_nonneg_left (by norm_num) hδ (by linarith only [hδt, hω]))
  rw [hsym, ← ofReal_inv a, ← ofReal_sub, norm_real, Real.norm_eq_abs] at herr
  exact chi_abs_sub_le_of_inv_sub_le hu hpos hA hE herr

end Phi44.Proofs
