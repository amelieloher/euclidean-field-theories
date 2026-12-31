module

public import Phi44.Proofs.S1011.Cov.ContinuousAliasMass
public import Phi44.Proofs.S1011.Cov.TestLimit
import Mathlib.Tactic.Ring

/-!
# Continuous densities for the actual and reference level fields

Folding the spin density through the observation stencil gives the continuous
level density. The reference density uses the same alias map with the
positive terminal mass in the denominator (paper lines 2985–2989).
-/

open Filter MeasureTheory UnitAddTorus
open scoped Topology

namespace Phi44.Proofs

private abbrev MomentumTorus := UnitAddTorus (Fin 4)

private theorem chi_fold_surj (s : ℕ) [NeZero s] :
    Function.Surjective (fun p : MomentumTorus => s • p) := by
  intro q
  obtain ⟨p, rfl⟩ := covariance_momentumQuotient_surjective q
  refine ⟨covariance_momentumQuotient ((s : ℝ)⁻¹ • p), ?_⟩
  change s • covariance_momentumQuotient ((s : ℝ)⁻¹ • p) = _
  rw [← covariance_momentumQuotient_nsmul]
  congr 1
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℝ) ≠ 0), one_mul]

/-- The finite averaging over aliases preserves continuity. -/
public theorem chi_aliasAverage_continuous (s : ℕ) [NeZero s] {F : UnitAddTorus (Fin 4) → ℝ}
    (hF : Continuous F) : Continuous (covariance_aliasAverage s F) := by
  have hc : Continuous (fun p : MomentumTorus => s • p) := continuous_nsmul s
  have hq := hc.isClosedMap.isQuotientMap hc (chi_fold_surj s)
  apply hq.continuous_iff.mpr
  change Continuous (fun p : MomentumTorus => covariance_aliasAverage s F (s • p))
  simp_rw [covariance_aliasAverage_fold]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    hF.comp (continuous_id.add_const (covariance_kernelPoint s k)))

/-- The coarse spectrum is obtained by averaging the smoothed spin spectrum
and the first Gaussian noise over the aliases, then adding the later noise. -/
@[expose] public noncomputable def chi_level_density (s : ℕ) [NeZero s] (τ : ℝ)
    (S : C(UnitAddTorus (Fin 4), ℝ)) : C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun q => τ + (s : ℝ) ^ 2 * covariance_aliasAverage s
    (fun p => covariance_torusBlockWeight s p *
      (covariance_torusSmoothing p ^ 2 * S p + covariance_torusSmoothing p / 64)) q,
    continuous_const.add (continuous_const.mul (chi_aliasAverage_continuous s
      ((covariance_torusBlockWeight s).continuous.mul
        (((covariance_torusSmoothing.continuous.pow 2).mul S.continuous).add
          (covariance_torusSmoothing.continuous.div_const 64)))))⟩

/-- The massive reference integrand has a continuous extension to the
entire fine momentum torus. -/
@[expose] public noncomputable def chi_reference_fine (s : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun p => covariance_torusBlockWeight s p * ((s : ℝ) ^ 2 * covariance_torusSmoothing p) /
      (ν * (s : ℝ) ^ 2 * covariance_torusDispersion p + t * covariance_torusSmoothing p),
    (((covariance_torusBlockWeight s).continuous).mul
      (continuous_const.mul covariance_torusSmoothing.continuous)).div
      ((continuous_const.mul covariance_torusDispersion.continuous).add
        (continuous_const.mul covariance_torusSmoothing.continuous))
      fun p => (add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) (by
          obtain ⟨q, rfl⟩ := covariance_momentumQuotient_surjective p
          rw [covariance_torusDispersion_eval]
          unfold omegaSymbol
          exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))))
        (mul_pos ht ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (covariance_torusSmoothing_bounds p).1))).ne'⟩

/-- The reference spectrum at a positive mass, extended continuously off the
wave grid. -/
@[expose] public noncomputable def chi_reference_density (s : ℕ) [NeZero s] (τ : ℝ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) : C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun q => τ + (s : ℝ) ^ 2 * covariance_aliasAverage s (chi_reference_fine s hν ht) q,
    continuous_const.add (continuous_const.mul
      (chi_aliasAverage_continuous s (chi_reference_fine s hν ht).continuous))⟩

private theorem chi_aliasF_zero_offcenter {s : ℕ} [NeZero s] {k : Fin 4 → Fin s} (hk : k ≠ 0) :
    aliasF s 0 k = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hn : (k i).val ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hki : (0 : ℝ) < (k i).val := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlt : ((k i).val : ℝ) < s := by exact_mod_cast (k i).isLt
  have hp : 0 < (k i).val * Real.pi / (s : ℝ) := by positivity
  have hpi : (k i).val * Real.pi / (s : ℝ) < Real.pi := by
    exact (div_lt_iff₀ hs).mpr (by nlinarith only [mul_lt_mul_of_pos_right hlt Real.pi_pos])
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have he : aliasMomentum s 0 k i / 2 = (k i).val * Real.pi / (s : ℝ) := by
    simp [aliasMomentum]
    ring
  have hnum : (s : ℝ) * aliasMomentum s 0 k i / 2 = (k i).val * Real.pi := by
    rw [mul_div_assoc, he]
    field_simp
  rw [aliasFactor, ite_eq_right, hnum, Real.sin_nat_mul_pi, zero_div]
  rw [he]
  exact (Real.sin_pos_of_pos_of_lt_pi hp hpi).ne'

private theorem chi_alias_zero {s : ℕ} [NeZero s] (hs : Odd s) (F : MomentumTorus → ℝ) :
    covariance_aliasAverage s (fun p => covariance_torusBlockWeight s p * F p) 0 =
      (s : ℝ)⁻¹ ^ 4 * F 0 := by
  classical
  have he (k : Fin 4 → Fin s) (i : Fin 4) :
      ((ZMod.finEquiv s (k i)).val : ℝ) = (k i).val := by
    cases s with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  let e : (Fin 4 → Fin s) ≃ (Fin 4 → ZMod s) :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv s).toEquiv
  have hpoint (k : Fin 4 → Fin s) :
      covariance_kernelPoint s (e k) = covariance_momentumQuotient (aliasMomentum s 0 k) := by
    funext i
    change ((↑((ZMod.finEquiv s) (k i)).val / (s : ℝ) : ℝ) : UnitAddCircle) =
      ((aliasMomentum s 0 k i / (2 * Real.pi) : ℝ) : UnitAddCircle)
    congr 1
    rw [he, aliasMomentum, Pi.zero_apply, zero_add]
    field_simp [Real.pi_ne_zero]
  have hp0 : covariance_momentumQuotient (aliasMomentum s 0 (0 : Fin 4 → Fin s)) = 0 := by
    funext i
    simp [covariance_momentumQuotient, aliasMomentum]
  have hw0 : aliasF s 0 (0 : Fin 4 → Fin s) = 1 := by
    simp [aliasF, aliasMomentum, aliasFactor]
  nth_rw 1 [← nsmul_zero s]
  rw [covariance_aliasAverage_fold, ← e.sum_comp]
  simp only [zero_add, hpoint, covariance_torusBlockWeight_eval s hs]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin 4 → Fin s)]
  · rw [hp0, hw0, one_pow, one_mul]
  · intro k _ hne
    rw [chi_aliasF_zero_offcenter hne, zero_pow (by decide : 2 ≠ 0), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem chi_smoothing_zero : covariance_torusSmoothing (0 : MomentumTorus) = 1 := by
  have hq : covariance_momentumQuotient (0 : Fin 4 → ℝ) = 0 := by
    funext i
    simp [covariance_momentumQuotient]
  rw [← hq, covariance_torusSmoothing_eval]
  simp [omegaSymbol]

private theorem chi_dispersion_zero : covariance_torusDispersion (0 : MomentumTorus) = 0 := by
  have hq : covariance_momentumQuotient (0 : Fin 4 → ℝ) = 0 := by
    funext i
    simp [covariance_momentumQuotient]
  rw [← hq, covariance_torusDispersion_eval]
  simp [omegaSymbol]

/-- At zero momentum, the level spectral density gives the susceptibility
plus the two Gaussian contributions in line 2985. -/
public theorem chi_level_density_zero (s : ℕ) [NeZero s] (hs : Odd s) (τ : ℝ)
    (S : C(UnitAddTorus (Fin 4), ℝ)) :
    chi_level_density s τ S 0 = τ + (s : ℝ)⁻¹ ^ 2 * (S 0 + 1 / 64) := by
  change τ + (s : ℝ) ^ 2 * covariance_aliasAverage s
    (fun p => covariance_torusBlockWeight s p *
      (covariance_torusSmoothing p ^ 2 * S p + covariance_torusSmoothing p / 64)) 0 = _
  rw [chi_alias_zero hs, chi_smoothing_zero, one_pow, one_mul, ← mul_assoc]
  have hsn : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  congr 1
  field_simp [hsn]

/-- At zero momentum, the Gaussian reference has susceptibility `1/t`
plus the later observation noise. -/
public theorem chi_reference_density_zero (s : ℕ) [NeZero s] (hs : Odd s) (τ : ℝ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    chi_reference_density s τ hν ht 0 = τ + 1 / t := by
  change τ + (s : ℝ) ^ 2 * covariance_aliasAverage s (fun p =>
    covariance_torusBlockWeight s p * ((s : ℝ) ^ 2 * covariance_torusSmoothing p) /
      (ν * (s : ℝ) ^ 2 * covariance_torusDispersion p + t * covariance_torusSmoothing p)) 0 = _
  simp_rw [mul_div_assoc]
  rw [chi_alias_zero hs, chi_smoothing_zero, chi_dispersion_zero, mul_zero, mul_one, zero_add]
  have hsn : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  congr 1
  field_simp [hsn, ht.ne']

end Phi44.Proofs
