module

public import Phi44.Proofs.S7.Ref.ProfileFourier
public import Phi44.Proofs.S7.Ref.ProfileSampling

/-!
# Sampling identity for the level-zero conditional mean

A fine site is written as a coarse site times the block side plus an
integer offset. The same offset is held fixed when computing a fine
difference, including at the boundary of a block.
-/

open Complex
open scoped ComplexConjugate BigOperators

namespace Phi44.Proofs

private theorem aliasPhase_split {s N : ℕ} [NeZero s] [NeZero N]
    (x : TorusSite (s * N)) (u j : TorusSite N) (k : Fin 4 → Fin s) (d : Site)
    (hx : ∀ i, ((x i).val : ℤ) = (s : ℤ) * ((u i).val : ℤ) + d i) :
    formWave (profileAliasIndex s N (j, k)) x =
      formWave j u * profileOffsetPhase s (fun i => (torusMomentum j i : ℂ))
        (fun i => ((k i : ℕ) : ℤ)) d := by
  let l := profileAliasIndex s N (j, k)
  let p := aliasMomentum s (torusMomentum j) k
  have hw {n : ℕ} (a z : TorusSite n) :
      wavePhase a z = ∑ i, torusMomentum a i * ((z i).val : ℝ) := by
    simp only [wavePhase, torusMomentum, Nat.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpc (i : Fin 4) :
      complexAliasMomentum s (fun i => (torusMomentum j i : ℂ)) (fun i => ((k i : ℕ) : ℤ)) i =
        (p i : ℂ) := by
    simp only [complexAliasMomentum, aliasMomentum, p, Int.cast_natCast, ofReal_add, ofReal_div,
      ofReal_mul, ofReal_natCast, ofReal_ofNat]
    ring
  let M : ℤ := ∑ i, ((k i : ℕ) : ℤ) * ((u i).val : ℤ)
  have he : wavePhase l x = wavePhase j u + (∑ i, p i * (d i : ℝ)) + (M : ℝ) * (2 * Real.pi) := by
    rw [hw l x, hw j u, show torusMomentum l = p from profileAliasIndex_momentum j k]
    dsimp only [M]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi := congrArg (Int.cast : ℤ → ℝ) (hx i)
    push_cast at hxi
    rw [hxi]
    simp only [p, aliasMomentum]
    have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    field_simp [hs]
    ring
  simp only [formWave, profileOffsetPhase, hpc, ← ofReal_intCast, ← ofReal_mul, ← ofReal_sum]
  change exp ((wavePhase l x : ℂ) * I) = _
  rw [he]
  push_cast
  rw [add_mul, add_mul, exp_add, exp_add, mul_assoc (M : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

/-- The sampled profile with no fine difference gives the mean itself. -/
public theorem refProfileKernel_ofReal (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ m * N)) (u y : TorusSite N) (d : Site)
    (hx : ∀ i, ((x i).val : ℤ) = ((b ^ m : ℕ) : ℤ) * ((u i).val : ℤ) + d i) :
    (((b ^ m : ℕ) : ℂ))⁻¹ * refProfileKernel (b ^ m) N (tau b m) ν t d none u y =
      (condMean b 0 m N ν t x y : ℂ) := by
  let s := b ^ m
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  rw [condMean_zero_fourier hp ha hf hb hodd hN m hν ht x y]
  unfold refProfileKernel
  rw [mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [periodicRefProfile_ofReal hodd.pow _ ν t hν' ht.1,
    periodicRefPrecision_ofReal hodd.pow _ ν t hν' ht.1]
  simp only [formWave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  simp only [profileOffsetDifference, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := aliasPhase_split x u j k d hx
  simp only [formWave] at h
  rw [h]
  push_cast
  ring

/-- An optional fine difference of the mean corresponds to the folded
symbol with the same offset and the scaled difference multiplier. -/
public theorem refProfileKernel_difference_ofReal (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ m * N)) (u y : TorusSite N) (d : Site)
    (hx : ∀ i, ((x i).val : ℤ) = ((b ^ m : ℕ) : ℤ) * ((u i).val : ℤ) + d i) (i : Fin 4) :
    ((((b ^ m : ℕ) : ℂ)) ^ 2)⁻¹ * refProfileKernel (b ^ m) N (tau b m) ν t d (some i) u y =
      ((condMean b 0 m N ν t (x + unitSite i) y - condMean b 0 m N ν t x y : ℝ) : ℂ) := by
  let s := b ^ m
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  rw [ofReal_sub, condMean_zero_fourier hp ha hf hb hodd hN m hν ht (x + unitSite i) y,
    condMean_zero_fourier hp ha hf hb hodd hN m hν ht x y]
  unfold refProfileKernel
  rw [← mul_sub]
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hfac : (((s : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 4)⁻¹) =
      (s : ℂ)⁻¹ * ((N : ℂ) ^ 4)⁻¹ * (s : ℂ)⁻¹ := by ring_nf
  rw [← mul_assoc, hfac, mul_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [periodicRefProfile_ofReal hodd.pow _ ν t hν' ht.1,
    periodicRefPrecision_ofReal hodd.pow _ ν t hν' ht.1]
  simp only [formWave_plus, profileOffsetDifference]
  simp only [formWave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := aliasPhase_split x u j k d hx
  simp only [formWave] at h
  rw [h]
  have hp' : complexAliasMomentum s (fun l => (torusMomentum j l : ℂ))
      (fun l => ((k l : ℕ) : ℤ)) i = (torusMomentum (profileAliasIndex s N (j, k)) i : ℂ) := by
    rw [profileAliasIndex_momentum]
    simp only [complexAliasMomentum, aliasMomentum, Int.cast_natCast, ofReal_add, ofReal_div,
      ofReal_mul, ofReal_natCast, ofReal_ofNat]
    ring
  rw [hp']
  have hsc : (b : ℂ) ^ m = (s : ℂ) := (Nat.cast_pow b m).symm
  push_cast
  simp only [hsc]
  field_simp [hs]
  ring_nf
  rw [mul_comm I]
  ring

end Phi44.Proofs
