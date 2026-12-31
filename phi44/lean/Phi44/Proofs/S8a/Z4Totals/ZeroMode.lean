module

public import Phi44.Statements.S8a.ReferenceZ4

/-!
# The zero Fourier mode of the inverse reference

The two Fourier series give the inverse and mass derivative totals at zero
momentum, including at mass zero (paper line 1746).
-/

namespace Phi44.Proofs.Z4Totals

private theorem factor_at_zero (s : ℕ) [NeZero s] (k : Fin s) :
    aliasFactor s ((2 * Real.pi * (k : ℕ)) / s) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, aliasFactor]
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hkpos : (0 : ℝ) < (k : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
  have hklt : ((k : ℕ) : ℝ) < s := by exact_mod_cast k.isLt
  have harg : 2 * Real.pi * (k : ℕ) / s / 2 = Real.pi * (k : ℕ) / s := by ring
  have hsin : 0 < Real.sin (Real.pi * (k : ℕ) / s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hs).mpr (mul_lt_mul_of_pos_left hklt Real.pi_pos))
  have hnum : (s : ℝ) * (2 * Real.pi * (k : ℕ) / s) / 2 = (k : ℕ) * Real.pi := by
    field_simp
  simp [aliasFactor, hk, harg, hsin.ne', hnum, Real.sin_nat_mul_pi]

private theorem weight_at_zero (s : ℕ) [NeZero s] (k : Fin 4 → Fin s) :
    aliasF s 0 k = if k = 0 then 1 else 0 := by
  classical
  simp only [aliasF, aliasMomentum, Pi.zero_apply, zero_add, factor_at_zero]
  split_ifs with hk
  · simp [hk]
  · have hi : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

public theorem inverse_mass_totals (h : ReferenceKernels.fourierSeries.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (refInvZ4 b m ν t) (t * (1 + t * tau b m)⁻¹) ∧
    HasSum (refInvDerivTZ4 b m ν t) ((1 + t * tau b m)⁻¹ ^ 2) := by
  classical
  have hq : (0 : Fin 4 → ℝ) ∈ momentumBox := by
    intro i _
    exact ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have ha : aliasA (b ^ m) ν t 0 0 = t := by simp [aliasA, aliasMomentum, omegaSymbol]
  have hd : refSymbolD b m ν t 0 = 1 + t * tau b m := by
    unfold refSymbolD
    rw [ha, weight_at_zero]
    simp only [ite_true, one_pow]
    have hz : (∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin (b ^ m)),
      aliasF (b ^ m) 0 k ^ 2 * t / aliasA (b ^ m) ν t 0 k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [weight_at_zero, (Finset.mem_erase.mp hk).1]
    rw [hz]
    ring
  have hj : (∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν t 0 k ^ 2) =
      (1 + t * tau b m)⁻¹ ^ 2 := by
    rw [Finset.sum_eq_single (0 : Fin 4 → Fin (b ^ m))]
    · simp [jhatSymbol, hd, weight_at_zero, one_div]
    · intro k _ hk
      simp [jhatSymbol, hk, weight_at_zero]
    · simp
  obtain ⟨hinv, hmass⟩ := (h b hb ho m ν hν t ht).2.2 0 hq
  rw [ha, hd, div_eq_mul_inv] at hinv
  rw [hj] at hmass
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.cos_zero, mul_one] using
    And.intro hinv hmass

end Phi44.Proofs.Z4Totals
