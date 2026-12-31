module

public import Phi44.Proofs.S8b.Fixed.Modulus
public import Phi44.Proofs.S8b.Fixed.MomentumIntegral
public import Phi44.Proofs.S8b.Fixed.SymbolComparison

/-!
# Summing the symbol differences under a change of mass

The nonzero grid modes and the zero mode together give the bound in
`p.fixed`, lines 2432–2436.
-/

open Set

namespace Phi44.Proofs.Fixed

private theorem refSymbol_zero (b m : ℕ) [NeZero b] (ν t : ℝ) :
    refSymbol b m ν t 0 = tau b m + t⁻¹ := by
  classical
  let s := b ^ m
  have hs : (0 : ℝ) < s := by
    exact_mod_cast pow_pos (NeZero.pos b) m
  have hF (k : Fin 4 → Fin s) (hk : k ≠ 0) : aliasF s 0 k = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    have hjp : (0 : ℝ) < (k j : ℕ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (show (k j : ℕ) ≠ 0 from fun h =>
        hj (Fin.ext h)))
    have hjlt : ((k j : ℕ) : ℝ) < s := by exact_mod_cast (k j).isLt
    have hp : aliasMomentum s 0 k j / 2 = Real.pi * (k j : ℕ) / s := by
      simp only [aliasMomentum, Pi.zero_apply, zero_add]
      ring
    have hp' : Real.pi * (k j : ℕ) / s < Real.pi := by
      exact (div_lt_iff₀ hs).2 (mul_lt_mul_of_pos_left hjlt Real.pi_pos)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hjp) hs) hp'
    have hphase : (s : ℝ) * aliasMomentum s 0 k j / 2 = (k j : ℕ) * Real.pi := by
      rw [mul_div_assoc, hp]
      field_simp
    unfold aliasF
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [aliasFactor, ite_eq_right (by rw [hp]; exact hsin.ne'), hphase, Real.sin_nat_mul_pi, zero_div]
  have hF0 : aliasF s 0 0 = 1 := by simp [aliasF, aliasFactor, aliasMomentum]
  have hA0 : aliasA s ν t 0 0 = t := by simp [aliasA, aliasMomentum, omegaSymbol]
  unfold refSymbol
  change tau b m + ∑ k : Fin 4 → Fin s, aliasF s 0 k ^ 2 / aliasA s ν t 0 k = _
  rw [Finset.sum_eq_single (0 : Fin 4 → Fin s)]
  · rw [hF0, hA0, one_pow, one_div]
  · intro k _ h
    rw [hF k h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  · simp

private theorem centeredMomentum_ne_zero {N : ℕ} [NeZero N] {j : TorusSite N} (hj : j ≠ 0) :
    centeredMomentum j ≠ 0 := by
  have hs : 0 < 2 * (Real.pi / (N : ℝ)) := by
    have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  intro h
  apply hj
  funext k
  have hk := congrFun h k
  change 2 * (Real.pi / (N : ℝ)) * ((j k).valMinAbs : ℝ) = 0 at hk
  exact (ZMod.valMinAbs_eq_zero _).mp (by exact_mod_cast (mul_eq_zero.mp hk).resolve_left hs.ne')

/-- The averaged changes in the symbols of the covariance and its first
stiffness derivative are bounded uniformly in the torus side. -/
public theorem spectral_mass_comparison (hS : ReferenceSymbols.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b →
    ∀ (m : ℕ) (ν : ℝ), ν ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ t t' : ℝ, t ∈ Ioc (0 : ℝ) 1 → t' ∈ Ioc (0 : ℝ) 1 →
    1 ≤ t * (N : ℝ) ^ 2 → 1 ≤ t' * (N : ℝ) ^ 2 →
    (N : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite N,
      |refSymbol b m ν t (centeredMomentum j) - refSymbol b m ν t' (centeredMomentum j)|)
      ≤ C * massModulus |t - t'| ∧
    (N : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite N,
      |deriv (fun v => refSymbol b m v t (centeredMomentum j)) ν -
        deriv (fun v => refSymbol b m v t' (centeredMomentum j)) ν|)
      ≤ C * massModulus |t - t'| := by
  classical
  obtain ⟨C₀, hC₀, hsym⟩ := refSymbol_mass_comparison hS
  obtain ⟨C₁, hC₁, hgrid⟩ := momentum_grid_bound
  obtain ⟨_, _, _, _, hS⟩ := hS
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ * C₁ + (Real.log 2)⁻¹, add_pos_of_nonneg_of_pos (mul_nonneg hC₀.le hC₁)
    (inv_pos.mpr hlog2), ?_⟩
  intro b N _ _ hb hodd m ν hν t t' ht ht' hs hs'
  let ε := |t - t'|
  let J := Finset.univ.erase (0 : TorusSite N)
  let A (j : TorusSite N) := ∑ k, centeredMomentum j k ^ 2
  let F (j : TorusSite N) := min (A j)⁻¹ (ε / (A j) ^ 2)
  let P (j : TorusSite N) :=
    |refSymbol b m ν t (centeredMomentum j) - refSymbol b m ν t' (centeredMomentum j)|
  let D (j : TorusSite N) := |deriv (fun v => refSymbol b m v t (centeredMomentum j)) ν -
    deriv (fun v => refSymbol b m v t' (centeredMomentum j)) ν|
  have hε : 0 ≤ ε := abs_nonneg _
  have hB (j : TorusSite N) (hj : j ∈ J) : P j ≤ C₀ * F j ∧ D j ≤ C₀ * F j :=
    hsym b hb hodd m ν hν _ (centeredMomentum_mem j)
      (centeredMomentum_ne_zero (Finset.mem_erase.mp hj).1) t t' ht ht'
  have hsum (E : TorusSite N → ℝ) (hE : ∀ j ∈ J, E j ≤ C₀ * F j) :
      (N : ℝ)⁻¹ ^ 4 * (∑ j ∈ J, E j) ≤ (C₀ * C₁) * massModulus ε := by
    calc
      _ ≤ C₀ * ((N : ℝ)⁻¹ ^ 4 * (∑ j ∈ J, F j)) := by
        rw [mul_left_comm, Finset.mul_sum J _ C₀]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hE) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hgrid N ε hε) hC₀.le).trans_eq (by
        unfold massModulus
        ring)
  have hz : centeredMomentum (0 : TorusSite N) = 0 := by ext k; simp [centeredMomentum]
  have hP₀ : (N : ℝ)⁻¹ ^ 4 * P 0 ≤ ε := by
    unfold P
    rw [hz, refSymbol_zero, refSymbol_zero, add_sub_add_left_eq_sub,
      ← one_div t, ← one_div t', div_sub_div _ _ ht.1.ne' ht'.1.ne', one_mul, mul_one, abs_div,
      abs_sub_comm t' t, abs_of_nonneg (mul_nonneg ht.1.le ht'.1.le)]
    exact zero_mode_le hs hs'
  have hD₀ : D 0 = 0 := by
    have hh := (hS b hb hodd m ν hν).2.2.1
    simp only [D, hz, hh t ht, hh t' ht', sub_self, abs_zero]
  have hεlog : ε ≤ (Real.log 2)⁻¹ * massModulus ε := by
    have hh : Real.log 2 ≤ Real.log (2 + ε⁻¹) :=
      Real.log_le_log two_pos (le_add_of_nonneg_right (inv_nonneg.mpr hε))
    calc
      ε = (Real.log 2)⁻¹ * (ε * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hε) (inv_nonneg.mpr hlog2.le)
  change (N : ℝ)⁻¹ ^ 4 * (∑ j, P j) ≤ _ ∧ (N : ℝ)⁻¹ ^ 4 * (∑ j, D j) ≤ _
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TorusSite N)), mul_add, add_mul]
    exact add_le_add (hP₀.trans hεlog) (hsum P (fun j hj => (hB j hj).1))
      |>.trans_eq (add_comm _ _)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TorusSite N)), hD₀, zero_add]
    exact (hsum D (fun j hj => (hB j hj).2)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr hlog2.le)) (massModulus_nonneg hε))

/-- The normalized sum of squared square-root differences, which is the
site variance in the Fourier coupling of line 2436. -/
public theorem spectral_sqrt_mass_comparison (hS : ReferenceSymbols.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b →
    ∀ (m : ℕ) (ν : ℝ), ν ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ t t' : ℝ, t ∈ Ioc (0 : ℝ) 1 → t' ∈ Ioc (0 : ℝ) 1 →
    1 ≤ t * (N : ℝ) ^ 2 → 1 ≤ t' * (N : ℝ) ^ 2 →
    (N : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite N,
      (√(refSymbol b m ν t (centeredMomentum j)) - √(refSymbol b m ν t' (centeredMomentum j))) ^ 2) ≤
      C * massModulus |t - t'| := by
  obtain ⟨C, hC, hcomp⟩ := spectral_mass_comparison hS
  obtain ⟨_, _, _, _, hS⟩ := hS
  refine ⟨C, hC, ?_⟩
  intro b N _ _ hb hodd m ν hν t t' ht ht' hs hs'
  have hn (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (j : TorusSite N) :
      0 ≤ refSymbol b m ν u (centeredMomentum j) := by
    have hh := ((hS b hb hodd m ν hν).1 u ⟨hu.1.le, hu.2⟩ _
      (centeredMomentum_mem j) (Or.inl hu.1)).2.2.1 1 (by simp)
    exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hh.2) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    sq_sqrt_sub_sqrt_le_abs_sub (hn t ht j) (hn t' ht' j)) (by positivity)) ?_
  exact (hcomp b N hb hodd m ν hν t t' ht ht' hs hs').1

end Phi44.Proofs.Fixed
