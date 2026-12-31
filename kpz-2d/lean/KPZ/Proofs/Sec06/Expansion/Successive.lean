module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.Interpolation
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec06.Expansion.Variation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparing successive finite polynomials, Step 3 of the proof of Theorem 6.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Expansion

private theorem polynomial_sub {n : ℕ} (K : ℕ) (u : ℝ)
    (A B : ℕ → PositionMeasures n) :
    expansionPolynomial K u (fun j => A j - B j) =
      expansionPolynomial K u A - expansionPolynomial K u B := by
  simp only [expansionPolynomial, smul_sub, Finset.sum_sub_distrib]

private theorem half_exponential_absorbs {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, (2 + (N : ℝ)) ^ D * Real.exp (-(c / 2) * N) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D (c/2)
    (by positivity)).comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have he (N : ℕ) : (2 + (N : ℝ)) ^ D * Real.exp (-(c / 2) * N) =
      Real.exp c * (((N : ℝ) + 2) ^ D * Real.exp (-(c / 2) * ((N : ℝ) + 2))) := by
    rw [add_comm (2 : ℝ), ← mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  change Tendsto (fun N : ℕ => ((N : ℝ) + 2) ^ D *
    Real.exp (-(c / 2) * ((N : ℝ) + 2))) atTop (𝓝 0) at ht
  have ht' : Tendsto (fun N : ℕ => (2 + (N : ℝ)) ^ D * Real.exp (-(c / 2) * N))
      atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [mul_zero] using ht.const_mul (Real.exp c)
  exact (ht'.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le

/-- An observation which admits two consecutive polynomial approximations at
each of the small strengths gives a geometric estimate on coefficient differences. -/
public theorem successive_coefficients (K : ℕ) {c D : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (P : ℕ → ℕ → PositionMeasures n)
      (N : ℕ), N₀ ≤ N →
      (∀ u ∈ Set.Ioc (0 : ℝ) (Real.exp (-(c / (K + 1)) * N)),
        ∃ ν : PositionMeasures n, ∀ L ∈ ({N, N + 1} : Finset ℕ),
          weightedVariation 1 (ν - expansionPolynomial K u (P L)) ≤
            ENNReal.ofReal (D * (1 + (L : ℝ)) ^ D * (u ^ (K + 1) + Real.exp (-c * L)))) →
      ∀ j ≤ K, weightedVariation 1 (P (N + 1) j - P N j) ≤
        ENNReal.ofReal (C * Real.exp (-(c / (2 * (K + 1))) * N)) := by
  let b := c / ((K : ℝ) + 1)
  have hb : 0 < b := div_pos hc (by positivity)
  have hbK : b * ((K : ℝ) + 1) = c := by dsimp [b]; field_simp
  obtain ⟨C,hC,hI⟩ := interpolation_variation K
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (half_exponential_absorbs hb D)
  refine ⟨4 * (D + 1) * C, by positivity, N₀, ?_⟩
  intro n P N hN hcommon j hj
  let h := Real.exp (-b * N)
  have hh : 0 < h := Real.exp_pos _
  let ε := 4 * D * (2 + (N : ℝ)) ^ D * Real.exp (-c * N)
  have hε : 0 ≤ ε := by positivity
  have hpoly (u : ℝ) (hu : u ∈ Set.Ioc 0 h) :
      weightedVariation 1 (expansionPolynomial K u (fun j => P (N + 1) j - P N j)) ≤
        ENNReal.ofReal ε := by
    obtain ⟨ν,hν⟩ := hcommon u hu
    have hu' : u ^ (K + 1) ≤ Real.exp (-c * N) := by
      refine (pow_le_pow_left₀ hu.1.le hu.2 _).trans_eq ?_
      dsimp only [h]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      linear_combination -(N : ℝ) * hbK
    have hbound (L : ℕ) (hL : L ∈ ({N, N + 1} : Finset ℕ)) :
        weightedVariation 1 (ν - expansionPolynomial K u (P L)) ≤
          ENNReal.ofReal (2 * D * (2 + (N : ℝ)) ^ D * Real.exp (-c * N)) := by
      have hNL : N ≤ L := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        omega
      have hLN : L ≤ N + 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        omega
      have hLN' : (L : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hLN
      have hbase : 1 + (L : ℝ) ≤ 2 + N := by linarith only [hLN']
      have hexp : Real.exp (-c * L) ≤ Real.exp (-c * N) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hNL) (neg_nonpos.mpr hc.le))
      refine (hν L hL).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ D * (2 + (N : ℝ)) ^ D * (Real.exp (-c * N) + Real.exp (-c * N)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hD) hD
          · exact add_le_add hu' hexp
          · exact add_nonneg (pow_nonneg hu.1.le _) (Real.exp_pos _).le
          · positivity
        _ = _ := by ring
    rw [polynomial_sub, show expansionPolynomial K u (P (N+1)) - expansionPolynomial K u (P N) =
      (ν - expansionPolynomial K u (P N)) - (ν - expansionPolynomial K u (P (N+1))) by abel]
    refine (weightedVariation_sub 1 _ _).trans ((add_le_add (hbound N (by simp))
      (hbound (N+1) (by simp))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [ε]
    ring
  apply (hI n _ h ε hh hε hpoly j hj).trans
  apply ENNReal.ofReal_le_ofReal
  have hj' : (j : ℝ) ≤ K := by exact_mod_cast hj
  have hcut : -c * (N : ℝ) - (j : ℝ) * (-b * N) ≤ -b * N := by
    nlinarith only [hbK, mul_nonneg (mul_nonneg hb.le (Nat.cast_nonneg N)) (sub_nonneg.mpr hj')]
  calc
    _ = 4 * D * C * ((2 + (N : ℝ)) ^ D * Real.exp (-c * N - j * (-b * N))) := by
      dsimp [ε, h]
      rw [← Real.exp_nat_mul, Real.exp_sub]
      ring
    _ ≤ 4 * D * C * ((2 + (N : ℝ)) ^ D * Real.exp (-b * N)) := by
      gcongr
    _ = 4 * D * C * (((2 + (N : ℝ)) ^ D * Real.exp (-(b / 2) * N)) *
        Real.exp (-(b / 2) * N)) := by
      rw [mul_assoc ((2 + (N : ℝ)) ^ D), ← Real.exp_add]
      congr 3
      ring
    _ ≤ 4 * (D + 1) * C * (1 * Real.exp (-(b / 2) * N)) := by
      have hD' : 4 * D * C ≤ 4 * (D + 1) * C := by gcongr; linarith
      exact mul_le_mul hD' (mul_le_mul_of_nonneg_right (hN₀ N hN) (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ = _ := by
      rw [one_mul, show b / 2 = c / (2 * ((K : ℝ) + 1)) by
        dsimp only [b]; rw [div_div, mul_comm ((K : ℝ) + 1) 2]]

end KPZ.Expansion
