module

public import Phi44.Proofs.S7.Capacity.GridKernel
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.Tactic.Linarith

/-!
# Size of the zero mode of the extension precision

Paper line 1062. The reciprocal covariance symbol at zero is bounded
by a constant times the mass. The difference of the two zero rows
is estimated by the perturbation symbol.
-/

open Matrix Complex Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Uniform bound for the unscaled zero mode. -/
public theorem capacity_zero_mode_bound_of (hAlias : GaussianReference.alias.Stmt)
    (hT : GaussianReference.planeWave.Stmt) :
    ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ (m : ℕ), ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (refCov b m N ν t).PosDef →
      ∀ (S : Matrix (TorusSite N) (TorusSite N) ℝ) ε, 0 ≤ ε →
      (∀ z, |S 0 z - (refCov b m N ν t)⁻¹ 0 z| ≤ ε * env r 1 ![(0 : TorusSite N), z]) →
      |∑ z, S 0 z| ≤ 3072 * t + K * ε := by
  intro r hr
  obtain ⟨K, hK, hpert⟩ := capacityPerturbationSymbol_le hr
  refine ⟨K, hK, ?_⟩
  intro b N _ _ hb₃ hb hN m ν hν t ht hA S ε hε hF
  let A := (refCov b m N ν t)⁻¹
  let F := S - A
  let q := torusMomentum (0 : TorusSite N)
  let eval := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k
  have hq : q = 0 := by funext j; simp [q, torusMomentum]
  have hw : omegaSymbol q = 0 := by simp [hq, omegaSymbol]
  have he : (1 / 3072 : ℝ) / t ≤ eval := by
    have hh := (refCov_symbol_bounds hT torusFourier hb₃ hb m hν ht (0 : TorusSite N)).1
    change (1 / 3072 : ℝ) / (omegaSymbol q + t) ≤ eval at hh
    simpa only [hw, zero_add] using hh
  have he₀ : 0 < eval := (div_pos (by norm_num) ht.1).trans_le he
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have ha := capacity_precision_row hAlias hb₃ hb hN m hν ht.1 hA (0 : TorusSite N)
  rw [periodicRefPrecision_ofReal hb.pow _ _ _ hν' ht.1] at ha
  have hrow : ∑ z, A 0 z = eval⁻¹ := by
    have hh := congrArg Complex.re ha
    simpa only [A, eval, q, Pi.zero_apply, zero_mul, AddChar.map_zero_eq_one, prod_const_one,
      mul_one, re_sum, ofReal_re] using hh
  have hdiff : |∑ z, F 0 z| ≤ K * ε := by
    have hh := hpert N F ε hε (fun z => hF z) 0 (fun _ => by
      simpa only [Pi.zero_apply, zero_im, abs_zero] using (div_nonneg hr.le (by norm_num) : 0 ≤ r / 8))
    simpa only [capacityPerturbationSymbol, capacityShortWave, Pi.zero_apply, zero_mul,
      sum_const_zero, exp_zero, mul_one, ← ofReal_sum, norm_real, Real.norm_eq_abs] using hh
  have hsum : ∑ z, S 0 z = (∑ z, A 0 z) + ∑ z, F 0 z := by
    simp only [F, Matrix.sub_apply, sum_sub_distrib]
    ring
  rw [hsum]
  refine (abs_add_le ..).trans (add_le_add ?_ hdiff)
  rw [hrow, abs_of_nonneg (inv_nonneg.mpr he₀.le)]
  calc
    _ ≤ ((1 / 3072 : ℝ) / t)⁻¹ := inv_anti₀ (div_pos (by norm_num) ht.1) he
    _ = _ := by rw [inv_div]; ring

end Phi44.Proofs
