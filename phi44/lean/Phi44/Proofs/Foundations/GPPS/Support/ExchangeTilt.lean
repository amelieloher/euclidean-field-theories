module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Comparing complete-block current weights at different masses

The factor for changing the exchange is its ratio raised to the total
number of traversals. The formula applies to the weight even for currents
that carry zero mass.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

/-- Total multiplicity, including diagonal bonds. A positive-weight current
has no diagonal traversals. -/
noncomputable def multiplicity {V : Type} (n : Current V) : ℕ :=
  n.sum fun _ k => k

theorem blockWeight_tilt {g lo hi : ℝ} {N : ℕ}
    (hlo : 0 < blockExchange g lo N) (hhi : 0 ≤ blockExchange g hi N)
    (S : Finset (Fin N)) (n : Current (Fin N)) :
    isingWeight Finset.univ S (blockCoupling g hi N) n =
      ENNReal.ofReal (blockExchange g hi N / blockExchange g lo N) ^ multiplicity n *
        isingWeight Finset.univ S (blockCoupling g lo N) n := by
  classical
  simp only [isingWeight, Finset.mem_univ, implies_true, ite_true]
  split
  · let r := ENNReal.ofReal (blockExchange g hi N / blockExchange g lo N)
    change bondWeight (blockCoupling g hi N) n =
      r ^ multiplicity n * bondWeight (blockCoupling g lo N) n
    unfold bondWeight multiplicity Finsupp.prod Finsupp.sum
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases hd : e.IsDiag
    · simp [hd]
    · have hK : (blockCoupling g hi N e : ℝ≥0∞) =
          r * (blockCoupling g lo N e : ℝ≥0∞) := by
        simp only [blockCoupling, hd, ite_false]
        change _ = (↑(Real.toNNReal (blockExchange g hi N / blockExchange g lo N)) : ℝ≥0∞) * _
        rw [← ENNReal.coe_mul, ← Real.toNNReal_mul (div_nonneg hhi hlo.le),
          div_mul_cancel₀ _ hlo.ne']
      simp only [hd, ite_false, hK, mul_pow, mul_div_assoc]
  · simp

theorem blockExchange_antitone {g : ℝ} (hg : 0 < g) (N : ℕ) {lo hi : ℝ} (h : lo ≤ hi) :
    blockExchange g hi N ≤ blockExchange g lo N := by
  unfold blockExchange
  gcongr

theorem blockMass_antitone {g lo hi : ℝ} {N : ℕ} (hg : 0 < g) (h : lo ≤ hi)
    (hhi : 0 ≤ blockExchange g hi N) (hlo : 0 < blockExchange g lo N)
    (S : Finset (Fin N)) : blockMass g hi N S ≤ blockMass g lo N S := by
  unfold blockMass
  apply ENNReal.tsum_le_tsum
  intro n
  rw [blockWeight_tilt hlo hhi]
  apply mul_le_of_le_one_left' (pow_le_one₀ (zero_le) ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hlo).mpr
    (by simpa only [one_mul] using blockExchange_antitone hg N h))

end Phi44.Proofs.GPPSSupport
