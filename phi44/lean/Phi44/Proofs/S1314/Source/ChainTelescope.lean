module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S12.Testing.Calculus
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Pairing differences along the reverse observation chain, used in the
telescope at paper lines 4590–4593. -/

open MeasureTheory

namespace Phi44.Proofs.Source

/-- The pairing with a function of the spins equals the pairing through
the forward lift of a conditional prediction, hence subtracting the
lifted pairing amounts to testing against the round-trip error. -/
public theorem conditional_pairing_difference (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (R u : TorusField (C.extSide e) → ℂ), MemLp R 2 μ → MemLp u 2 μ →
      let P := C.condExpUp e d he
      let F := C.condExpDown e d he (P u)
      l2Inner μ R u - l2Inner ν (P R) (P u) = l2Inner μ R (u - F) := by
  intro C μ ν R u hR hu P F
  have hp := (TwoGrad.condExpUp_memLp hD hCons b Q M mass g hg e d he u hu).1
  have hF := (TwoGrad.condExpDown_memLp hD hCons b Q M mass g hg e d he (P u) hp).1
  have hpEq : l2Inner μ R F = l2Inner ν (P R) (P u) :=
    TwoGrad.chain_pairing hD hCons b Q M mass g hg e d he R (P u) hR hp
  rw [← hpEq]
  exact (S12Testing.scalar_sub hR hu hF).symm

/-- The scalar pairings telescope on a finite interval. The estimate
keeps the initial and terminal pairings explicit. -/
public theorem telescope_pairing_norm (P : ℕ → ℂ) (i j : ℕ) (hij : i ≤ j) :
    ‖P i‖ ≤ (∑ n ∈ Finset.Ico i j, ‖P n - P (n + 1)‖) + ‖P j‖ := by
  have h : (∑ n ∈ Finset.Ico i j, (P (n + 1) - P n)) = P j - P i :=
    Finset.sum_Ico_sub P hij
  have h' : (∑ n ∈ Finset.Ico i j, (P n - P (n + 1))) = P i - P j := by
    rw [← neg_sub]
    rw [← h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  calc
    ‖P i‖ = ‖(∑ n ∈ Finset.Ico i j, (P n - P (n + 1))) + P j‖ := by rw [h', sub_add_cancel]
    _ ≤ _ := (norm_add_le ..).trans (add_le_add_left (norm_sum_le _ _) _)

/-- The geometric summation in (e.pairing), with the coupling and
gradient factor kept outside the telescope. -/
public theorem remainder_telescope_bound {b κ A E : ℝ} (hb : 1 < b) (hκ : 0 < κ)
    (hA : 0 ≤ A) (P : ℕ → ℂ) (z : ℂ) (d : ℕ)
    (h0 : ‖z - P 0‖ ≤ A)
    (hstep : ∀ n < d, ‖P n - P (n + 1)‖ ≤ A * b ^ (κ * (n : ℝ)))
    (hLast : ‖P d‖ ≤ A + E) :
    ‖z‖ ≤ (2 + (b ^ κ - 1)⁻¹) * A * b ^ (κ * (d : ℝ)) + E := by
  let r := b ^ κ
  have hr : 1 < r := Real.one_lt_rpow hb hκ
  have hpow (n : ℕ) : b ^ (κ * (n : ℝ)) = r ^ n := by
    rw [Real.rpow_mul (by positivity : 0 ≤ b), Real.rpow_natCast]
  have hsum : ∑ n ∈ Finset.Ico 0 d, ‖P n - P (n + 1)‖ ≤ A * (r ^ d / (r - 1)) := by
    rw [Nat.Ico_zero_eq_range]
    calc
      _ ≤ ∑ n ∈ Finset.range d, A * r ^ n := Finset.sum_le_sum fun n hn => by
        simpa only [hpow] using hstep n (Finset.mem_range.mp hn)
      _ = A * ((r ^ d - 1) / (r - 1)) := by rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hr)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
        (sub_nonneg.mpr hr.le)) hA
  have hz : ‖z‖ ≤ ‖z - P 0‖ + ‖P 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - P 0) (P 0)
  rw [hpow]
  have hTop := telescope_pairing_norm P 0 d (Nat.zero_le d)
  have he : A ≤ A * r ^ d := le_mul_of_one_le_right hA (one_le_pow₀ hr.le)
  calc
    ‖z‖ ≤ A + (A * (r ^ d / (r - 1)) + (A + E)) :=
      hz.trans (add_le_add h0 (hTop.trans (add_le_add hsum hLast)))
    _ ≤ A * r ^ d + (A * (r ^ d / (r - 1)) + (A * r ^ d + E)) := by gcongr
    _ = _ := by change _ = (2 + (r - 1)⁻¹) * A * r ^ d + E; ring

end Phi44.Proofs.Source
