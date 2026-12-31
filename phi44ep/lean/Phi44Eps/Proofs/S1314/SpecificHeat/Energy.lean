module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.Foundations.PressureSecond.Finite
public import Phi44Eps.Proofs.S18A.Stationary.Periodic
import Phi44Eps.Proofs.Foundations.PressureSecond.Limit
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities

/-!
# The energy on a torus

Paper `paper/phi44eps.tex`, Proposition 14.5 (lines 5316–5330): the quantity `B` conjugate to the mass, `½∑ φ(x)²` for `g < ∞` and `(2b)⁻¹ ∑ K(x-y) φ(x)φ(y)` with the kernel of the Ising model for `g = ∞`. Both are
`c/2 ∑ₓ ∑_w K(w) φ(x)φ(x+w)` with a summable kernel `K` on `ℤ³` (`slopeKernel`), the same for all tori.

* `energy`; `continuous_energy`, `growth_energy`, `energy_translate`.
* `cov_energy`: the covariance of a function with the energy.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open PressureSecond FrozenLimit

/-- `1` for `g < ∞`, and `b⁻¹` for the Ising model with `b = -λ`. -/
@[expose] noncomputable def energyCoef (g : ℝ≥0∞) (lam : ℝ) : ℝ := open Classical in if g = ⊤ then (-lam)⁻¹ else 1

theorem energyCoef_sq (g : ℝ≥0∞) (lam : ℝ) : energyCoef g lam ^ 2 = slopeCoef g lam := by
  unfold energyCoef slopeCoef
  split_ifs
  · rw [inv_pow, neg_sq]
  · rw [one_pow]

/-- The kernel of the energy on the torus of side `N`: the sum of `slopeKernel` over the images. -/
@[expose] noncomputable def energyKernel (N : ℕ) (ε : ℝ) (g : ℝ≥0∞) (x : TorusSite N) : ℝ := ∑' w : Site, if torusProj N w = x then slopeKernel ε g w else 0

theorem folds_energyKernel (N : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (g : ℝ≥0∞) : Folds N (slopeKernel ε g) (energyKernel N ε g) := fun x => by
  refine (Summable.of_norm_bounded (summable_slopeKernel (g := g) hε).abs fun w => ?_).hasSum
  split_ifs
  · rw [Real.norm_eq_abs]
  · rw [norm_zero]
    exact abs_nonneg _

variable {N : ℕ} [NeZero N]

/-- The energy on the torus. -/
@[expose] noncomputable def energy (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : TorusField N) : ℝ :=
  energyCoef g lam / 2 * ∑ u, ∑ x, energyKernel N ε g u * (φ x * φ (x + u))

theorem continuous_energy (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : Continuous (energy N ε g lam) := by
  unfold energy
  fun_prop

theorem growth_energy (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : HasPolyGrowth (energy N ε g lam) := by
  refine ⟨|energyCoef g lam / 2| * ∑ u : TorusSite N, ∑ _x : TorusSite N, |energyKernel N ε g u|, 2, fun φ => ?_⟩
  have hφ (x : TorusSite N) : |φ x| ≤ 1 + ‖φ‖ := (norm_le_pi_norm φ x).trans (by linarith)
  have h0 : 0 ≤ 1 + ‖φ‖ := by positivity
  rw [energy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)) (abs_nonneg _)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_mul, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hφ x) (hφ _) (abs_nonneg _) h0) (abs_nonneg _)

theorem energy_translate (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (a : TorusSite N) (φ : TorusField N) : energy N ε g lam (fun x => φ (x + a)) = energy N ε g lam φ := by
  unfold energy
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight a) fun x => energyKernel N ε g u * (φ x * φ (x + u))]
  exact sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, add_right_comm]

/-- The covariance with the energy. -/
theorem cov_energy {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (g : ℝ≥0∞) (lam : ℝ) {μ : Measure (TorusField N)} (hμ : HasExpMoments μ) {X : TorusField N → ℝ} (hX : MemLp X 2 μ) :
    HasSum (fun w : Site => energyCoef g lam / 2 * (slopeKernel ε g w * ∑ x, cov[X, fun φ => φ x * φ (x + torusProj N w); μ])) (cov[X, energy N ε g lam; μ]) := by
  have hP := hμ.1
  have hL (x y : TorusSite N) : MemLp (fun φ : TorusField N => φ x * φ y) 2 μ := by
    have h := FreeInequalities.memLp_prod hμ univ ![x, y]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have h1 := ((folds_energyKernel N hε g).hasSum fun u => ∑ x, cov[X, fun φ => φ x * φ (x + u); μ]).mul_left (energyCoef g lam / 2)
  have e : cov[X, energy N ε g lam; μ] = energyCoef g lam / 2 * ∑ u, (∑ x, cov[X, fun φ => φ x * φ (x + u); μ]) * energyKernel N ε g u := by
    unfold energy
    rw [covariance_const_mul_right, covariance_fun_sum_right (fun u => memLp_finsetSum _ fun x _ => (hL x (x + u)).const_mul _) hX]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [covariance_fun_sum_right (fun x => (hL x (x + u)).const_mul _) hX, sum_mul]
    exact sum_congr rfl fun x _ => by rw [covariance_const_mul_right, mul_comm]
  rw [e]
  exact h1.congr_fun fun w => by ring

end Phi44Eps.Proofs.SpecificHeat
