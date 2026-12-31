module

public import Phi44.Proofs.S12.OneLink.Growth
public import Phi44.Defs.S7.Admissible
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith

/-!
# The growing bracket in `L⁸` (Lemma 12.1)

If `‖e^{|φ(v)|}‖₈ ≤ G(v)` for all sites `v`, then, by Minkowski's inequality,
`‖⟦1⟧_ρ(x_1, …, x_k; φ)‖₈ ≤ ∑_w e^{-ρ ∑_i |w - x_i|} ∑_v e^{-ρ|w - v|} G(v)`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44.Proofs

/-- Minkowski for a finite sum of nonnegative multiples of functions with a known `L⁸` bound. -/
public theorem oneLink_eLpNorm_sum_le {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (g : ι → α → ℝ) (G : ι → ℝ)
    (hG : ∀ i, eLpNorm (g i) 8 μ ≤ ENNReal.ofReal (G i)) (hG0 : ∀ i, 0 ≤ G i) :
    eLpNorm (fun x => ∑ i, a i * g i x) 8 μ ≤ ENNReal.ofReal (∑ i, a i * G i) := by
  have h1 : (fun x => ∑ i, a i * g i x) = ∑ i, (a i • g i) := by
    funext x; simp [Finset.sum_apply]
  rw [h1]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) (hG0 i))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eLpNorm_const_smul, ENNReal.ofReal_mul (ha i)]
  rw [Real.enorm_eq_ofReal (ha i)]
  exact mul_le_mul' le_rfl (hG i)

variable {N : ℕ} [NeZero N]

public theorem oneLink_env_L8 {μ : Measure (TorusField N)} {G : TorusSite N → ℝ}
    (hGr : ∀ v, eLpNorm (fun φ : TorusField N => Real.exp |φ v|) 8 μ ≤ ENNReal.ofReal (G v))
    (hG0 : ∀ v, 0 ≤ G v) {k : ℕ} (ρ : ℝ) (xs : Fin k → TorusSite N) :
    eLpNorm (fun φ : TorusField N => envGrowth ρ (fun _ => 1) xs φ) 8 μ ≤
      ENNReal.ofReal (∑ w, Real.exp (-ρ * ∑ i, torusDist w (xs i)) * ∑ v, Real.exp (-ρ * torusDist w v) * G v) := by
  have e : (fun φ : TorusField N => envGrowth ρ (fun _ => 1) xs φ) =
      fun φ => ∑ p : TorusSite N × TorusSite N,
        (Real.exp (-ρ * ∑ i, torusDist p.1 (xs i)) * Real.exp (-ρ * torusDist p.1 p.2)) * Real.exp |φ p.2| := by
    funext φ
    rw [Fintype.sum_prod_type]
    unfold envGrowth
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [add_comm, Real.exp_add]; ring
  rw [e]
  have := oneLink_eLpNorm_sum_le (μ := μ)
    (fun p : TorusSite N × TorusSite N => Real.exp (-ρ * ∑ i, torusDist p.1 (xs i)) * Real.exp (-ρ * torusDist p.1 p.2))
    (fun p => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    (fun p φ => Real.exp |φ p.2|)
    (fun p => G p.2) (fun p => hGr p.2) (fun p => hG0 p.2)
  refine this.trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Phi44.Proofs
