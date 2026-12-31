module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Phi44.Proofs.S1314.Mobility.Tail
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The limit of an increasing function with a summable tail (paper lines 4901–4905)

`a` increases on `(0, ∞)`, `a' ≤ K G_n²/r` on the band `n`, and `∑_{n=m}^N G_n² ≤ C G_m`. Then `a` is bounded, converges to its
supremum `η`, and `0 ≤ η − a(R) ≤ K (b − 1) C G_m` for `R` in the band `m`.
-/

open Filter Finset
open scoped Topology

namespace Phi44.Proofs

namespace MobilityAux

public theorem monotone_tail_limit {a : ℝ → ℝ} {b K C₄ : ℝ} {Gs : ℕ → ℝ} (hb : 1 < b) (hK : 0 ≤ K)
    (hmono : ∀ R' R : ℝ, 0 < R' → R' ≤ R → a R' ≤ a R)
    (hd : ∀ r, 0 < r → DifferentiableAt ℝ a r)
    (hder : ∀ n : ℕ, ∀ r, b ^ n ≤ r → r ≤ b ^ (n + 1) → deriv a r ≤ K * Gs n ^ 2 / r)
    (hsum : ∀ m N : ℕ, ∑ j ∈ Icc m N, Gs j ^ 2 ≤ C₄ * Gs m) :
    Tendsto a atTop (𝓝 (⨆ R : Set.Ioi (0 : ℝ), a R)) ∧
      ∀ m : ℕ, ∀ R : ℝ, b ^ m ≤ R → R ≤ b ^ (m + 1) →
        0 ≤ (⨆ R : Set.Ioi (0 : ℝ), a R) - a R ∧
        (⨆ R : Set.Ioi (0 : ℝ), a R) - a R ≤ K * (b - 1) * C₄ * Gs m := by
  have hb0 : (0 : ℝ) < b := by linarith
  -- the bound at every `R' > 0`
  have key : ∀ m : ℕ, ∀ R : ℝ, b ^ m ≤ R → R ≤ b ^ (m + 1) → ∀ R' : ℝ, 0 < R' →
      a R' ≤ a R + K * (b - 1) * C₄ * Gs m := by
    intro m R hR hR' R' hR'0
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R' hb
    set N' := max N (m + 1) with hN'
    have h1 : R' ≤ b ^ N' := hN.le.trans (pow_le_pow_right₀ hb.le (le_max_left _ _))
    have h2 := tail_bound hb hK hd hder m R hR hR' N' (le_max_right _ _)
    have h3 : ∑ n ∈ Ico m N', Gs n ^ 2 ≤ C₄ * Gs m :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega) (fun _ _ _ => sq_nonneg _)).trans (hsum m N')
    have h4 := hmono R' (b ^ N') hR'0 h1
    have h5 : K * (b - 1) * ∑ n ∈ Ico m N', Gs n ^ 2 ≤ K * (b - 1) * (C₄ * Gs m) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hK (by linarith))
    nlinarith
  have hbdd : BddAbove (Set.range fun R : Set.Ioi (0 : ℝ) => a R) := by
    refine ⟨a 1 + K * (b - 1) * C₄ * Gs 0, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact key 0 1 (by simp) (by simpa using hb.le) R R.2
  have hle : ∀ R : ℝ, 0 < R → a R ≤ ⨆ R : Set.Ioi (0 : ℝ), a R := fun R hR =>
    le_ciSup hbdd (⟨R, hR⟩ : Set.Ioi (0 : ℝ))
  refine ⟨?_, fun m R hR hR' => ⟨?_, ?_⟩⟩
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨R₀, hR₀⟩ := exists_lt_of_lt_ciSup hc
      filter_upwards [eventually_ge_atTop (R₀ : ℝ)] with R hR
      exact lt_of_lt_of_le hR₀ (hmono R₀ R R₀.2 hR)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact lt_of_le_of_lt (hle R hR) hc
  · have hR0 : 0 < R := lt_of_lt_of_le (pow_pos hb0 m) hR
    exact sub_nonneg.2 (hle R hR0)
  · refine sub_le_iff_le_add'.2 ?_
    rw [add_comm]
    refine ciSup_le fun R' => ?_
    have := key m R hR hR' R' R'.2
    linarith
end MobilityAux

end Phi44.Proofs
