module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The energy of one bond as a function of its two ambient spins

For `InitialHistoryInput` (P2:L2450, L2462, L3606): the nearest neighbour energy is a sum of one
smooth function of two spins, extended radially off the sphere. Its derivatives of order at most
nine are bounded on pairs of unit vectors by a constant which depends on `n` only.
-/

public section

namespace SigmaModel.InitialHistoryInput

open SigmaModel.Compact

variable {n : ℕ}

/-- Energy of one bond, after radial normalization of the two spins. -/
@[expose] noncomputable def bondFn (p : Amb n × Amb n) : ℝ := ‖hat p.1 - hat p.2‖ ^ 2 / 2

/-- The pairs on which `bondFn` is smooth. -/
@[expose] def nonzeroPairs (n : ℕ) : Set (Amb n × Amb n) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

theorem isOpen_nonzeroPairs : IsOpen (nonzeroPairs n) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem hat_of_norm_eq_one {v : Amb n} (h : ‖v‖ = 1) : hat v = v := by
  simp [hat, h]

theorem contDiffAt_bondFn {k : ℕ} {p : Amb n × Amb n} (hp : p ∈ nonzeroPairs n) :
    ContDiffAt ℝ k bondFn p := by
  have h1 : ContDiffAt ℝ k (fun p : Amb n × Amb n => hat p.1) p :=
    ((contDiffAt_fst.norm ℝ hp.1).inv (norm_ne_zero_iff.2 hp.1)).smul contDiffAt_fst
  have h2 : ContDiffAt ℝ k (fun p : Amb n × Amb n => hat p.2) p :=
    ((contDiffAt_snd.norm ℝ hp.2).inv (norm_ne_zero_iff.2 hp.2)).smul contDiffAt_snd
  exact ((h1.sub h2).norm_sq ℝ).div_const 2

private theorem exists_bound_order (n m : ℕ) : ∃ M : ℝ, ∀ a c : Amb n, ‖a‖ = 1 → ‖c‖ = 1 →
    ‖iteratedFDeriv ℝ m bondFn (a, c)‖ ≤ M := by
  let K : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hsub : K ⊆ nonzeroPairs n := fun p hp =>
    ⟨ne_zero_of_mem_unit_sphere ⟨p.1, hp.1⟩, ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩⟩
  have hf : ContDiffOn ℝ (m : ℕ) bondFn (nonzeroPairs n) := fun p hp =>
    (contDiffAt_bondFn hp).contDiffWithinAt
  have hc : ContinuousOn (iteratedFDerivWithin ℝ m bondFn (nonzeroPairs n)) K :=
    (hf.continuousOn_iteratedFDerivWithin le_rfl isOpen_nonzeroPairs.uniqueDiffOn).mono hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun a c ha hc' => ?_⟩
  have hmem : (a, c) ∈ K := ⟨by simpa using ha, by simpa using hc'⟩
  have := hM _ hmem
  rwa [iteratedFDerivWithin_of_isOpen m isOpen_nonzeroPairs (hsub hmem)] at this

/-- One bound for all derivatives of order at most nine at pairs of unit vectors. -/
theorem exists_bound (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ 9, ∀ a c : Amb n, ‖a‖ = 1 → ‖c‖ = 1 →
    ‖iteratedFDeriv ℝ m bondFn (a, c)‖ ≤ M := by
  choose M hM using exists_bound_order n
  refine ⟨∑ m ∈ Finset.range 10, |M m|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun m hm a c ha hc => (hM m a c ha hc).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

end SigmaModel.InitialHistoryInput
