module

public import Phi44Eps.Proofs.S10.Calculus.Tests
public import Phi44Eps.Statements.S1112.ScalingStatements
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Test functions as linear combinations of unit tests

Paper `paper/phi44eps.tex`, line 3519: "Both test functions are sums of at most `C_a` functions which are, up to constant factors, unit tests". Here this is `exists_unitTests`, for one function in `C²_c(ℝ³)`.
-/

public section

open Finset
open scoped ContDiff Manifold

namespace Phi44Eps.Proofs.FixedData

open KernelNorm

/-! ### Unit tests -/

theorem exists_jet_bound {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : ∃ A : ℝ, 0 < A ∧ ∀ z, HasJet A f z := by
  have h (k : Fin 3) : ∃ B, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B :=
    (hf.continuous_iteratedFDeriv (by have := k.2; exact_mod_cast (by omega : (k : ℕ) ≤ 2))).bounded_above_of_compact_support (hc.iteratedFDeriv k)
  choose B hB using h
  refine ⟨1 + ∑ k, |B k|, by positivity, fun z k hk => ?_⟩
  have h1 := single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (mem_univ (⟨k, by omega⟩ : Fin 3))
  have h2 := hB ⟨k, by omega⟩ z
  have h3 := le_abs_self (B ⟨k, by omega⟩)
  dsimp only at h1 h2
  linarith

/-- A function in `C²_c(ℝ³)` is a finite linear combination of unit tests (line 3519). The partition of unity is used as in `Phi44Eps/Proofs/S9/Amplitude/Forms.lean`. -/
theorem exists_unitTests {q : Space → ℝ} (hq : ContDiff ℝ 2 q) (hc : HasCompactSupport q) :
    ∃ (ι : Type) (s : Finset ι) (c : ι → ℝ) (a : ι → Space) (u : ι → Space → ℝ), (∀ j, IsUnitTest (a j) (u j)) ∧ q = ∑ j ∈ s, c j • u j := by
  classical
  obtain ⟨s, hs⟩ := hc.isCompact.elim_finite_subcover (fun c : Space => Metric.ball c 1) (fun _ => Metric.isOpen_ball)
    fun z _ => Set.mem_iUnion_of_mem z (Metric.mem_ball_self one_pos)
  have hcover : tsupport q ⊆ ⋃ j : s, Metric.ball (j : Space) 1 := fun z hz => by
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.1 (hs hz)
    exact Set.mem_iUnion_of_mem ⟨j, hj⟩ hzj
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Space)) (isClosed_tsupport q) (fun j : s => Metric.ball (j : Space) 1) (fun _ => Metric.isOpen_ball) hcover
  let f (j : s) (z : Space) := ψ j z * q z
  have hψs (j : s) : ContDiff ℝ 2 (ψ j) := (ψ j).contMDiff.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hf (j : s) : ContDiff ℝ 2 (f j) := (hψs j).mul hq
  have hfc (j : s) : HasCompactSupport (f j) := hc.mul_left
  choose A hA hj using fun j => exists_jet_bound (hf j) (hfc j)
  refine ⟨s, univ, A, fun j => j, fun j z => (A j)⁻¹ * f j z, fun j => unitTest_of_hasJet (hA j) (hf j) (fun z hz => ?_) (hj j), ?_⟩
  · have h : ψ j z = 0 := by
      by_contra hne
      have h1 := hψ j (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_eq_norm] at h1
      exact lt_asymm hz h1
    simp only [f, h, zero_mul]
  · funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hA _).ne', f]
    rw [← sum_mul]
    by_cases hz : z ∈ tsupport q
    · rw [← finsum_eq_sum_of_fintype, ψ.sum_eq_one hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-! ### The support -/

theorem exists_cube {q : Space → ℝ} (hc : HasCompactSupport q) : ∃ a : ℝ, ∀ x : Space, a < ‖x‖ → q x = 0 := by
  obtain ⟨a, ha⟩ := hc.isCompact.isBounded.exists_norm_le
  exact ⟨a, fun x hx => image_eq_zero_of_notMem_tsupport fun h => (ha x h).not_gt hx⟩

theorem supportedInCube {q : Space → ℝ} {a : ℝ} (h : ∀ x : Space, a < ‖x‖ → q x = 0) : SupportedInCube a q := fun x ⟨k, hk⟩ =>
  h x (hk.trans_le (PiLp.norm_apply_le x k))

end Phi44Eps.Proofs.FixedData
