module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Statements.S1112.ScalingStatements
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# Test functions: sums of unit tests, approximation, amplitudes

Paper `paper/phi44eps.tex`, lines 3508 ("Both test functions are sums of at most `C_a` functions which are, up to constant factors, unit tests") and 3530 (the extension from `C²_c(ℝ³)` to `C_c(ℝ³)`).
The partition is that of `Phi44Eps.Proofs.S9.Amplitude.Forms`, for a function with an arbitrary compact support.
-/

public section

open Finset Filter Set
open scoped Manifold ContDiff

namespace Phi44Eps.Proofs.FixedUnique

variable {q : Space → ℝ}

private theorem exists_deriv_bound (hq : IsC2c q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ B := by
  have h1 (k : ℕ) : ∃ B : ℝ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ B := by
    by_cases hk : k ≤ 2
    · obtain ⟨B, hB⟩ := (hq.2.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous (hq.1.continuous_iteratedFDeriv (by exact_mod_cast hk))
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using h1
  have h2 (k : ℕ) (hk : k ≤ 2) : 0 ≤ B k := (norm_nonneg _).trans (hB k hk 0)
  refine ⟨B 0 + B 1 + B 2, by linarith [h2 0 (by omega), h2 1 (by omega), h2 2 (by omega)], fun k hk z => (hB k hk z).trans ?_⟩
  have h0 := h2 0 (by omega)
  have h1 := h2 1 (by omega)
  have h2 := h2 2 (by omega)
  interval_cases k <;> linarith

/-- A function in `C²_c(ℝ³)` is a finite sum of multiples of unit tests (line 3508). -/
theorem exists_unit_tests (hq : IsC2c q) : ∃ (n : ℕ) (M : ℝ) (c : Fin n → Space) (u : Fin n → Space → ℝ), 0 < M ∧ (∀ j, IsUnitTest (c j) (u j)) ∧ q = ∑ j, M • u j := by
  classical
  let K := tsupport q
  have hK : IsCompact K := hq.2.isCompact
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun c : K => Metric.ball (c : Space) (1 / 2)) (fun _ => Metric.isOpen_ball) fun z hz =>
    mem_iUnion_of_mem ⟨z, hz⟩ (Metric.mem_ball_self (by norm_num))
  let c (j : Fin s.card) : Space := ((s.equivFin.symm j).val : K)
  have hcover : K ⊆ ⋃ j, Metric.ball (c j) (1 / 2) := fun z hz => by
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (hs hz)
    exact mem_iUnion_of_mem (s.equivFin ⟨j, hj⟩) (by simpa only [c, Equiv.symm_apply_apply])
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Space)) hK.isClosed (fun j => Metric.ball (c j) (1 / 2)) (fun _ => Metric.isOpen_ball) hcover
  let f (j : Fin s.card) (z : Space) : ℝ := ψ j z * q z
  have hψs (j : Fin s.card) : ContDiff ℝ 2 (ψ j) := (ψ j).contMDiff.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hf (j : Fin s.card) : IsC2c (f j) := ⟨(hψs j).mul hq.1, hq.2.mul_left⟩
  choose B hB0 hB using fun j => exists_deriv_bound (hf j)
  let M := 1 + ∑ j, B j
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => hB0 j)
  have hBM (j : Fin s.card) : B j ≤ M := (single_le_sum (fun t _ => hB0 t) (mem_univ j)).trans (by simp [M])
  refine ⟨s.card, M, c, fun j z => M⁻¹ * f j z, hM, fun j => ?_, ?_⟩
  · refine KernelNorm.unitTest_of_hasJet hM (hf j).1 (fun z hz => ?_) fun z k hk => (hB j k hk z).trans (hBM j)
    have h0 : ψ j z = 0 := by
      by_contra hne
      have h1 := hψ j (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_eq_norm] at h1
      linarith
    simp only [f, h0, zero_mul]
  · funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hM.ne', f]
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ K
    · have h1 : ∑ j, ψ j z = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ψ.sum_eq_one hz
      rw [h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- A function in `C_c(ℝ³)` is a uniform limit of functions in `C²_c(ℝ³)` with the same support (line 3530). -/
theorem exists_approx (hq : IsCc q) {η : ℝ} (hη : 0 < η) : ∃ q' : Space → ℝ, IsC2c q' ∧ Function.support q' ⊆ Function.support q ∧ ∀ x, |q' x - q x| ≤ η := by
  obtain ⟨g, hg, hd, hs⟩ := hq.1.exists_contDiff_approx ⊤ (ε := fun _ => η) continuous_const fun _ => hη
  exact ⟨g, ⟨hg.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)), hq.2.mono hs⟩, hs, fun x => (hd x).le⟩

/-- A function in `C_c(ℝ³)` is bounded and vanishes outside a cube. -/
theorem exists_cube (hq : IsCc q) : ∃ a M : ℝ, 1 ≤ a ∧ 0 ≤ M ∧ (∀ x : Space, (∃ k, a < |x k|) → q x = 0) ∧ ∀ x, |q x| ≤ M := by
  obtain ⟨M, hM⟩ := hq.2.exists_bound_of_continuous hq.1
  obtain ⟨r, hr⟩ := hq.2.isBounded.subset_closedBall (0 : Space)
  refine ⟨max r 1, M, le_max_right _ _, (norm_nonneg _).trans (hM 0), fun x ⟨k, hk⟩ => ?_, hM⟩
  by_contra h
  have h1 := mem_closedBall_zero_iff.1 (hr (subset_tsupport _ h))
  have h2 : |x k| ≤ ‖x‖ := PiLp.norm_apply_le x k
  linarith [le_max_left r 1]

private theorem abs_coordDeriv_le {k : ℕ} (i : Fin k → Fin 3) (f : Space → ℝ) (z : Space) : |coordDeriv i f z| ≤ ‖iteratedFDeriv ℝ k f z‖ := by
  simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ k f z).le_opNorm fun t => EuclideanSpace.single (i t) 1

/-- The sources `tq`, `|t| ≤ 1`, have a common bound of the amplitudes at all points. -/
theorem exists_amplitude_bound (hq : IsC2c q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → IsC2Source (t • q) ∧ ∀ a, 0 ≤ c2Amplitude (t • q) a ∧ c2Amplitude (t • q) a ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_deriv_bound hq
  refine ⟨B, hB0, fun t ht => ?_⟩
  have h1 (k : ℕ) (hk : k ≤ 2) (i : Fin k → Fin 3) (z : Space) : |coordDeriv i (t • q) z| ≤ B := by
    have e : iteratedFDeriv ℝ k (t • q) z = t • iteratedFDeriv ℝ k q z := iteratedFDeriv_const_smul_apply (hq.1.of_le (by exact_mod_cast hk)).contDiffAt
    refine (abs_coordDeriv_le i _ z).trans ?_
    rw [e, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hB k hk z)
  refine ⟨⟨hq.1.const_smul t, B, fun k hk i z => (h1 k hk i z).trans (le_mul_of_one_le_right hB0 (by linarith [norm_nonneg z]))⟩, fun a => ⟨?_, ?_⟩⟩
  · exact Real.iSup_nonneg fun p => Real.iSup_nonneg fun z => by positivity
  · refine ciSup_le fun p => ciSup_le fun z => ?_
    have h2 : 1 ≤ 1 + ‖z - a‖ := by linarith [norm_nonneg (z - a)]
    exact (div_le_self (abs_nonneg _) h2).trans (h1 _ (by omega) p.2 z)

end Phi44Eps.Proofs.FixedUnique
