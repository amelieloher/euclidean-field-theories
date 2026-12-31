module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetBudget
import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Termwise derivatives of residual walks (L1625–L1628)

The summable factorial-weighted bounds justify the jet of a sum. A smooth cutoff
reduces a bound on a neighbourhood to the uniform version of the smooth-series theorem.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Topology

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDeriv_le_jetNorm (r k : ℕ) (hk : k ≤ r) (f : E → ℝ)
    (z : E) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ (k.factorial : ℝ) * Bg.jetNorm r f z := by
  have h₀ : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := Finset.single_le_sum
    (f := fun j => ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f z‖)
    (fun j _ => by positivity) (Finset.mem_range.mpr (show k < r + 1 by omega))
  change _ ≤ _ * Bg.jetNorm r f z
  rw [← div_le_iff₀' h₀, div_eq_inv_mul]
  exact h

theorem jetNorm_tsum (r : ℕ) (f : J → E → ℝ) (B : J → ℝ)
    (hf : ∀ j, ContDiff ℝ r (f j)) (hB : Summable B)
    (hbound : ∀ j z, Bg.jetNorm r (f j) z ≤ B j) :
    ContDiff ℝ r (fun z => ∑' j, f j z) ∧
      ∀ z, Bg.jetNorm r (fun v => ∑' j, f j v) z ≤ ∑' j, Bg.jetNorm r (f j) z := by
  let b (k : ℕ) (j : J) := (k.factorial : ℝ) * B j
  have hb (k : ℕ) (_ : (k : ℕ∞) ≤ (r : ℕ∞)) : Summable (b k) := hB.mul_left _
  have hd (k : ℕ) (j : J) (z : E) (hk : (k : ℕ∞) ≤ (r : ℕ∞)) :
      ‖iteratedFDeriv ℝ k (f j) z‖ ≤ b k j :=
    (norm_iteratedFDeriv_le_jetNorm r k (by exact_mod_cast hk) _ _).trans
      (mul_le_mul_of_nonneg_left (hbound j z) (by positivity))
  refine ⟨contDiff_tsum hf hb hd, fun z => ?_⟩
  have hnorm (k : ℕ) (hk : k ≤ r) :
      Summable fun j => ‖iteratedFDeriv ℝ k (f j) z‖ :=
    (hb k (by exact_mod_cast hk)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => hd k j z (by exact_mod_cast hk))
  unfold Bg.jetNorm Bg.jetNormOver
  rw [Summable.tsum_finsetSum (fun k hk => (hnorm k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).mul_left _)]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedFDeriv_tsum_apply hf hb hd (by exact_mod_cast hk') z, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm k hk')) (by positivity)

private theorem jet_congr (r : ℕ) {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    Bg.jetNorm r f z = Bg.jetNorm r g z := by
  unfold Bg.jetNorm Bg.jetNormOver
  apply Finset.sum_congr rfl
  intro k _
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]

/-- Compactly supported localization of the smooth walk series. -/
theorem jetNorm_tsum_local [FiniteDimensional ℝ E] [HasContDiffBump E] (r : ℕ)
    (f : J → E → ℝ) (B : J → ℝ) (z : E) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ j v, v ∈ Metric.ball z δ → ContDiffAt ℝ r (f j) v) (hB : Summable B)
    (hbound : ∀ j v, v ∈ Metric.ball z δ → Bg.jetNorm r (f j) v ≤ B j) :
    ContDiffAt ℝ r (fun v => ∑' j, f j v) z ∧
      Bg.jetNorm r (fun v => ∑' j, f j v) z ≤ ∑' j, Bg.jetNorm r (f j) z := by
  let χ : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let F (j : J) (v : E) := χ v * f j v
  have hχ : ContDiff ℝ r (χ : E → ℝ) := χ.contDiff
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, Bg.jetNorm r (χ : E → ℝ) v ≤ C := by
    have hD (k : ℕ) (hk : k ≤ r) : ∃ D : ℝ, ∀ v,
        ‖iteratedFDeriv ℝ k (χ : E → ℝ) v‖ ≤ D := by
      have hcont := (hχ.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm
      have h : BddAbove (Set.range fun v => ‖iteratedFDeriv ℝ k (χ : E → ℝ) v‖) :=
        hcont.bddAbove_range_of_hasCompactSupport
          (χ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k).norm
      obtain ⟨D, hD⟩ := h
      exact ⟨D, fun v => hD (Set.mem_range_self v)⟩
    let d (k : ℕ) : ℝ := if hk : k ≤ r then Classical.choose (hD k hk) else 0
    let C := ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℝ)⁻¹) * d k
    have hle (v : E) : Bg.jetNorm r (χ : E → ℝ) v ≤ C := by
      unfold Bg.jetNorm Bg.jetNormOver C
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simpa [d, hk'] using Classical.choose_spec (hD k hk') v
    exact ⟨C, (Bg.JetNormNonneg.proof r _ z).trans (hle z), hle⟩
  obtain ⟨C, hC₀, hC⟩ := hC
  have hB₀ (j : J) : 0 ≤ B j :=
    (Bg.JetNormNonneg.proof r _ z).trans (hbound j z (Metric.mem_ball_self hδ))
  have hz (j : J) (v : E) (hv : v ∉ Metric.ball z δ) :
      F j =ᶠ[𝓝 v] (fun _ => 0) := by
    have hnot : v ∉ tsupport (χ : E → ℝ) := by
      rw [χ.tsupport_eq]
      intro hv'
      exact hv (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv').trans_lt (by
        change δ / 2 < δ
        linarith)))
    have he : (χ : E → ℝ) =ᶠ[𝓝 v] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact he.mono fun w hw => by
      change χ w * f j w = 0
      rw [show χ w = 0 from hw, zero_mul]
  have hF (j : J) (v : E) : Bg.jetNorm r (F j) v ≤ C * B j := by
    by_cases hv : v ∈ Metric.ball z δ
    · exact (Bg.JetNormMul.proof r _ _ v hχ.contDiffAt (hf j v hv)).trans
        (mul_le_mul (hC v) (hbound j v hv) (Bg.JetNormNonneg.proof r _ v) hC₀)
    · rw [jet_congr r (hz j v hv)]
      simpa [Bg.jetNorm, Bg.jetNormOver] using mul_nonneg hC₀ (hB₀ j)
  have hFg (j : J) : ContDiff ℝ r (F j) := contDiff_iff_contDiffAt.mpr fun v => by
    by_cases hv : v ∈ Metric.ball z δ
    · exact hχ.contDiffAt.mul (hf j v hv)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz j v hv)
  obtain ⟨hSmooth, hJet⟩ := jetNorm_tsum r F (fun j => C * B j)
    hFg (hB.mul_left _) hF
  have hEq : ∀ j, F j =ᶠ[𝓝 z] f j := fun j =>
    χ.eventuallyEq_one.mono fun v hv => by
      change χ v * f j v = _
      rw [show χ v = 1 from hv, one_mul]
  have he : (fun v => ∑' j, f j v) =ᶠ[𝓝 z] (fun v => ∑' j, F j v) :=
    χ.eventuallyEq_one.mono fun v hv => tsum_congr fun j => by
      change f j v = χ v * f j v
      rw [show χ v = 1 from hv, one_mul]
  refine ⟨hSmooth.contDiffAt.congr_of_eventuallyEq he, ?_⟩
  rw [jet_congr r he]
  simpa only [jet_congr r (hEq _)] using hJet z

end SigmaModel.ResidualWalks
