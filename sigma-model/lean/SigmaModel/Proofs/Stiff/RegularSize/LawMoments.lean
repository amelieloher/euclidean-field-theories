module

public import SigmaModel.Proofs.Stiff.RegularSize.CoordinateMoments
public import SigmaModel.Proofs.Stiff.RegularSize.SpatialSums

/-! # Uniform moment budgets for the wall law (P2:L2643–2652) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

/-- The moment inputs used for the size estimates. The site weight bound does
not use the prefactor in the Gaussian tail. -/
structure LawMoments {g : Grid} {d : ℕ} (μ : Measure (EuclidCoords g.X d))
    (τ η T S : ℝ) : Prop where
  coordinate : ∀ x, MemLp (fun z => ‖euclidSite z x‖) 16 μ ∧
    euclidLp μ 16 (fun z => ‖euclidSite z x‖) ≤ T*τ
  cutoff : ∀ k ≤ 8, ∀ I : Fin k → g.X ⊕ g.Y,
    MemLp (fun z => cutLoss τ z I) 32 μ ∧ euclidLp μ 32 (fun z => cutLoss τ z I) ≤ 2
  weight : ∀ r ≥ η, ∀ Y : g.Y,
    MemLp (fun z => siteWeight r z Y) 32 μ ∧ euclidLp μ 32 (fun z => siteWeight r z Y) ≤ 1+S
  mass : ∀ r ≥ η/2, ∀ Y : g.Y, ∑ x, Real.exp (-r * siteDist Y (g.index x)) ≤ S

/-- Small radius and large inverse temperature make the cutoff moment and
the weight moment uniform over every legal grid of the given side. -/
theorem prepare_law_moments (L : ℕ) {η A c : ℝ}
    (hη : 0 < η) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ T τ₀ : ℝ, 0 < T ∧ 0 < τ₀ ∧ τ₀ ≤ 1 ∧
    ∀ τ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, (τ^2)⁻¹ ≤ b →
      ∀ (g : Grid) (d : ℕ), g.L = L → g.Legal →
      ∀ (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ]
        (zstar : EuclidCoords g.X d),
        (∀ x, ‖euclidSite zstar x‖ ≤ τ/64) →
        (∀ x u, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (A * Real.exp (-c*b*u^2))) →
        LawMoments μ τ η T (((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (η/2)) := by
  obtain ⟨T, hT, hsite⟩ := coordinate_moment_of_minimum hA hc (p := 64) (by norm_num)
  let τ₀ := min 1 T⁻¹
  refine ⟨T, τ₀, hT, lt_min one_pos (inv_pos.mpr hT), min_le_left _ _, ?_⟩
  intro τ hτ hτ₀
  have hτ₁ : τ ≤ 1 := hτ₀.trans (min_le_left _ _)
  obtain ⟨b₀, hb₀, hcut⟩ := cutLoss_moment hτ hτ₁ hA
    (show 0 < c*(τ/128)^2 by positivity) 32 (by norm_num)
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb htau g d hL hg μ _ zstar hzstar htail
  have hcoord (x : g.X) : MemLp (fun z => ‖euclidSite z x‖) 64 μ ∧
      euclidLp μ 64 (fun z => ‖euclidSite z x‖) ≤ T*τ := by
    simpa using hsite μ zstar hτ htau x ((hzstar x).trans (by linarith)) (htail x)
  have hmass (r : ℝ) (hr : η/2 ≤ r) (Y : g.Y) :
      ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤
        ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (η/2) := by
    have h := CompactMinimumTools.fine_exp_mass g _ (CompactMinimumComparison.block_card_bound g hg)
      (show 0 < η/2 by positivity) Y
    calc
      _ ≤ ∑ x : g.X, Real.exp (-(η/2) * siteDist (g.index x) Y) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Bg.PathGeometry.dist_comm Y]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))
      _ ≤ _ := by
        push_cast at h
        simpa only [hL] using h
  have hTτ : T*τ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hτ₀.trans (min_le_right _ _)) hT.le
    rwa [mul_inv_cancel₀ hT.ne'] at h
  refine ⟨?_, ?_, ?_, hmass⟩
  · intro x
    obtain ⟨hm, hb⟩ := hcoord x
    refine ⟨hm.mono_exponent (by norm_num), ?_⟩
    exact (GaussianFreeEnergy.euclidLp_mono' (show (16 : ℝ≥0) ≤ 64 by norm_num)
      (by simpa using hm)).trans hb
  · have h := hcut b hb g d μ (cutoff_tail_of_minimum hτ μ zstar
      hzstar htail)
    simpa using h
  · intro r hr Y
    have h := siteWeight_moment (show (1 : ℝ≥0) ≤ 32 by norm_num) μ
      (r := r) (K := 1) (Y := Y) (fun x => by
        obtain ⟨hm, hb⟩ := hcoord x
        have e : (2*(32 : ℝ≥0)) = 64 := by norm_num
        exact ⟨by simpa only [e, ENNReal.coe_ofNat] using hm,
          by simpa only [e] using hb.trans hTτ⟩)
      (hmass r (by linarith) Y)
    simpa using h

end SigmaModel.RegularSizeEstimate
