module

public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Innovation.Limit
import Phi44Eps.Proofs.S1112.Innovation.Transfer
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S9.LatticeChain.FineNoise
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The equation of the observation: Lemma 11.4

Paper `paper/phi44eps.tex`, `l.scal.innov` (line 3912). For the observations of the critical field the process `ζ̃_r = h_r - ∫_r^∞ α d_u K_u m_u(h_u) du/u` has the law of `(ζ_r)`.

The martingale argument of the paper is used between two lengths `r ≤ R`, with `GaussianInnovation` in place of Lévy's theorem (`Step.lean`): the increments `ζ̃_u - ζ̃_R` have the law of
`ζ_u - ζ_R`. Both `ζ_R` and `ζ̃_R` tend to zero in the mean as `R → ∞` (`Limit.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ObsInnovation

open Phi44Eps.Proofs.LatticeChain

variable {ε lam : ℝ} {g : ℝ≥0∞} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field}

private theorem iUnion_Ioi : (⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1))) = Ioi 0 := by
  ext u
  simp only [mem_iUnion, mem_Ioi]
  exact ⟨fun ⟨n, hn⟩ => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hn, exists_nat_one_div_lt⟩

/-- The paths at all lengths and all sites. -/
private theorem ae_all_paths (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) :
    ∀ᵐ ω ∂P, ∀ x : Site, (∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), H u ω ∈ linearSources ∧ Summable fun y => smoothingKernel u (x - y) * meanAt ε g lam y (u, H u ω)) ∧
      ∀ r : ℝ, 0 < r → IntegrableOn (fun u => driftAt ε g lam x (u, H u ω)) (Ioi r) := by
  have h1 : ∀ᵐ ω ∂P, ∀ (x : Site) (n : ℕ), _ := ae_all_iff.2 fun x => ae_all_iff.2 fun n : ℕ =>
    ae_paths hε hgb hlam ch (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) x
  filter_upwards [h1] with ω hω x
  constructor
  · rw [← iUnion_Ioi, ae_restrict_iUnion_iff]
    exact fun n => (hω x n).1.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact (hω x n).2.mono_set (Ioi_subset_Ioi hn.le)

omit m in
/-- The innovation is continuous in the length. -/
private theorem continuousOn_innov {ω : Ω} {x : Site} (h1 : ContinuousOn (fun u => H u ω x) (Ioi 0))
    (h2 : ∀ r : ℝ, 0 < r → IntegrableOn (fun u => driftAt ε g lam x (u, H u ω)) (Ioi r)) : ContinuousOn (fun r => innov ε g lam H r ω x) (Ioi 0) := by
  refine h1.sub fun r hr => ?_
  have h3 := (h2 (r / 2) (half_pos hr)).continuousOn_Ici_primitive_Ioi
  exact (h3.continuousAt (Ici_mem_nhds (half_lt_self hr))).continuousWithinAt

/-- **The innovation is a noise with the law of `ζ`**, at a mass `λ ≥ λ_c`. -/
private theorem isGaussianNoise_innov (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) :
    IsGaussianNoise (Ioi 0) (fun r r' x y => cutKernel ε (max r r') (x - y)) (innov ε g lam H) P := by
  have hP := ch.isProbabilityMeasure
  have hS : chainLengths ⊤ = Ioi 0 := Set.ext fun s => mem_chainLengths_top
  have hn : IsGaussianNoise (Ioi 0) (fun r r' x y => windowKernel ε (max r r') ⊤ (x - y)) (chainNoise ε φ H) P := hS ▸ ch.noise
  obtain ⟨h1, h2, h3⟩ := gaussian_of_combinations (X := fun (p : Ioi (0 : ℝ) × Site) ω => chainNoise ε φ H p.1 ω p.2) (Y := fun (p : Ioi (0 : ℝ) × Site) ω => innov ε g lam H p.1 ω p.2)
    hn.gaussian (fun p => hn.gaussian.aemeasurable p) (fun p => aemeasurable_innov hε hgb hlam ch p.1.2 p.2)
    fun ι _ p c => map_combinations hε hgb hlam ch (fun i => (p i).1) (fun i => (p i).1.2) (fun i => (p i).2) c
  refine ⟨h1, fun r hr x => (h2 (⟨r, hr⟩, x)).trans (hn.mean_zero r hr x), fun r hr r' hr' x y => ?_, ?_⟩
  · refine (h3 (⟨r, hr⟩, x) (⟨r', hr'⟩, y)).trans ((hn.covariance r hr r' hr' x y).trans ?_)
    rw [windowKernel_top]
  · obtain ⟨E, -, hE, hEg⟩ := exists_goodEvent hε hgb ch
    filter_upwards [hE, ae_all_paths hε hgb hlam ch] with ω h4 h5 x
    exact continuousOn_innov ((hEg ω h4).2.1 x) (h5 x).2

private theorem driftAt_eq {u : ℝ} (hu : 0 < u) {k : Field} (hk : k ∈ linearSources) (x : Site) : driftAt ε g (criticalMass ε g) x (u, k) = observationDrift ε g u k x := by
  simp only [driftAt, observationDrift, meanAt_eq hu hk, rate]
  ring

end ObsInnovation

open ObsInnovation LatticeChain in
/-- **Lemma 11.4, the equation of the observation** (`Phi44Eps.ObservationInnovation.Stmt`). -/
theorem observationInnovation : Phi44Eps.ObservationInnovation.Stmt := by
  refine ⟨1 / 5, by norm_num, fun ε h0 h1 g hg Ω _ P φ H ch => ?_⟩
  have hε : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨h0.le, h1.le⟩
  have hgb := (susceptibilityThresholdDivergence ε hε g hg).1
  -- along almost every path the drift is that of the statement
  have key : ∀ᵐ ω ∂P, ∀ x : Site,
      (∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), LatticeLawExists ε g (criticalMass ε g) (cutKernel ε u) (H u ω) ∧
        (Summable fun y => smoothingKernel u (x - y) * fieldMean (criticalCutLaw ε g u (H u ω)) y) ∧
        driftAt ε g (criticalMass ε g) x (u, H u ω) = observationDrift ε g u (H u ω) x) ∧
      ∀ r : ℝ, 0 < r → IntegrableOn (fun u => driftAt ε g (criticalMass ε g) x (u, H u ω)) (Ioi r) := by
    filter_upwards [ae_all_paths hε hgb le_rfl ch] with ω hω x
    refine ⟨?_, (hω x).2⟩
    filter_upwards [(hω x).1, ae_restrict_mem measurableSet_Ioi] with u h2 hu
    refine ⟨latticeLawExists_of_mem hε hgb le_rfl hu h2.1, ?_, driftAt_eq hu h2.1 x⟩
    simpa only [meanAt_eq hu h2.1] using h2.2
  have hd {ω : Ω} {x : Site} (h : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), LatticeLawExists ε g (criticalMass ε g) (cutKernel ε u) (H u ω) ∧
      (Summable fun y => smoothingKernel u (x - y) * fieldMean (criticalCutLaw ε g u (H u ω)) y) ∧
        driftAt ε g (criticalMass ε g) x (u, H u ω) = observationDrift ε g u (H u ω) x) {r : ℝ} (hr : 0 < r) :
      (fun u => driftAt ε g (criticalMass ε g) x (u, H u ω)) =ᵐ[volume.restrict (Ioi r)] fun u => observationDrift ε g u (H u ω) x :=
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hr.le) (h.mono fun u hu => hu.2.2)
  refine ⟨key.mono fun ω hω x => ⟨(hω x).1.mono fun u hu => ⟨hu.1, hu.2.1⟩, fun r hr => ((hω x).2 r hr).congr (hd (hω x).1 hr)⟩, ?_⟩
  refine isGaussianNoise_congr (isGaussianNoise_innov hε hgb le_rfl ch) (key.mono fun ω hω r hr x => ?_)
  rw [innov, innovation, integral_congr_ae (hd (hω x).1 hr)]

end Phi44Eps.Proofs
