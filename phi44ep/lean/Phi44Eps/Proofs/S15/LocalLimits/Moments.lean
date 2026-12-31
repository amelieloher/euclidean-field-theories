module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.S15.LocalLimits.Uniform
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Limits.Lattice
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# The free states as the mass decreases to `λ_c`

* `convergesLocally_of_moments`: laws with the Gaussian bounds, bounded second moments and convergent moments converge locally.
* `exists_secondMoment_bound`: the second moments are bounded for all masses `λ ≥ λ_c`, on every torus and on `ℤ³` (`paper/phi44eps.tex`, e.ferro.second, line 979; line 5463).
* `convergesLocally_mass`: without cutoff, `E` at the mass `λ` converges locally to the critical field as `λ ↓ λ_c` (Lemma 5.8(i)).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LocalLimits

variable {ε : ℝ} {g : ℝ≥0∞}

private theorem uniform_of_gaussian {ι : Type*} {l : Filter ι} {μ : ι → Measure Field} {M : ℝ} (h : ∀ᶠ i in l, HasExpMoments (μ i) ∧ GaussianMomentBounds (μ i) ∧ ∀ x, pairMoment (μ i) x x ≤ M) :
    HasUniformExpMoments μ l := by
  refine ⟨h.mono fun _ hi => hi.1.1, fun s C => ?_⟩
  set n : ℝ := |C| * #s with hn
  refine ⟨1 + ∑ x ∈ s, (Real.exp (n ^ 2 * M / 2) + Real.exp ((-n) ^ 2 * M / 2)), ?_⟩
  filter_upwards [h] with i ⟨hE, hG, hd⟩
  have hP := hE.1
  have hE' (x : Site) (t : ℝ) : ∫ φ, Real.exp (t * φ x) ∂μ i ≤ Real.exp (t ^ 2 * M / 2) := (Limits.site_exp_le hE hG x t).2.trans (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left (hd x) (sq_nonneg t)
    linarith))
  have i0 (x : Site) (t : ℝ) := (Limits.site_exp_le hE hG x t).1
  have i1 : ∀ x ∈ s, Integrable (fun φ : Field => Real.exp (n * φ x) + Real.exp (-n * φ x)) (μ i) := fun x _ => (i0 x n).add (i0 x (-n))
  have i2 : Integrable (fun φ : Field => 1 + ∑ x ∈ s, (Real.exp (n * φ x) + Real.exp (-n * φ x))) (μ i) := (integrable_const 1).add (integrable_finsetSum _ i1)
  refine ⟨hE.2 s C, (integral_mono (hE.2 s C) i2 fun φ => FreeState.exp_sum_abs_le s C φ).trans ?_⟩
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ i1), integral_finsetSum _ i1]
  simp only [integral_const, probReal_univ, one_smul]
  refine add_le_add le_rfl (sum_le_sum fun x _ => ?_)
  rw [integral_add (i0 x n) (i0 x (-n))]
  exact add_le_add (hE' x n) (hE' x (-n))

/-- Laws with Gaussian bounds, bounded second moments and convergent moments converge locally. -/
theorem convergesLocally_of_moments {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → Measure Field} {ν : Measure Field} {M : ℝ}
    (h : ∀ᶠ i in l, HasExpMoments (μ i) ∧ GaussianMomentBounds (μ i) ∧ ∀ x, pairMoment (μ i) x x ≤ M) (hν : HasExpMoments ν)
    (hm : ∀ (m : ℕ) (x : Fin m → Site), Tendsto (fun i => spinMoment (μ i) univ x) l (𝓝 (spinMoment ν univ x))) : ConvergesLocally μ l ν := by
  classical
  obtain ⟨ν', hν', hloc, -⟩ := localLimitExists ι l μ (uniform_of_gaussian h) fun m x => ⟨_, hm m x⟩
  have he : ν' = ν := by
    refine lawDeterminedByMoments Site ν' ν hν' hν fun m x => ?_
    have hx (i : Fin m) : x i ∈ univ.image x := mem_image_of_mem x (mem_univ i)
    have hc : Continuous fun z : {y // y ∈ univ.image x} → ℝ => ∏ i, z ⟨x i, hx i⟩ := by fun_prop
    exact tendsto_nhds_unique (hloc _ _ hc (Sources.expBounded_monomial _)).2.2 (hm m x)
  exact he ▸ hloc

theorem torusCutLawTop_top (n : ℕ) [NeZero n] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : torusCutLawTop n ε g lam ⊤ 0 = torusLaw n ε g lam 0 0 := by
  simp [torusCutLawTop, torusCutKernelTop]

theorem hasExpMoments_torusLaw (hg : 0 < g) (n : ℕ) [NeZero n] (lam : ℝ) : HasExpMoments (torusLaw n ε g lam 0 0) := hasExpMoments_ferroLaw hg _ _ _

private theorem integral_sq_of_ae {X : Type*} {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {b : ℝ} (h : ∀ᵐ φ ∂μ, ∀ x, φ x ^ 2 = b) (x : X) : ∫ φ, φ x ^ 2 ∂μ = b := by
  rw [integral_congr_ae (h.mono fun φ hφ => hφ x)]
  simp

private theorem pairMoment_self {X : Type*} (μ : Measure (X → ℝ)) (x : X) : pairMoment μ x x = ∫ φ, φ x ^ 2 ∂μ := by simp only [pairMoment, sq]

/-- The free state without cutoff: existence and Lemma 5.1. -/
theorem freeState_facts (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hgb : IsFerroParam g (-lam)) :
    CutLawTopExists ε g lam ⊤ 0 ∧ HasExpMoments (cutLawTop ε g lam ⊤ 0) ∧ GaussianMomentBounds (cutLawTop ε g lam ⊤ 0) := by
  obtain ⟨h1, h2⟩ := freeStateInequalities g (-lam) _ hgb (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top)
  exact ⟨h1, h2.expMoments, h2.gaussian⟩

/-- **The second moments are bounded close to criticality** (line 5463), for all masses `λ ≥ λ_c`. -/
theorem exists_secondMoment_bound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (g : ℝ≥0∞) : ∃ M : ℝ, ∀ lam, criticalMass ε g ≤ lam → IsFerroParam g (-lam) →
    (∀ (n : ℕ) [NeZero n] (x : TorusSite n), ∫ φ, φ x ^ 2 ∂torusLaw n ε g lam 0 0 ≤ M) ∧ ∀ x, ∫ φ, φ x ^ 2 ∂cutLawTop ε g lam ⊤ 0 ≤ M := by
  by_cases ht : g = ⊤
  · refine ⟨-criticalMass ε g, fun lam hlam hgb => ?_⟩
    obtain ⟨h1, h2⟩ := (secondMomentBound ε hε g lam ⊤ hgb ENNReal.zero_lt_top).1 ht
    refine ⟨fun n _ x => ?_, fun x => ?_⟩
    · have h3 := h1 n 0
      rw [torusCutLawTop_top] at h3
      have := (hasExpMoments_torusLaw (ε := ε) hgb.1 n lam).1
      rw [integral_sq_of_ae h3 x]
      linarith
    · have := (freeState_facts hε hgb).2.1.1
      rw [integral_sq_of_ae h2 x]
      linarith
  · refine ⟨max (-criticalMass ε g) 0 / g.toReal + 1 / √g.toReal, fun lam hlam hgb => ?_⟩
    obtain ⟨h1, -, h2⟩ := (secondMomentBound ε hε g lam ⊤ hgb ENNReal.zero_lt_top).2 (lt_top_iff_ne_top.2 ht)
    have h3 : max (-lam) 0 / g.toReal + 1 / √g.toReal ≤ max (-criticalMass ε g) 0 / g.toReal + 1 / √g.toReal := by gcongr
    refine ⟨fun n _ x => ?_, fun x => ?_⟩
    · have h4 := (h1 n x).2.2
      rw [torusCutLawTop_top, pairMoment_self] at h4
      exact h4.trans h3
    · rw [← pairMoment_self]
      exact (h2 x).trans h3

/-- **The free states without cutoff converge locally to the critical field** as `λ ↓ λ_c`. -/
theorem convergesLocally_mass (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) :
    ConvergesLocally (fun lam => cutLawTop ε g lam ⊤ 0) (𝓝[>] criticalMass ε g) (cutLawTop ε g (criticalMass ε g) ⊤ 0) := by
  have hgb := Threshold.isFerroParam_criticalMass hε hg
  obtain ⟨M, hM⟩ := exists_secondMoment_bound hε g
  refine convergesLocally_of_moments (M := M) ?_ (freeState_facts hε hgb).2.1 fun m x => ?_
  · filter_upwards [nhdsWithin_le_nhds (Threshold.eventually_isFerroParam hgb), self_mem_nhdsWithin] with lam h1 h2
    obtain ⟨-, h3, h4⟩ := freeState_facts hε h1
    exact ⟨h3, h4, fun x => (pairMoment_self _ x).trans_le ((hM lam (le_of_lt h2) h1).2 x)⟩
  · have h1 := ((freeLawLimitsMonotone ε hε g _ ⊤ hgb ENNReal.zero_lt_top).2.1 m x).2
    refine h1.comp (f := fun lam : ℝ => ((⊤ : ℝ≥0∞), lam)) (Tendsto.prodMk ?_ ?_)
    · exact tendsto_const_nhdsWithin (Set.mem_Iic.2 le_rfl)
    · exact tendsto_id.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

end Phi44Eps.Proofs.LocalLimits
