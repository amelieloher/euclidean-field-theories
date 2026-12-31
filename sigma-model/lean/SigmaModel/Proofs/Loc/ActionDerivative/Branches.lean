module

public import SigmaModel.Statements.Loc.Prefix
import SigmaModel.Proofs.Bg.Sphere.Polar.Caps
import Mathlib.Analysis.InnerProductSpace.Calculus
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-! The branch densities of `LocBlockDerivative` and `LocActionDerivative`
with their common normalization (L2740–L2744, L2754–L2760). -/

@[expose] public section

namespace SigmaModel.LocDerivative

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

theorem weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (h : g.IsRegular A)
    (x : Lattice) : 0 ≤ g.weight x := by
  refine div_nonneg ?_ h.mass_pos.le
  unfold StepGrid.rawWeight
  split_ifs
  · exact mul_nonneg (h.bump.nonneg _) (h.bump.nonneg _)
  · exact le_rfl

theorem weight_sum {g : StepGrid} {A : ℕ → ℝ} (h : g.IsRegular A) :
    ∑ x ∈ g.block, g.weight x = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div]
  exact div_self h.mass_pos.ne'

theorem blockKernel_congr {n : ℕ} (g : StepGrid) (b : ℝ) (v : Amb n)
    {s t : Lattice → Amb n} (h : ∀ k ∈ g.block, s k = t k) :
    g.blockKernel b s v = g.blockKernel b t v := by
  have hm : g.mean s = g.mean t := Finset.sum_congr rfl fun k hk => by rw [h k hk]
  simp only [StepGrid.blockKernel, hm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

def meanDir {n : ℕ} (m : Amb n) : Amb n := ‖m‖⁻¹ • m

theorem norm_meanDir_le {n : ℕ} (m : Amb n) : ‖meanDir m‖ ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [meanDir]
  · simp [meanDir, norm_smul, hm]

theorem norm_meanDir {n : ℕ} {m : Amb n} (hm : m ≠ 0) : ‖meanDir m‖ = 1 := by
  simp [meanDir, norm_smul, hm]

def normalizer {n : ℕ} (b : ℝ) (u : Sph n) : ℝ :=
  ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n

private theorem normalizer_eq {n : ℕ} (b : ℝ) (u v : Sph n) :
    normalizer b u = normalizer b v := by
  obtain ⟨g, hg⟩ := Bg.SpherePolar.exists_spinRotation u v
  have hp := Bg.SpherePolar.spinRotation_measurePreserving g
  have he := hp.integral_comp (Bg.SpherePolar.spinRotation g).measurableEmbedding
    (fun q : Sph n => Real.exp (-b * ‖(q : Amb n) - (v : Amb n)‖ ^ 2 / 2))
  simp only [← Subtype.dist_eq, ← dist_eq_norm_sub] at he ⊢
  simpa only [normalizer, ← Subtype.dist_eq, ← dist_eq_norm_sub, ← hg,
    Bg.SpherePolar.spinRotation_dist] using he

theorem integral_pos_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) (hpos : ∀ z, 0 < f z) : 0 < ∫ z, f z ∂μ := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hi]
  have hs : Function.support f = univ := Set.eq_univ_of_forall fun z => (hpos z).ne'
  simp [hs]

def noiseScale {n : ℕ} (b : ℝ) (pole : Sph n) : ℝ :=
  Real.exp (-b) / normalizer b pole

theorem noiseScale_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (pole : Sph n) :
    0 < noiseScale b pole := by
  let _ := isProbabilityMeasure_sphUnif hn
  have hc : Continuous (fun v : Sph n => Real.exp (-b * ‖(v : Amb n) - pole‖ ^ 2 / 2)) := by
    fun_prop
  exact div_pos (Real.exp_pos _) (integral_pos_compact (sphUnif n) hc fun _ => Real.exp_pos _)

private theorem branch_eq {n : ℕ} (b : ℝ) (pole : Sph n) (v : Amb n)
    (hv : ‖v‖ = 1) (u : Amb n) (hu : ‖u‖ = 1) :
    Real.exp (-b * ‖v - u‖ ^ 2 / 2) /
      (∫ v' : Sph n, Real.exp (-b * ‖(v' : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n) =
      noiseScale b pole * Real.exp (b * inner ℝ v u) := by
  let u' : Sph n := ⟨u, by rwa [Metric.mem_sphere, dist_zero_right]⟩
  change Real.exp (-b * ‖v - u‖ ^ 2 / 2) / normalizer b u' = _
  rw [normalizer_eq b u' pole, norm_sub_sq_real, hv, hu, noiseScale]
  rw [show -b * (1 ^ 2 - 2 * inner ℝ v u + 1 ^ 2) / 2 =
    -b + b * inner ℝ v u from by ring, Real.exp_add]
  ring

theorem blockKernel_pos {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (b : ℝ) (s : Lattice → Amb n) (v : Amb n) :
    0 < g.blockKernel b s v := by
  let _ := isProbabilityMeasure_sphUnif hn
  let out (u : Amb n) := Real.exp (-b * ‖v - u‖ ^ 2 / 2) /
    ∫ v' : Sph n, Real.exp (-b * ‖(v' : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n
  have hout (u : Amb n) : 0 < out u := by
    have hc : Continuous (fun v' : Sph n => Real.exp (-b * ‖(v' : Amb n) - u‖ ^ 2 / 2)) :=
      by fun_prop
    exact div_pos (Real.exp_pos _) (integral_pos_compact _ hc fun _ => Real.exp_pos _)
  obtain ⟨k, hk, hw⟩ : ∃ k ∈ g.block, 0 < g.weight k := by
    by_contra! h
    have he : ∑ k ∈ g.block, g.weight k = 0 :=
      Finset.sum_eq_zero fun k hk => le_antisymm (h k hk) (weight_nonneg hg k)
    rw [weight_sum hg] at he
    norm_num at he
  have hsum : 0 < ∑ k ∈ g.block, g.weight k * out (s k) :=
    (mul_pos hw (hout (s k))).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (weight_nonneg hg j) (hout (s j)).le) hk)
  obtain ⟨hp, hle⟩ := Bg.SelectorFlatDeriv.proof.2.1 ‖g.mean s‖
  change 0 < selector ‖g.mean s‖ * out _ +
    (1 - selector ‖g.mean s‖) * ∑ k ∈ g.block, g.weight k * out (s k)
  rcases hle.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp (hout _).le) (mul_pos (sub_pos.mpr h) hsum)
  · simpa [h] using hout (‖g.mean s‖⁻¹ • g.mean s)

theorem blockKernel_eq_branches {n : ℕ} (g : StepGrid) (b : ℝ) (pole : Sph n)
    (s : Lattice → Amb n) (hs : ∀ k ∈ g.block, ‖s k‖ = 1) (v : Amb n) (hv : ‖v‖ = 1)
    (hsel : ∀ z ≤ 1 / 2, selector z = 0) :
    g.blockKernel b s v = noiseScale b pole *
      (selector ‖g.mean s‖ * Real.exp (b * inner ℝ v (meanDir (g.mean s))) +
        (1 - selector ‖g.mean s‖) *
          ∑ k ∈ g.block, g.weight k * Real.exp (b * inner ℝ v (s k))) := by
  unfold StepGrid.blockKernel
  dsimp only
  have hsum :
      (∑ k ∈ g.block, g.weight k * (Real.exp (-b * ‖v - s k‖ ^ 2 / 2) /
        ∫ v' : Sph n, Real.exp (-b * ‖(v' : Amb n) - s k‖ ^ 2 / 2) ∂sphUnif n)) =
      noiseScale b pole * ∑ k ∈ g.block, g.weight k * Real.exp (b * inner ℝ v (s k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [branch_eq b pole v hv (s k) (hs k hk)]
    ring
  rw [hsum]
  by_cases hm : g.mean s = 0
  · have hz : selector ‖g.mean s‖ = 0 := hsel _ (by rw [hm, norm_zero]; norm_num)
    rw [hz]
    ring
  · change selector ‖g.mean s‖ * (Real.exp (-b * ‖v - meanDir (g.mean s)‖ ^ 2 / 2) /
      (∫ v' : Sph n, Real.exp (-b * ‖(v' : Amb n) - meanDir (g.mean s)‖ ^ 2 / 2) ∂sphUnif n))
      + (1 - selector ‖g.mean s‖) * _ = _
    rw [branch_eq b pole v hv _ (norm_meanDir hm)]
    ring

end

end SigmaModel.LocDerivative
