module

public import SigmaModel.Proofs.Euclid.Pair.ResponsePath
public import SigmaModel.Proofs.Euclid.Pair.DistanceMoment
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools

/-!
# Lp estimate for the response integrands
P2:L2579–2586. Hölder at 2p and the time convolution.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {Ω : Type} {E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] {p : ℝ≥0}

/-- Norm estimate under a finite sum of nonnegative real majorants. -/
theorem sum_majorant_lp {I : Type*} [Fintype I] (hp : 1 ≤ p)
    {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    (g : I → Ω → ℝ) (A : I → ℝ)
    (hg : ∀ i, MemLp (g i) (p : ℝ≥0∞) μ ∧ lpNorm (g i) (p : ℝ≥0∞) μ ≤ A i)
    (h : ∀ ω, ‖f ω‖ ≤ ∑ i, g i ω) :
    MemLp f (p : ℝ≥0∞) μ ∧ lpNorm f (p : ℝ≥0∞) μ ≤ ∑ i, A i := by
  have hm := memLp_finsetSum univ (fun i _ => (hg i).1)
  refine ⟨hm.of_le hf (.of_forall fun ω => (h ω).trans (le_abs_self _)), ?_⟩
  refine (lpNorm_mono_real hm h).trans ?_
  have hsum := lpNorm_sum_le (s := univ) (fun i _ => (hg i).1) (by exact_mod_cast hp)
  have he : (fun a => ∑ i, g i a) = ∑ i, g i := by ext a; simp
  rw [he]
  exact hsum.trans (sum_le_sum fun i _ => (hg i).2)

theorem norm_mul_lp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (hp : 0 < p) {u : Ω → E} {v : Ω → F}
    (hu : MemLp u ((2*p : ℝ≥0) : ℝ≥0∞) μ)
    (hv : MemLp v ((2*p : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun ω => ‖u ω‖ * ‖v ω‖) (p : ℝ≥0∞) μ ∧
      lpNorm (fun ω => ‖u ω‖ * ‖v ω‖) (p : ℝ≥0∞) μ ≤
        lpNorm u ((2*p : ℝ≥0) : ℝ≥0∞) μ * lpNorm v ((2*p : ℝ≥0) : ℝ≥0∞) μ := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have he : ENNReal.ofReal (p : ℝ) = p := ENNReal.ofReal_coe_nnreal
  have h2 : ENNReal.ofReal (2*(p : ℝ)) = ((2*p : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by norm_num), he]
    norm_num
  have hrec : (2*(p : ℝ))⁻¹ + (2*(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
    field_simp
    norm_num
  have hh := Bg.LpTools.memLp_mul_and_lpNorm_le hp0 (by positivity : 0 < 2*(p : ℝ))
    (by positivity : 0 < 2*(p : ℝ)) hrec
    (by simpa only [h2] using hu.norm) (by simpa only [h2] using hv.norm)
  simpa only [he, h2, lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hv.aestronglyMeasurable]
    using hh

/-- Inserting a positive scalar coefficient into a product estimate. -/
theorem scaled_norm_mul_lp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (hp : 0 < p) {u : Ω → E} {v : Ω → F}
    (hu : MemLp u ((2*p : ℝ≥0) : ℝ≥0∞) μ)
    (hv : MemLp v ((2*p : ℝ≥0) : ℝ≥0∞) μ) {C : ℝ} (hC : 0 ≤ C) :
    MemLp (fun ω => C * ‖u ω‖ * ‖v ω‖) (p : ℝ≥0∞) μ ∧
      lpNorm (fun ω => C * ‖u ω‖ * ‖v ω‖) (p : ℝ≥0∞) μ ≤
        C * (lpNorm u ((2*p : ℝ≥0) : ℝ≥0∞) μ * lpNorm v ((2*p : ℝ≥0) : ℝ≥0∞) μ) := by
  obtain ⟨hm,hn⟩ := norm_mul_lp hp hu hv
  rw [show (fun ω => C * ‖u ω‖ * ‖v ω‖) =
    C • (fun ω => ‖u ω‖ * ‖v ω‖) by funext ω; simp [mul_assoc]]
  refine ⟨hm.const_smul _, ?_⟩
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left hn hC

end

end SigmaModel.EuclidPair
