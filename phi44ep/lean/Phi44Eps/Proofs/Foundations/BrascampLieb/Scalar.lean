module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The scalar diffusion generator and its weighted adjoint identities
used for the inequality of Brascamp and Lieb (`paper/phi44eps.tex`, lines 5867, 6507). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace Phi44Eps.Proofs.BrascampLieb

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The partial derivative in the value of the field at the site `x`; it is `spinGradient f φ x`. -/
@[expose] noncomputable def sitePartial (x : X) (f : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  fderiv ℝ f φ (Pi.single x 1)

omit [DecidableEq X] in
/-- An integral in the law `e^{-U}` is a Lebesgue integral. -/
theorem integral_gibbsMeasure {U : (X → ℝ) → ℝ} (hU : Continuous U) (g : (X → ℝ) → ℝ) :
    ∫ z, g z ∂gibbsMeasure U = ∫ z, Real.exp (-U z) * g z := by
  rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem partial_contDiff {f : (X → ℝ) → ℝ} {m n : ℕ∞ω}
    (hf : ContDiff ℝ n f) (hn : m + 1 ≤ n) (i : X) :
    ContDiff ℝ m (sitePartial i f) :=
  (hf.fderiv_right hn).clm_apply contDiff_const

omit [Fintype X] in
theorem partial_compact {f : (X → ℝ) → ℝ} (hf : HasCompactSupport f) (i : X) :
    HasCompactSupport (sitePartial i f) :=
  hf.fderiv_apply (𝕜 := ℝ) _

theorem partial_measurable (f : (X → ℝ) → ℝ) (i : X) :
    Measurable (sitePartial i f) :=
  measurable_fderiv_apply_const ℝ f (Pi.single i 1)

theorem partial_comm {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : X) :
    sitePartial i (sitePartial j f) = sitePartial j (sitePartial i f) := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have he (k : X) : fderiv ℝ (sitePartial k f) z =
      (fderiv ℝ (fderiv ℝ f) z).flip (Pi.single k 1) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single k 1)) z = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    ext w
    simp
  change fderiv ℝ (sitePartial j f) z (Pi.single i 1) =
    fderiv ℝ (sitePartial i f) z (Pi.single j 1)
  rw [he, he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- The weighted adjoint of the partial derivative in coordinate i. -/
@[expose] noncomputable def adjPartial (W : (X → ℝ) → ℝ) (i : X)
    (g : (X → ℝ) → ℝ) (z : X → ℝ) : ℝ :=
  sitePartial i W z * g z - sitePartial i g z

/-- The nonnegative scalar operator ∂*∂ in the Gibbs law. -/
@[expose] noncomputable def scalarOperator (W q : (X → ℝ) → ℝ) (z : X → ℝ) : ℝ :=
  ∑ i, adjPartial W i (sitePartial i q) z

theorem adjPartial_contDiff {W g : (X → ℝ) → ℝ} {m n : ℕ∞ω}
    (hW : ContDiff ℝ n W) (hg : ContDiff ℝ n g) (hm : m + 1 ≤ n) (i : X) :
    ContDiff ℝ m (adjPartial W i g) :=
  ((partial_contDiff hW hm i).mul (hg.of_le (le_self_add.trans hm))).sub
    (partial_contDiff hg hm i)

omit [Fintype X] in
theorem adjPartial_compact (W : (X → ℝ) → ℝ) {g : (X → ℝ) → ℝ}
    (hg : HasCompactSupport g) (i : X) : HasCompactSupport (adjPartial W i g) :=
  hg.mul_left.sub (partial_compact hg i)

private theorem scalar_contDiff {W q : (X → ℝ) → ℝ} {m n : ℕ∞ω}
    (hW : ContDiff ℝ (m + 1) W) (hq : ContDiff ℝ n q) (hm : m + 1 + 1 ≤ n) :
    ContDiff ℝ m (scalarOperator W q) :=
  ContDiff.sum fun i _ => adjPartial_contDiff hW (partial_contDiff hq hm i) le_rfl i

private theorem scalar_compact (W : (X → ℝ) → ℝ) {q : (X → ℝ) → ℝ}
    (hq : HasCompactSupport q) : HasCompactSupport (scalarOperator W q) := by
  unfold scalarOperator
  generalize (Finset.univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero (α := X → ℝ) (β := ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (adjPartial_compact W (partial_compact hq i) i).add ih

/-- Integration by parts with a compactly supported test and a differentiable
function whose partial derivative is locally bounded. -/
theorem adjPartial_integral {W f g : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ 1 W) (hf : Differentiable ℝ f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (i : X)
    (hfLoc : ∀ K : Set (X → ℝ), IsCompact K → ∃ M : ℝ,
      ∀ z ∈ K, ‖sitePartial i f z‖ ≤ M) :
    (∫ z, f z * adjPartial W i g z ∂gibbsMeasure W) =
      ∫ z, sitePartial i f z * g z ∂gibbsMeasure W := by
  let ρ := fun z => Real.exp (-W z)
  let G := fun z => ρ z * g z
  have hG : ContDiff ℝ 1 G := hW.neg.exp.mul hg
  have hGc : HasCompactSupport G := hgc.mul_left
  obtain ⟨M, hM⟩ := hfLoc (tsupport G) hGc.isCompact
  have hi : Integrable (fun z => sitePartial i f z * G z) := by
    refine ((hG.continuous.norm.integrable_of_hasCompactSupport hGc.norm).const_mul
      (max M 0)).mono' ((partial_measurable f i).aestronglyMeasurable.mul
        hG.continuous.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    by_cases hz : z ∈ tsupport G
    · exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero, mul_zero]
  have hi' : Integrable (fun z => f z * sitePartial i G z) :=
    (hf.continuous.mul (partial_contDiff hG (m := 0) (by norm_num) i).continuous).integrable_of_hasCompactSupport (partial_compact hGc i).mul_left
  have hfg : Integrable (fun z => f z * G z) :=
    (hf.continuous.mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
  have hb : (∫ z, f z * sitePartial i G z) = -(∫ z, sitePartial i f z * G z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hi' hfg
      (fun z _ => hf z) (fun z _ => hG.differentiable one_ne_zero z)
  have he (z : X → ℝ) : sitePartial i G z = -(ρ z * adjPartial W i g z) := by
    have hρ := (hW.differentiable one_ne_zero z).hasFDerivAt.neg.exp
    have hd := (hg.differentiable one_ne_zero z).hasFDerivAt
    change fderiv ℝ G z (Pi.single i 1) = _
    rw [show fderiv ℝ G z = _ from (hρ.mul hd).fderiv]
    simp only [adjPartial, sitePartial, add_apply, smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply, ρ]
    ring
  simp_rw [he, mul_neg, integral_neg] at hb
  rw [integral_gibbsMeasure hW.continuous, integral_gibbsMeasure hW.continuous]
  calc
    _ = ∫ z, f z * (ρ z * adjPartial W i g z) := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      change ρ z * (f z * _) = _
      ring
    _ = ∫ z, sitePartial i f z * G z := neg_injective hb
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      change _ = ρ z * (sitePartial i f z * g z)
      dsimp [G]
      ring

theorem continuous_partial_locallyBounded {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : X)
    (K : Set (X → ℝ)) (hK : IsCompact K) : ∃ M : ℝ, ∀ z ∈ K, ‖sitePartial i f z‖ ≤ M := by
  have hc := (partial_contDiff hf (m := 0) (by norm_num) i).continuous.norm
  obtain ⟨M, hM⟩ := (hK.image hc).bddAbove
  exact ⟨M, fun z hz => hM (Set.mem_image_of_mem _ hz)⟩

theorem scalar_integral {W f q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsMeasure W)]
    (hW : ContDiff ℝ 1 W) (hf : Differentiable ℝ f) (hq : ContDiff ℝ ∞ q)
    (hqc : HasCompactSupport q) (hf₂ : MemLp f 2 (gibbsMeasure W))
    (hfLoc : ∀ i K, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, ‖sitePartial i f z‖ ≤ M) :
    (∫ z, f z * scalarOperator W q z ∂gibbsMeasure W) =
      ∑ i, ∫ z, sitePartial i f z * sitePartial i q z ∂gibbsMeasure W := by
  have hq₁ (i : X) := partial_contDiff (hq.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)) (m := 1)
    (by norm_num) i
  have hqcs (i : X) := partial_compact hqc i
  simp only [scalarOperator, Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      adjPartial_integral hW hf (hq₁ i) (hqcs i) i (hfLoc i)
  · intro i _
    have hi : MemLp (adjPartial W i (sitePartial i q)) 2 (gibbsMeasure W) :=
      (adjPartial_contDiff hW (hq₁ i) (m := 0) (by norm_num) i).continuous.memLp_of_hasCompactSupport
        (adjPartial_compact W (hqcs i) i)
    exact hf₂.integrable_mul hi

theorem scalar_contDiff_one {W q : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ 1 (scalarOperator W q) :=
  scalar_contDiff (by norm_num; exact hW) hq (by simp)

theorem scalar_memLp {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsMeasure W)]
    (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    MemLp (scalarOperator W q) 2 (gibbsMeasure W) :=
  (scalar_contDiff_one hW hq).continuous.memLp_of_hasCompactSupport (scalar_compact W hqc)

theorem partial_memLp {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsMeasure W)]
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (i : X) :
    MemLp (sitePartial i q) 2 (gibbsMeasure W) :=
  (partial_contDiff hq (m := 0) (by simp) i).continuous.memLp_of_hasCompactSupport (partial_compact hqc i)

/-- The generator commutes with the gradient up to multiplication by the Hessian. -/
theorem partial_scalarOperator {W q : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q)
    (i : X) (z : X → ℝ) :
    sitePartial i (scalarOperator W q) z =
      scalarOperator W (sitePartial i q) z +
        ∑ j, sitePartial i (sitePartial j W) z * sitePartial j q z := by
  have hdW (j : X) := (partial_contDiff hW (m := 1) (by norm_num) j).differentiable one_ne_zero z
  have hdq (j : X) := (partial_contDiff hq (m := ∞) (by simp) j).differentiable (by simp) z
  have hdq₂ (j : X) := (partial_contDiff (partial_contDiff hq (m := ∞) (by simp) j) (m := ∞)
    (by simp) j).differentiable (by simp) z
  have ha (j : X) : DifferentiableAt ℝ (adjPartial W j (sitePartial j q)) z :=
    ((hdW j).mul (hdq j)).sub (hdq₂ j)
  change fderiv ℝ (fun z => ∑ j, adjPartial W j (sitePartial j q) z) z (Pi.single i 1) = _
  rw [fderiv_fun_sum (fun j _ => ha j), sum_apply]
  unfold scalarOperator
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold adjPartial
  rw [fderiv_fun_sub (f := fun y => sitePartial j W y * sitePartial j q y)
    ((hdW j).mul (hdq j)) (hdq₂ j), fderiv_fun_mul (hdW j) (hdq j)]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  change sitePartial j W z * sitePartial i (sitePartial j q) z +
    sitePartial j q z * sitePartial i (sitePartial j W) z -
    sitePartial i (sitePartial j (sitePartial j q)) z = _
  rw [partial_comm (partial_contDiff hq (m := 2) (by simp) j) i j,
    partial_comm (hq.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)) i j]
  ring

end Phi44Eps.Proofs.BrascampLieb
