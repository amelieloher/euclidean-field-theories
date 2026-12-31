module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.Mollify
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Locally Lipschitz functions are in the form domain

The target is `lipschitzInFormDomain` (`paper/phi44eps.tex`, line 5814: the form domain "contains the locally Lipschitz functions which grow, with their gradients, at most polynomially"). A Lipschitz
function with compact support is mollified: the functions converge everywhere, the gradients almost everywhere, and both are bounded. In general one multiplies with the cutoffs `χ(φ/(n+1))`.
Only the absolute continuity of the law is used (`hasFormGradient_of_locallyLipschitz`).
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace Phi44Eps.Proofs.FormDomain

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

omit [DecidableEq X] in
/-- Rademacher's theorem for locally Lipschitz functions. -/
theorem ae_differentiableAt_of_locallyLipschitz {F : (X → ℝ) → ℝ} (hF : LocallyLipschitz F) : ∀ᵐ φ : X → ℝ, DifferentiableAt ℝ F φ := by
  have h (n : ℕ) : ∀ᵐ φ : X → ℝ, φ ∈ Metric.closedBall (0 : X → ℝ) n → DifferentiableWithinAt ℝ F (Metric.closedBall 0 n) φ := by
    obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := Metric.closedBall 0 n)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    exact hK.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.2 h] with φ hφ
  obtain ⟨n, hn⟩ := exists_nat_gt ‖φ‖
  exact (hφ n (by simpa using hn.le)).differentiableAt (Metric.closedBall_mem_nhds_of_mem (by simpa using hn))

omit [DecidableEq X] in
/-- Products of real locally Lipschitz functions are locally Lipschitz. -/
theorem locallyLipschitz_mul {F G : (X → ℝ) → ℝ} (hF : LocallyLipschitz F) (hG : LocallyLipschitz G) : LocallyLipschitz fun φ => F φ * G φ :=
  ((contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 * p.2).locallyLipschitz).comp (hF.prodMk hG)

/-- The product rule for the gradient. -/
theorem gradE_mul {F G : (X → ℝ) → ℝ} {φ : X → ℝ} (hF : DifferentiableAt ℝ F φ) (hG : DifferentiableAt ℝ G φ) :
    gradE (fun ψ => F ψ * G ψ) φ = F φ • gradE G φ + G φ • gradE F φ := by
  ext x
  simp only [gradE_apply, PiLp.add_apply, PiLp.smul_apply, fderiv_fun_mul hF hG, add_apply, smul_apply]

omit [DecidableEq X] in
private theorem norm_le_sum (v : EuclideanSpace ℝ X) : ‖v‖ ≤ ∑ x, |v.ofLp x| := by
  have h₀ : 0 ≤ ∑ x, |v.ofLp x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine abs_le_of_sq_le_sq' ?_ h₀ |>.2
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => abs_nonneg (v.ofLp x)

private theorem abs_fderiv_single_le (F : (X → ℝ) → ℝ) (φ : X → ℝ) (x : X) : |fderiv ℝ F φ (Pi.single x 1)| ≤ ‖fderiv ℝ F φ‖ := by
  simpa [Pi.norm_single] using (fderiv ℝ F φ).le_opNorm (Pi.single x 1)

/-- The Euclidean norm of the gradient is bounded by the norm of the derivative. -/
theorem norm_gradE_le (F : (X → ℝ) → ℝ) (φ : X → ℝ) : ‖gradE F φ‖ ≤ Fintype.card X * ‖fderiv ℝ F φ‖ := by
  refine (norm_le_sum _).trans ((Finset.sum_le_sum fun x _ => abs_fderiv_single_le F φ x).trans_eq ?_)
  simp

omit [DecidableEq X] in
private theorem lipschitz_of_compact {F : (X → ℝ) → ℝ} (hF : LocallyLipschitz F) (hc : HasCompactSupport F) : ∃ K : ℝ≥0, LipschitzWith K F := by
  obtain ⟨M, hM⟩ := hF.continuous.bounded_above_of_compact_support hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : X → ℝ)
  have hz {φ : X → ℝ} (h : R < ‖φ‖) : F φ = 0 := image_eq_zero_of_notMem_tsupport fun hφ => absurd (hR hφ) (by simpa using h)
  obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := Metric.closedBall 0 (R + 1))).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨K + 2 * M.toNNReal, LipschitzWith.of_dist_le_mul fun φ ψ => ?_⟩
  have hcoe : ((K + 2 * M.toNNReal : ℝ≥0) : ℝ) = K + 2 * M := by simp [hM₀]
  rw [hcoe, add_mul]
  have hK₀ : 0 ≤ (K : ℝ) * dist φ ψ := by positivity
  have hM₁ : 0 ≤ 2 * M * dist φ ψ := by positivity
  rcases le_or_gt 1 (dist φ ψ) with h | h
  · have h₁ : dist (F φ) (F ψ) ≤ 2 * M := by
      rw [dist_eq_norm]
      linarith only [norm_sub_le (F φ) (F ψ), hM φ, hM ψ]
    have h₂ : 2 * M * 1 ≤ 2 * M * dist φ ψ := mul_le_mul_of_nonneg_left h (by positivity)
    linarith only [h₁, h₂, hK₀]
  · have hφψ := norm_sub_norm_le φ ψ
    have hψφ := norm_sub_norm_le ψ φ
    rw [← dist_eq_norm] at hφψ hψφ
    rw [dist_comm] at hψφ
    by_cases hin : ‖φ‖ ≤ R + 1 ∧ ‖ψ‖ ≤ R + 1
    · have := hK.dist_le_mul φ (by simpa using hin.1) ψ (by simpa using hin.2)
      linarith only [this, hM₁]
    · have h₁ : R < ‖φ‖ ∧ R < ‖ψ‖ := by
        rw [not_and_or, not_le, not_le] at hin
        rcases hin with hin | hin <;> constructor <;> linarith only [hin, h, hφψ, hψφ]
      rw [hz h₁.1, hz h₁.2, dist_self]
      linarith only [hK₀, hM₁]

/-- A locally Lipschitz function with compact support is in the form domain. -/
theorem hasFormGradient_of_compactSupport [IsFiniteMeasure μ] (hμ : μ ≪ volume) {F : (X → ℝ) → ℝ} (hF : LocallyLipschitz F) (hc : HasCompactSupport F) :
    HasFormGradient μ F (gradE F) := by
  obtain ⟨K, hK⟩ := lipschitz_of_compact hF hc
  obtain ⟨M, hM⟩ := hF.continuous.bounded_above_of_compact_support hc
  have hd (φ : X → ℝ) : ‖fderiv ℝ F φ‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hK
  have hd' (φ : X → ℝ) (x : X) : |fderiv ℝ F φ (Pi.single x 1)| ≤ K := (abs_fderiv_single_le F φ x).trans (hd φ)
  have hdm (x : X) : LocallyIntegrable fun φ => fderiv ℝ F φ (Pi.single x 1) :=
    (locallyIntegrable_const (K : ℝ)).mono (measurable_fderiv_apply_const ℝ F _).aestronglyMeasurable
      (Eventually.of_forall fun φ => (hd' φ x).trans (le_abs_self _))
  obtain ⟨L, hg⟩ : ∃ L : ℝ, ∀ (j : ℕ) (φ : X → ℝ), ‖gradE (moll j F) φ‖ ≤ L := by
    refine ⟨∑ _x : X, (K : ℝ), fun j φ => ?_⟩
    refine (norm_le_sum _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [gradE_apply, moll_fderiv j hK]
    exact moll_abs_le j (fun q => hd' q x) φ
  have hF₂ : MemLp F 2 μ := MemLp.of_bound hF.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hV₂ : MemLp (gradE F) 2 μ := MemLp.of_bound (gradE_measurable F).aestronglyMeasurable (Fintype.card X * K)
    (Eventually.of_forall fun φ => (norm_gradE_le F φ).trans (mul_le_mul_of_nonneg_left (hd φ) (Nat.cast_nonneg _)))
  have hs (j : ℕ) : ContDiff ℝ ∞ (moll j F) := moll_contDiff j hF.continuous.locallyIntegrable
  refine .of_tendsto (fun j => hasFormGradient_testFunction ⟨moll j F, hs j, moll_hasCompactSupport j hc⟩) hF₂ hV₂ ?_ ?_
  · have hle (j : ℕ) (φ : X → ℝ) : ‖(moll j F - F) φ‖ ≤ M + ‖F φ‖ := by
      have h₁ : ‖moll j F φ‖ ≤ M := moll_abs_le j hM φ
      have h₂ : ‖(moll j F - F) φ‖ ≤ ‖moll j F φ‖ + ‖F φ‖ := norm_sub_le _ _
      linarith only [h₁, h₂]
    refine tendsto_eLpNorm_of_dominated (fun j => ((hs j).continuous.sub hF.continuous).aestronglyMeasurable) ((memLp_const M).add hF₂.norm) (fun j => Eventually.of_forall (hle j)) ?_
    filter_upwards [hμ.ae_le (moll_ae_tendsto hF.continuous.locallyIntegrable)] with φ hφ
    simpa using hφ.sub_const (F φ)
  · have hle (j : ℕ) (φ : X → ℝ) : ‖(gradE (moll j F) - gradE F) φ‖ ≤ L + ‖gradE F φ‖ := by
      have h₂ : ‖(gradE (moll j F) - gradE F) φ‖ ≤ ‖gradE (moll j F) φ‖ + ‖gradE F φ‖ := norm_sub_le _ _
      linarith only [hg j φ, h₂]
    have hb : MemLp (fun φ => L + ‖gradE F φ‖) 2 μ := (memLp_const L).add hV₂.norm
    refine tendsto_eLpNorm_of_dominated (fun j => ((gradE_measurable _).sub (gradE_measurable _)).aestronglyMeasurable) hb (fun j => Eventually.of_forall (hle j)) ?_
    filter_upwards [hμ.ae_le (ae_all_iff.2 fun x => moll_ae_tendsto (hdm x))] with φ hφ
    have h₁ : Tendsto (fun j => gradE (moll j F) φ) atTop (𝓝 (gradE F φ)) := by
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun x => ?_)
      refine (hφ x).congr fun j => ?_
      exact (moll_fderiv j hK φ _).symm
    simpa using h₁.sub_const (gradE F φ)

private theorem exists_cutoff (X : Type*) [Fintype X] [DecidableEq X] : ∃ (χ : ℕ → (X → ℝ) → ℝ) (M : ℝ), (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ ∀ φ, 0 ≤ χ n φ ∧ χ n φ ≤ 1 ∧ ‖gradE (χ n) φ‖ ≤ M) ∧
    ∀ φ : X → ℝ, ∀ᶠ n in atTop, χ n φ = 1 ∧ gradE (χ n) φ = 0 := by
  let b : ContDiffBump (0 : X → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨M, hM⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  let c (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hc (n : ℕ) : 0 < c n := by positivity
  have hc₁ (n : ℕ) : c n ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine ⟨fun n φ => b (c n • φ), Fintype.card X * M, fun n => ⟨hb.comp (contDiff_const_smul _), b.hasCompactSupport.comp_smul (hc n).ne', fun φ => ⟨b.nonneg, b.le_one, ?_⟩⟩, fun φ => ?_⟩
  · refine (norm_gradE_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (hc n).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc₁ n)).trans (hM _)
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖φ‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : ‖φ‖ < (n : ℝ) + 1 := hN.trans_le ((Nat.cast_le.2 hn).trans (by simp))
    have hev : (fun ψ : X → ℝ => b (c n • ψ)) =ᶠ[𝓝 φ] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with ψ hψ
      refine b.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hc n).le]
      exact (inv_mul_le_one₀ (by positivity)).2 (le_of_lt hψ)
    refine ⟨hev.eq_of_nhds, ?_⟩
    ext x
    rw [gradE_apply, hev.fderiv_eq]
    simp

/-- A locally Lipschitz function that is square integrable with its gradient is in the form domain of every finite measure with a density. -/
theorem hasFormGradient_of_locallyLipschitz [IsFiniteMeasure μ] (hμ : μ ≪ volume) {F : (X → ℝ) → ℝ} (hF : LocallyLipschitz F) (hF₂ : MemLp F 2 μ) (hV₂ : MemLp (gradE F) 2 μ) :
    HasFormGradient μ F (gradE F) := by
  obtain ⟨χ, M, hχ, hlim⟩ := exists_cutoff X
  have hl (n : ℕ) : LocallyLipschitz fun φ => χ n φ * F φ := locallyLipschitz_mul ((hχ n).1.of_le (by simp)).locallyLipschitz hF
  refine .of_tendsto (fun n => hasFormGradient_of_compactSupport hμ (hl n) (hχ n).2.1.mul_right) hF₂ hV₂ ?_ ?_
  · refine tendsto_eLpNorm_of_dominated (b := fun φ => ‖F φ‖) (fun n => ((hl n).continuous.sub hF.continuous).aestronglyMeasurable) hF₂.norm (fun n => Eventually.of_forall fun φ => ?_)
      (Eventually.of_forall fun φ => ?_)
    · obtain ⟨h₀, h₁, -⟩ := (hχ n).2.2 φ
      have e : (fun φ => χ n φ * F φ) φ - F φ = (χ n φ - 1) * F φ := by ring
      rw [Pi.sub_apply, e, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [h₀, h₁]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim φ] with n hn
      simp [hn.1]
  · have hdiff := hμ.ae_le (ae_differentiableAt_of_locallyLipschitz hF)
    have e (n : ℕ) (φ : X → ℝ) (hφ : DifferentiableAt ℝ F φ) : gradE (fun φ => χ n φ * F φ) φ - gradE F φ = (χ n φ - 1) • gradE F φ + F φ • gradE (χ n) φ := by
      rw [gradE_mul ((hχ n).1.differentiable (by simp) φ) hφ, sub_smul, one_smul]
      abel
    refine tendsto_eLpNorm_of_dominated (b := fun φ => ‖gradE F φ‖ + M * ‖F φ‖) (fun n => ((gradE_measurable _).sub (gradE_measurable _)).aestronglyMeasurable)
      (hV₂.norm.add (hF₂.norm.const_mul M)) (fun n => ?_) ?_
    · filter_upwards [hdiff] with φ hφ
      obtain ⟨h₀, h₁, h₂⟩ := (hχ n).2.2 φ
      rw [Pi.sub_apply, e n φ hφ]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith only [h₀, h₁]
      · rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    · filter_upwards [hdiff] with φ hφ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim φ] with n hn
      rw [Pi.sub_apply, e n φ hφ, hn.1, hn.2]
      simp

omit [DecidableEq X] in
theorem gibbsMeasure_ac (U : (X → ℝ) → ℝ) : gibbsMeasure U ≪ volume := withDensity_absolutelyContinuous _ _

end FormDomain

/-- Locally Lipschitz functions that are square integrable with their gradients are in the form domain. -/
theorem lipschitzInFormDomain : LipschitzInFormDomain.Stmt := by
  intro X _ _ U _ _ F hF hF₂ hV₂
  obtain ⟨h₁, h₂, h₃⟩ := FormDomain.hasFormGradient_of_locallyLipschitz (FormDomain.gibbsMeasure_ac U) hF hF₂ hV₂
  refine ⟨h₂.toLp _, h₃, ?_⟩
  filter_upwards [h₂.coeFn_toLp] with φ hφ
  rw [hφ]
  rfl

end Phi44Eps.Proofs
