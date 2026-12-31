module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The form domain in terms of functions

`InFormDomain μ f V` (`paper/phi44eps.tex`, line 5814) is a statement about two classes in `L²(μ)`. Here it is read for functions: `HasFormGradient μ f V` says that `f` and `V` are square integrable
and that their classes are in the form domain. Such a pair is a limit in `L²(μ)` of the pairs `(F, ∂F)`, `F` a test function (`HasFormGradient.exists_seq`), and the set of the pairs is closed
(`HasFormGradient.of_tendsto`). A smooth function which is bounded with its gradient is in the form domain of every finite measure (`hasFormGradient_of_bounded`); this is shown with cut-off functions.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Matrix ENNReal Topology

namespace Phi44Eps.Proofs.GaussianParts

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

/-- The gradient `∂F` with values in the Euclidean space. -/
@[expose] noncomputable def gradE (F : (X → ℝ) → ℝ) (φ : X → ℝ) : EuclideanSpace ℝ X := WithLp.toLp 2 (spinGradient F φ)

omit [Fintype X] in
theorem gradE_apply (F : (X → ℝ) → ℝ) (φ : X → ℝ) (x : X) : (gradE F φ).ofLp x = fderiv ℝ F φ (Pi.single x 1) := rfl

theorem gradE_continuous {F : (X → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (gradE F) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The functions `f` and `V` are square integrable, and `V` is the gradient of `f` in the form domain. -/
@[expose] def HasFormGradient (μ : Measure (X → ℝ)) (f : (X → ℝ) → ℝ) (V : (X → ℝ) → EuclideanSpace ℝ X) : Prop :=
  ∃ (hf : MemLp f 2 μ) (hV : MemLp V 2 μ), InFormDomain μ (hf.toLp f) (hV.toLp V)

theorem hasFormGradient_coe {f : Lp ℝ 2 μ} {V : Lp (EuclideanSpace ℝ X) 2 μ} (h : InFormDomain μ f V) : HasFormGradient μ f V :=
  ⟨Lp.memLp f, Lp.memLp V, by simpa only [Lp.toLp_coeFn] using h⟩

/-- The form domain is closed. -/
theorem HasFormGradient.of_tendsto {f : ℕ → (X → ℝ) → ℝ} {V : ℕ → (X → ℝ) → EuclideanSpace ℝ X} {g : (X → ℝ) → ℝ} {W : (X → ℝ) → EuclideanSpace ℝ X}
    (h : ∀ n, HasFormGradient μ (f n) (V n)) (hg : MemLp g 2 μ) (hW : MemLp W 2 μ) (hf : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0))
    (hV : Tendsto (fun n => eLpNorm (V n - W) 2 μ) atTop (𝓝 0)) : HasFormGradient μ g W := by
  choose h₁ h₂ h₃ using h
  refine ⟨hg, hW, ?_⟩
  have t₁ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f h₁ g hg).2 hf
  have t₂ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V h₂ W hW).2 hV
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (t₁.prodMk_nhds t₂)) (Eventually.of_forall h₃)

private theorem testGraph_eq (p : GraphSpace μ) : p ∈ testGraph (1 : Matrix X X ℝ) μ 1 ↔
    ∃ F : SpinTestFunction X, (p.fst : (X → ℝ) → ℝ) =ᵐ[μ] F.1 ∧ (p.snd : (X → ℝ) → EuclideanSpace ℝ X) =ᵐ[μ] gradE F.1 := by
  simp only [testGraph, Real.sqrt_one, inv_one, one_smul, Matrix.one_mulVec]
  rfl

private theorem gradE_add {F G : (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) : gradE (F + G) = gradE F + gradE G := by
  ext φ x
  simp only [gradE_apply, Pi.add_apply, PiLp.add_apply, fderiv_add (hF φ) (hG φ), add_apply]

private theorem gradE_smul {F : (X → ℝ) → ℝ} (c : ℝ) (hF : Differentiable ℝ F) : gradE (c • F) = c • gradE F := by
  ext φ x
  simp only [gradE_apply, Pi.smul_apply, PiLp.smul_apply, fderiv_const_smul (hF φ), smul_apply]

private def testSubmodule (μ : Measure (X → ℝ)) : Submodule ℝ (GraphSpace μ) where
  carrier := testGraph (1 : Matrix X X ℝ) μ 1
  zero_mem' := by
    refine (testGraph_eq _).2 ⟨0, Lp.coeFn_zero _ _ _, (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun φ => ?_)⟩
    change (0 : EuclideanSpace ℝ X) = gradE (fun _ => (0 : ℝ)) φ
    ext x
    simp [gradE_apply]
  add_mem' := by
    intro p q hp hq
    obtain ⟨F, hF₁, hF₂⟩ := (testGraph_eq _).1 hp
    obtain ⟨G, hG₁, hG₂⟩ := (testGraph_eq _).1 hq
    refine (testGraph_eq _).2 ⟨⟨F.1 + G.1, ContDiff.add F.2.1 G.2.1, HasCompactSupport.add F.2.2 G.2.2⟩, (Lp.coeFn_add _ _).trans (hF₁.add hG₁), ?_⟩
    rw [gradE_add (F.2.1.differentiable (by simp)) (G.2.1.differentiable (by simp))]
    exact (Lp.coeFn_add _ _).trans (hF₂.add hG₂)
  smul_mem' := by
    intro c p hp
    obtain ⟨F, hF₁, hF₂⟩ := (testGraph_eq _).1 hp
    refine (testGraph_eq _).2 ⟨⟨c • F.1, ContDiff.const_smul c F.2.1, F.2.2.smul_left (f := fun _ => c)⟩, (Lp.coeFn_smul _ _).trans (hF₁.const_smul c), ?_⟩
    rw [gradE_smul c (F.2.1.differentiable (by simp))]
    exact (Lp.coeFn_smul _ _).trans (hF₂.const_smul c)

/-- A pair in the form domain is a limit in `L²` of test functions with their gradients. -/
theorem HasFormGradient.exists_seq {f : (X → ℝ) → ℝ} {V : (X → ℝ) → EuclideanSpace ℝ X} (h : HasFormGradient μ f V) :
    ∃ F : ℕ → SpinTestFunction X, Tendsto (fun n => eLpNorm ((F n).1 - f) 2 μ) atTop (𝓝 0) ∧ Tendsto (fun n => eLpNorm (gradE (F n).1 - V) 2 μ) atTop (𝓝 0) := by
  obtain ⟨hf, hV, h⟩ := h
  have hs : Submodule.span ℝ (testGraph (1 : Matrix X X ℝ) μ 1) = testSubmodule μ := Submodule.span_eq (testSubmodule μ)
  rw [InFormDomain, formGraph, hs, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at h
  obtain ⟨p, hp, hlim⟩ := h
  choose F hF₁ hF₂ using fun n => (testGraph_eq _).1 (hp n)
  refine ⟨F, ?_, ?_⟩
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm _ f hf).1 (((WithLp.continuous_fst 2 _ _).tendsto _).comp hlim)).congr fun n => ?_
    exact eLpNorm_congr_ae ((hF₁ n).sub EventuallyEq.rfl)
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm _ V hV).1 (((WithLp.continuous_snd 2 _ _).tendsto _).comp hlim)).congr fun n => ?_
    exact eLpNorm_congr_ae ((hF₂ n).sub EventuallyEq.rfl)

/-- A test function is in the form domain of a finite measure, with its gradient. -/
theorem hasFormGradient_testFunction [IsFiniteMeasure μ] (F : SpinTestFunction X) : HasFormGradient μ F.1 (gradE F.1) := by
  have hc : HasCompactSupport (gradE F.1) := by
    refine F.2.2.mono' fun φ hφ => ?_
    by_contra hn
    refine hφ ?_
    ext x
    simp [gradE_apply, fderiv_of_notMem_tsupport ℝ hn]
  have h₁ : MemLp F.1 2 μ := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  have h₂ : MemLp (gradE F.1) 2 μ := (gradE_continuous (F.2.1.of_le (by simp))).memLp_of_hasCompactSupport hc
  exact ⟨h₁, h₂, Submodule.le_topologicalClosure _ (Submodule.subset_span ((testGraph_eq _).2 ⟨F, h₁.coeFn_toLp, h₂.coeFn_toLp⟩))⟩

/-- Dominated convergence in `L²`. -/
theorem tendsto_eLpNorm_of_dominated {α E : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] {G : ℕ → α → E} {b : α → ℝ} (hG : ∀ n, AEStronglyMeasurable (G n) ν)
    (hb : MemLp b 2 ν) (hle : ∀ n, ∀ᵐ a ∂ν, ‖G n a‖ ≤ b a) (hlim : ∀ᵐ a ∂ν, Tendsto (fun n => G n a) atTop (𝓝 0)) : Tendsto (fun n => eLpNorm (G n) 2 ν) atTop (𝓝 0) := by
  have key : Tendsto (fun n => ∫⁻ a, ‖G n a‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := ν)]
    refine tendsto_lintegral_of_dominated_convergence' (fun a => ‖b a‖ₑ ^ (2 : ℝ)) (fun n => (hG n).enorm.pow_const _) (fun n => ?_) ?_ ?_
    · filter_upwards [hle n] with a ha
      gcongr
      exact enorm_le_iff_norm_le.2 (ha.trans (le_abs_self _))
    · simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hb).ne
    · filter_upwards [hlim] with a ha
      have h := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp ha.enorm
      simpa [Function.comp_def] using h
  have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp key
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hG n)]
  simp

/-! ### Cut-off functions -/

private theorem gradE_mul {F G : (X → ℝ) → ℝ} {φ : X → ℝ} (hF : DifferentiableAt ℝ F φ) (hG : DifferentiableAt ℝ G φ) : gradE (F * G) φ = F φ • gradE G φ + G φ • gradE F φ := by
  ext x
  simp only [gradE_apply, PiLp.add_apply, PiLp.smul_apply, fderiv_mul hF hG, _root_.add_apply, _root_.smul_apply]

private theorem gradE_comp_smul {F : (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (c : ℝ) (φ : X → ℝ) : gradE (fun φ => F (c • φ)) φ = c • gradE F (c • φ) := by
  ext x
  have h : HasFDerivAt (fun φ : X → ℝ => F (c • φ)) ((fderiv ℝ F (c • φ)).comp (c • ContinuousLinearMap.id ℝ (X → ℝ))) φ :=
    (hF (c • φ)).hasFDerivAt.comp φ ((hasFDerivAt_id φ).const_smul c)
  simp only [gradE_apply, PiLp.smul_apply, h.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]

omit [Fintype X] in
/-- The gradient of a test function has compact support. -/
theorem gradE_hasCompactSupport {F : (X → ℝ) → ℝ} (hF : HasCompactSupport F) : HasCompactSupport (gradE F) := by
  refine hF.mono' fun φ hφ => ?_
  by_contra hn
  refine hφ ?_
  ext x
  simp [gradE_apply, fderiv_of_notMem_tsupport ℝ hn]

/-- A smooth function which is bounded with its gradient is in the form domain of every finite measure. -/
theorem hasFormGradient_of_bounded [IsFiniteMeasure μ] {F : (X → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) {C : ℝ} (h₀ : ∀ φ, |F φ| ≤ C) (h₁ : ∀ φ, ‖gradE F φ‖ ≤ C) : HasFormGradient μ F (gradE F) := by
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by simp)
  have hC : 0 ≤ C := (abs_nonneg _).trans (h₀ 0)
  let χ : ContDiffBump (0 : X → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hχ₁ : Continuous (gradE χ) := gradE_continuous (hχ.of_le (by simp))
  obtain ⟨M, hM⟩ := hχ₁.bounded_above_of_compact_support (gradE_hasCompactSupport χ.hasCompactSupport)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc₀ (n : ℕ) : 0 < c n := Nat.one_div_pos_of_nat
  have hc₁ (n : ℕ) : c n ≤ 1 := by
    simp only [c]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcφ (φ : X → ℝ) : Tendsto (fun n => c n • φ) atTop (𝓝 0) := by simpa using hc.smul_const φ
  have hχn (n : ℕ) : ContDiff ℝ ∞ fun φ : X → ℝ => χ (c n • φ) := hχ.comp (contDiff_const_smul (c n))
  let G : ℕ → SpinTestFunction X := fun n => ⟨(fun φ => χ (c n • φ)) * F, (hχn n).mul hF, (χ.hasCompactSupport.comp_smul (hc₀ n).ne').mul_right⟩
  have hχ₀ : Tendsto χ (𝓝 0) (𝓝 1) := by
    have h := χ.continuous.tendsto 0
    rwa [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] at h
  have hχb (φ : X → ℝ) : |χ φ - 1| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg (x := φ)], by linarith [χ.le_one (x := φ)]⟩
  have e₀ (n : ℕ) (φ : X → ℝ) : ((G n).1 - F) φ = (χ (c n • φ) - 1) * F φ := by
    simp only [G, Pi.sub_apply, Pi.mul_apply]
    ring
  have e₁ (n : ℕ) (φ : X → ℝ) : (gradE (G n).1 - gradE F) φ = (χ (c n • φ) - 1) • gradE F φ + F φ • c n • gradE χ (c n • φ) := by
    simp only [G, Pi.sub_apply]
    rw [gradE_mul ((hχn n).differentiable (by simp) φ) (hF₁.differentiable one_ne_zero φ), gradE_comp_smul hχd, sub_smul, one_smul]
    abel
  refine HasFormGradient.of_tendsto (fun n => hasFormGradient_testFunction (G n)) (MemLp.of_bound hF.continuous.aestronglyMeasurable C (Eventually.of_forall h₀))
    (MemLp.of_bound (gradE_continuous hF₁).aestronglyMeasurable C (Eventually.of_forall h₁)) ?_ ?_
  · refine tendsto_eLpNorm_of_dominated (b := fun _ => C) (fun n => ((G n).2.1.continuous.sub hF.continuous).aestronglyMeasurable) (memLp_const _) (fun n => Eventually.of_forall fun φ => ?_)
      (Eventually.of_forall fun φ => ?_)
    · rw [e₀, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχb _)).trans (h₀ φ)
    · simp only [e₀]
      simpa using ((hχ₀.comp (hcφ φ)).sub_const 1).mul_const (F φ)
  · refine tendsto_eLpNorm_of_dominated (b := fun _ => C + C * M) (fun n => ((gradE_continuous ((G n).2.1.of_le (by simp))).sub (gradE_continuous hF₁)).aestronglyMeasurable) (memLp_const _)
      (fun n => Eventually.of_forall fun φ => ?_) (Eventually.of_forall fun φ => ?_)
    · rw [e₁]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans (h₁ φ)
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hc₀ n).le]
        exact mul_le_mul (h₀ φ) ((mul_le_of_le_one_left (norm_nonneg _) (hc₁ n)).trans (hM _)) (mul_nonneg (hc₀ n).le (norm_nonneg _)) hC
    · simp only [e₁]
      have t₁ := ((hχ₀.comp (hcφ φ)).sub_const 1).smul_const (gradE F φ)
      have t₂ := (hc.smul ((hχ₁.tendsto 0).comp (hcφ φ))).const_smul (F φ)
      simpa using t₁.add t₂

end Phi44Eps.Proofs.GaussianParts
