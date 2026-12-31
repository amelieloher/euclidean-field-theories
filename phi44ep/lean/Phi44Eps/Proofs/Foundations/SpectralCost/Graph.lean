module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
public import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Semigroup.Main

/-!
# The closed graph of `B ∂` and the gradient of the resolvent

The pairs `(w, W)` of the closed graph `formGraph B μ 1` of `B ∂` (paper, lines 5814–5836). Multiplication by a matrix maps the closed graphs for different mobilities and rates to each other. The map
`flux B μ κ`, `h ↦ B ∂ κ(κ − 𝓛)⁻¹ h`, is bounded from `L²` to `L²`, and `κ ⟨h − R_κ h, w⟩ = ⟨flux h, W⟩` for all pairs of the graph.
The resolvent preserves the mean, and the constants have the gradient zero.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs.SpectralCost

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Multiplication of a field of vectors by a matrix. -/
@[expose] noncomputable def matMul (μ : Measure (X → ℝ)) (B : Matrix X X ℝ) : Lp (EuclideanSpace ℝ X) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ X) 2 μ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) B).compLpL 2 μ

variable {μ : Measure (X → ℝ)}

theorem coeFn_matMul (B : Matrix X X ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : ∀ᵐ φ ∂μ, matMul μ B V φ = WithLp.toLp 2 (B *ᵥ (V φ).ofLp) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (Matrix.toEuclideanCLM (𝕜 := ℝ) B) V] with φ h
  rw [matMul, h]
  rfl

theorem matMul_mul (A B : Matrix X X ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : matMul μ A (matMul μ B V) = matMul μ (A * B) V := by
  refine Lp.ext ?_
  filter_upwards [coeFn_matMul A (matMul μ B V), coeFn_matMul B V, coeFn_matMul (A * B) V] with φ h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← Matrix.mulVec_mulVec]

theorem matMul_one (V : Lp (EuclideanSpace ℝ X) 2 μ) : matMul μ 1 V = V := by
  refine Lp.ext ?_
  filter_upwards [coeFn_matMul 1 V] with φ h₁
  rw [h₁, Matrix.one_mulVec]

theorem matMul_smul (c : ℝ) (B : Matrix X X ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : matMul μ (c • B) V = c • matMul μ B V := by
  refine Lp.ext ?_
  filter_upwards [coeFn_matMul (c • B) V, coeFn_matMul B V, Lp.coeFn_smul c (matMul μ B V)] with φ h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, Matrix.smul_mulVec, WithLp.toLp_smul]

/-- A matrix maps closed graphs to closed graphs. -/
theorem matMul_mem {A B M : Matrix X X ℝ} {κ l : ℝ} (h : M * ((√κ)⁻¹ • A) = (√l)⁻¹ • B) {w : Lp ℝ 2 μ} {W : Lp (EuclideanSpace ℝ X) 2 μ} (hw : WithLp.toLp 2 (w, W) ∈ formGraph A μ κ) :
    WithLp.toLp 2 (w, matMul μ M W) ∈ formGraph B μ l := by
  let T : GraphSpace μ →L[ℝ] GraphSpace μ := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).prod ((matMul μ M).comp (WithLp.sndL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ))))
  have h₀ : formGraph A μ κ ≤ (formGraph B μ l).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    rintro q ⟨F, h₁, h₂⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, h₁, ?_⟩)
    change (matMul μ M q.snd : (X → ℝ) → EuclideanSpace ℝ X) =ᵐ[μ] _
    filter_upwards [coeFn_matMul M q.snd, h₂] with φ h₃ h₄
    rw [h₃, h₄, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← h, Matrix.mulVec_mulVec]
  exact h₀ hw

/-- The gradient in the form domain and the closed graph of `B ∂`. -/
theorem mem_of_inFormDomain (B : Matrix X X ℝ) {f : Lp ℝ 2 μ} {V : Lp (EuclideanSpace ℝ X) 2 μ} (h : InFormDomain μ f V) : WithLp.toLp 2 (f, matMul μ B V) ∈ formGraph B μ 1 :=
  matMul_mem (by simp) h

theorem matMul_inv {B : Matrix X X ℝ} (hB : IsUnit B.det) (W : Lp (EuclideanSpace ℝ X) 2 μ) : matMul μ B (matMul μ B⁻¹ W) = W := by
  rw [matMul_mul, Matrix.mul_nonsing_inv _ hB, matMul_one]

theorem inFormDomain_of_mem {B : Matrix X X ℝ} (hB : IsUnit B.det) {f : Lp ℝ 2 μ} {W : Lp (EuclideanSpace ℝ X) 2 μ} (h : WithLp.toLp 2 (f, W) ∈ formGraph B μ 1) :
    InFormDomain μ f (matMul μ B⁻¹ W) :=
  matMul_mem (by simp [Matrix.nonsing_inv_mul _ hB]) h

/-! ### The flux -/

/-- The map `h ↦ B ∂ κ(κ − 𝓛)⁻¹ h` from `L²` to `L²`. -/
@[expose] noncomputable def flux (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp (EuclideanSpace ℝ X) 2 μ :=
  √κ • (WithLp.sndL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).comp ((formGraph B μ κ).starProjection.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ))))

open Phi44Eps.Proofs.Semigroup (resolventCLM)

variable (B : Matrix X X ℝ) {κ : ℝ}

theorem flux_mem (hκ : 0 < κ) (h : Lp ℝ 2 μ) : WithLp.toLp 2 (resolventCLM B μ κ h, flux B μ κ h) ∈ formGraph B μ 1 := by
  have hq : (formGraph B μ κ).starProjection (WithLp.toLp 2 (h, 0)) ∈ formGraph B μ κ := Submodule.starProjection_apply_mem _ _
  have h₁ := matMul_mem (B := B) (M := √κ • (1 : Matrix X X ℝ)) (l := 1)
    (by rw [smul_mul_smul_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 hκ).ne', one_mul, Real.sqrt_one, inv_one]) hq
  rwa [matMul_smul, matMul_one] at h₁

/-- The weak equation of the resolvent (paper, line 6163). -/
theorem flux_inner (h : Lp ℝ 2 μ) {w : Lp ℝ 2 μ} {W : Lp (EuclideanSpace ℝ X) 2 μ} (hw : WithLp.toLp 2 (w, W) ∈ formGraph B μ 1) :
    ⟪flux B μ κ h, W⟫_ℝ = κ * ⟪h - resolventCLM B μ κ h, w⟫_ℝ := by
  let q := (formGraph B μ κ).starProjection (WithLp.toLp 2 (h, 0))
  have h₁ := matMul_mem (B := B) (M := (√κ)⁻¹ • (1 : Matrix X X ℝ)) (l := κ) (by simp) hw
  rw [matMul_smul, matMul_one] at h₁
  have h₂ := Submodule.starProjection_inner_eq_zero (K := formGraph B μ κ) (WithLp.toLp 2 (h, 0)) _ h₁
  rw [WithLp.prod_inner_apply] at h₂
  change ⟪h - q.fst, w⟫_ℝ + ⟪0 - q.snd, (√κ)⁻¹ • W⟫_ℝ = 0 at h₂
  rw [zero_sub, inner_neg_left, inner_smul_right] at h₂
  change ⟪√κ • q.snd, W⟫_ℝ = κ * ⟪h - q.fst, w⟫_ℝ
  rw [real_inner_smul_left, eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h₂), ← mul_assoc]
  congr 1
  rw [← div_eq_mul_inv, Real.div_sqrt]

/-- The resolvent does not increase the energy. -/
theorem norm_flux_le (hκ : 0 < κ) {w : Lp ℝ 2 μ} {W : Lp (EuclideanSpace ℝ X) 2 μ} (hw : WithLp.toLp 2 (w, W) ∈ formGraph B μ 1) : ‖flux B μ κ w‖ ≤ ‖W‖ := by
  have h₁ := flux_inner B (κ := κ) w hw
  have h₂ := flux_inner B (κ := κ) w (flux_mem B hκ w)
  have h₃ : 0 ≤ κ * ⟪w - resolventCLM B μ κ w, w - resolventCLM B μ κ w⟫_ℝ := mul_nonneg hκ.le real_inner_self_nonneg
  rw [inner_sub_right, mul_sub, ← h₁, ← h₂, real_inner_self_eq_norm_sq] at h₃
  have h₄ := real_inner_le_norm (flux B μ κ w) W
  by_contra hn
  rw [not_le] at hn
  have h₅ := mul_lt_mul_of_pos_left hn ((norm_nonneg W).trans_lt hn)
  linarith only [h₃, h₄, h₅, pow_two ‖flux B μ κ w‖]

/-! ### Energy, constants and means -/

/-- The inner product of two fields multiplied by `B`. -/
theorem inner_matMul (B : Matrix X X ℝ) (V W : Lp (EuclideanSpace ℝ X) 2 μ) : ⟪matMul μ B V, matMul μ B W⟫_ℝ = ∫ φ, (B *ᵥ (V φ).ofLp) ⬝ᵥ (B *ᵥ (W φ).ofLp) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_matMul B V, coeFn_matMul B W] with φ h₁ h₂
  rw [h₁, h₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem gradientEnergy_eq (B : Matrix X X ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : gradientEnergy B μ V = ‖matMul μ B V‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matMul, gradientEnergy]
  simp only [normSq, dotProduct, pow_two]

/-- The constants are in the closed graph, with the gradient zero. -/
theorem const_mem [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) (B : Matrix X X ℝ) (c : ℝ) : WithLp.toLp 2 (Lp.const 2 μ c, (0 : Lp (EuclideanSpace ℝ X) 2 μ)) ∈ formGraph B μ 1 := by
  have hz : FormDomain.gradE (fun _ : X → ℝ => c) = fun _ => 0 := by
    ext φ x
    simp [FormDomain.gradE_apply]
  obtain ⟨h₁, h₂, h₃⟩ := FormDomain.hasFormGradient_of_locallyLipschitz hμ (LocallyLipschitz.const c) (memLp_const c) (by rw [hz]; exact MemLp.zero')
  have h₄ := mem_of_inFormDomain B h₃
  have e : h₂.toLp _ = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 (h₂.coeFn_toLp.trans (by rw [hz]; rfl))
  rw [e, map_zero] at h₄
  exact h₄

/-- The closed gradient is a function of the first component. -/
theorem eq_zero_of_mem {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U))
    (W : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) (h : WithLp.toLp 2 ((0 : Lp ℝ 2 (gibbsMeasure U)), W) ∈ formGraph B (gibbsMeasure U) 1) : W = 0 := by
  have h₁ : matMul (gibbsMeasure U) B⁻¹ W = 0 := (diffusionSemigroupProperties X B U hB hU _ rfl hP).1 _ (inFormDomain_of_mem hB h)
  rw [← matMul_inv hB W, h₁, map_zero]

omit [Fintype X] [DecidableEq X] in
/-- The inner product with the constant `1` is the mean. -/
theorem inner_one [IsFiniteMeasure μ] (g : Lp ℝ 2 μ) : ⟪g, Lp.const 2 μ (1 : ℝ)⟫_ℝ = ∫ φ, g φ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℝ)] with φ h
  rw [h]
  simp

/-- The resolvent preserves the mean. -/
theorem resolvent_inner_one [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) (B : Matrix X X ℝ) {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) :
    ⟪resolventCLM B μ κ f, Lp.const 2 μ (1 : ℝ)⟫_ℝ = ⟪f, Lp.const 2 μ (1 : ℝ)⟫_ℝ := by
  have h₁ := flux_inner B (κ := κ) f (const_mem hμ B 1)
  rw [inner_zero_right] at h₁
  have h₂ := (mul_eq_zero.1 h₁.symm).resolve_left hκ.ne'
  rw [inner_sub_left] at h₂
  exact (sub_eq_zero.1 h₂).symm

end Phi44Eps.Proofs.SpectralCost
