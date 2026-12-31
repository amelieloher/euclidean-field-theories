module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The gradient of the resolvent as a bounded operator

The pairs `(w, W)` of the closed graph `formGraph B μ 1` of `B ∂` (paper, lines 5814–5836). Multiplication by a matrix maps the closed graphs for different mobilities and rates to each other. The map
`flux B μ κ`, `h ↦ B ∂ κ(κ − 𝓛)⁻¹ h`, is bounded from `L²` to `L²`, and `κ ⟨h − R_κ h, w⟩ = ⟨flux h, W⟩` for all pairs of the graph.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs.ResolventForm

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

/-- The energy of `κ(κ − 𝓛)⁻¹` converges strongly on the graph, as the rate tends to infinity. -/
theorem tendsto_flux [IsFiniteMeasure μ] (h₀ : ∀ W, WithLp.toLp 2 ((0 : Lp ℝ 2 μ), W) ∈ formGraph B μ 1 → W = 0) {w : Lp ℝ 2 μ} {W : Lp (EuclideanSpace ℝ X) 2 μ}
    (hw : WithLp.toLp 2 (w, W) ∈ formGraph B μ 1) : Tendsto (fun l : ℝ => flux B μ l w) atTop (𝓝 W) := by
  have hR := Semigroup.isResolventFamily_resolventCLM (μ := μ) B
  -- the pairs of the resolvent with the rate `1`
  let Q : Lp ℝ 2 μ →L[ℝ] GraphSpace μ := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).symm.toContinuousLinearMap.comp ((resolventCLM B μ 1).prod (flux B μ 1))
  have hQ (h : Lp ℝ 2 μ) : Q h ∈ formGraph B μ 1 := flux_mem B one_pos h
  have hrange (h : Lp ℝ 2 μ) : Tendsto (fun l : ℝ => flux B μ l (resolventCLM B μ 1 h)) atTop (𝓝 (flux B μ 1 h)) := by
    refine (((flux B μ 1).continuous.tendsto h).comp (hR.tendsto_resolvent h)).congr' ((eventually_gt_atTop 0).mono fun l hl => ?_)
    have e : resolventCLM B μ 1 (resolventCLM B μ l h) = resolventCLM B μ l (resolventCLM B μ 1 h) := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L h) (hR.commute one_pos hl).eq
    have h₁ := Submodule.sub_mem _ (flux_mem B one_pos (resolventCLM B μ l h)) (flux_mem B hl (resolventCLM B μ 1 h))
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, e, sub_self] at h₁
    exact sub_eq_zero.1 (h₀ _ h₁)
  -- they are dense in the graph
  have hdense : WithLp.toLp 2 (w, W) ∈ closure (Set.range Q) := by
    have hle : Q.range.topologicalClosure ≤ formGraph B μ 1 := Submodule.topologicalClosure_minimal _ (by rintro _ ⟨h, rfl⟩; exact hQ h) (Submodule.isClosed_topologicalClosure _)
    let K := Q.range.topologicalClosure
    let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let p : GraphSpace μ := WithLp.toLp 2 (w, W)
    let r := p - K.starProjection p
    have hr : r ∈ formGraph B μ 1 := Submodule.sub_mem _ hw (hle (Submodule.starProjection_apply_mem _ _))
    have ho (h : Lp ℝ 2 μ) : ⟪r, Q h⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero (K := K) p _ (Submodule.le_topologicalClosure _ ⟨h, rfl⟩)
    have h₁ : r.fst = 0 := by
      refine ext_inner_left ℝ fun h => ?_
      have h₂ := ho h
      have h₃ := flux_inner B (κ := 1) h (w := r.fst) (W := r.snd) hr
      rw [WithLp.prod_inner_apply] at h₂
      change ⟪r.fst, resolventCLM B μ 1 h⟫_ℝ + ⟪r.snd, flux B μ 1 h⟫_ℝ = 0 at h₂
      rw [real_inner_comm (flux B μ 1 h), h₃, one_mul, inner_sub_left, real_inner_comm r.fst (resolventCLM B μ 1 h)] at h₂
      rw [inner_zero_right]
      linarith only [h₂]
    have h₂ : r.snd = 0 := h₀ _ (by rw [← h₁]; exact hr)
    have h₃ : r = 0 := by
      change WithLp.toLp 2 (r.fst, r.snd) = 0
      rw [h₁, h₂]
      rfl
    have h₄ : p ∈ K := (sub_eq_zero.1 h₃) ▸ Submodule.starProjection_apply_mem K p
    exact h₄
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := Metric.mem_closure_iff.1 hdense (δ / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hrange h) (δ / 3) (by positivity)
  have h₁ : ‖W - flux B μ 1 h‖ < δ / 3 := by
    refine lt_of_le_of_lt ?_ (dist_eq_norm _ (Q h) ▸ hh)
    exact WithLp.norm_snd_le (α := Lp ℝ 2 μ) (WithLp.toLp 2 (w, W) - Q h)
  refine ⟨max N 1, fun l hl => ?_⟩
  have hl₀ : 0 < l := one_pos.trans_le ((le_max_right _ _).trans hl)
  have h₂ : ‖flux B μ l (w - resolventCLM B μ 1 h)‖ ≤ ‖W - flux B μ 1 h‖ := norm_flux_le B hl₀ (Submodule.sub_mem _ hw (flux_mem B one_pos h))
  have h₃ := hN l ((le_max_left _ _).trans hl)
  rw [dist_eq_norm] at h₃ ⊢
  have e : flux B μ l w - W = flux B μ l (w - resolventCLM B μ 1 h) + (flux B μ l (resolventCLM B μ 1 h) - flux B μ 1 h) - (W - flux B μ 1 h) := by
    rw [map_sub]
    abel
  rw [e]
  have h₄ := (norm_sub_le (flux B μ l (w - resolventCLM B μ 1 h) + (flux B μ l (resolventCLM B μ 1 h) - flux B μ 1 h)) (W - flux B μ 1 h)).trans (add_le_add_left (norm_add_le _ _) _)
  linarith only [h₁, h₂, h₃, h₄]

end Phi44Eps.Proofs.ResolventForm
