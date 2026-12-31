module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Proofs.Foundations.Semigroup.Yosida
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The resolvents of the closed gradient form

`diffusionResolvent B μ κ` is defined by a projection on the closed graph of `κ^{-1/2} B ∂` (paper, lines 5814–5831). Here: it is the solution of the weak equation `κ ⟨f − u, w⟩ = ⟨V, W⟩` for all `(w, W)` in
the closed graph of `B ∂`; these maps are symmetric contractions with the resolvent identity and with dense range, for every finite measure `μ`; and the response is `⟨f, f − κ (κ − 𝓛)⁻¹ f⟩`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Matrix ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs.Semigroup

variable {X : Type*} [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (μ : Measure (X → ℝ))

/-! ### The graph -/

private noncomputable def scale (c : ℝ) : GraphSpace μ →L[ℝ] GraphSpace μ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).prod (c • WithLp.sndL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)))

variable {μ}

private theorem scale_mem {κ l : ℝ} (hκ : 0 < κ) {p : GraphSpace μ} (hp : p ∈ formGraph B μ κ) : WithLp.toLp 2 (p.fst, (√κ / √l) • p.snd) ∈ formGraph B μ l := by
  have h : formGraph B μ κ ≤ (formGraph B μ l).comap (scale μ (√κ / √l)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ((Submodule.isClosed_topologicalClosure _).preimage (scale μ (√κ / √l)).continuous)
    rintro q ⟨F, h₁, h₂⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, h₁, ?_⟩)
    change (((√κ / √l) • q.snd : Lp (EuclideanSpace ℝ X) 2 μ) : (X → ℝ) → EuclideanSpace ℝ X) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_smul (√κ / √l) q.snd, h₂] with φ h₃ h₄
    have : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    rw [h₃, Pi.smul_apply, h₄, ← WithLp.toLp_smul, smul_smul]
    congr 2
    field_simp
  exact h hp

/-- The weak equation of the resolvent. -/
private def IsWeakResolvent (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) (f u : Lp ℝ 2 μ) : Prop :=
  ∃ V : Lp (EuclideanSpace ℝ X) 2 μ, WithLp.toLp 2 (u, V) ∈ formGraph B μ 1 ∧ ∀ p ∈ formGraph B μ 1, κ * ⟪f - u, p.fst⟫_ℝ = ⟪V, p.snd⟫_ℝ

private theorem isWeakResolvent_diffusionResolvent {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) : IsWeakResolvent B μ κ f (diffusionResolvent B μ κ f) := by
  let q := (formGraph B μ κ).starProjection (WithLp.toLp 2 (f, 0))
  have hq : q ∈ formGraph B μ κ := Submodule.starProjection_apply_mem _ _
  have hs : 0 < √κ := Real.sqrt_pos.2 hκ
  have hm : WithLp.toLp 2 (q.fst, √κ • q.snd) ∈ formGraph B μ 1 := by simpa using scale_mem (l := 1) B hκ hq
  refine ⟨√κ • q.snd, hm, fun p hp => ?_⟩
  have hw := scale_mem (l := κ) B one_pos hp
  have h := Submodule.starProjection_inner_eq_zero (K := formGraph B μ κ) (WithLp.toLp 2 (f, 0)) _ hw
  rw [WithLp.prod_inner_apply] at h
  change ⟪f - q.fst, p.fst⟫_ℝ + ⟪0 - q.snd, (√1 / √κ) • p.snd⟫_ℝ = 0 at h
  rw [zero_sub, inner_neg_left, inner_smul_right, Real.sqrt_one] at h
  change κ * ⟪f - q.fst, p.fst⟫_ℝ = _
  rw [inner_smul_left, eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)]
  have h₁ : κ = √κ * √κ := (Real.mul_self_sqrt hκ.le).symm
  have h₂ : κ * (1 / √κ * ⟪q.snd, p.snd⟫_ℝ) = √κ * ⟪q.snd, p.snd⟫_ℝ := by
    nth_rewrite 1 [h₁]
    field_simp
  simpa using h₂

private theorem IsWeakResolvent.unique {κ : ℝ} (hκ : 0 < κ) {f u v : Lp ℝ 2 μ} (hu : IsWeakResolvent B μ κ f u) (hv : IsWeakResolvent B μ κ f v) : u = v := by
  obtain ⟨V, hV, h₁⟩ := hu
  obtain ⟨W, hW, h₂⟩ := hv
  have hd : WithLp.toLp 2 (u - v, V - W) ∈ formGraph B μ 1 := Submodule.sub_mem _ hV hW
  have e₁ := h₁ _ hd
  have e₂ := h₂ _ hd
  change κ * ⟪f - u, u - v⟫_ℝ = ⟪V, V - W⟫_ℝ at e₁
  change κ * ⟪f - v, u - v⟫_ℝ = ⟪W, V - W⟫_ℝ at e₂
  have e₃ : κ * ⟪u - v, u - v⟫_ℝ + ⟪V - W, V - W⟫_ℝ = 0 := by
    have a : ⟪u - v, u - v⟫_ℝ = ⟪f - v, u - v⟫_ℝ - ⟪f - u, u - v⟫_ℝ := by rw [← inner_sub_left, sub_sub_sub_cancel_left]
    rw [a, inner_sub_left V W, ← e₁, ← e₂]
    ring
  have a₁ := mul_nonneg hκ.le (real_inner_self_nonneg (x := u - v))
  have a₂ := real_inner_self_nonneg (x := V - W)
  have a₃ : κ * ⟪u - v, u - v⟫_ℝ = 0 := by linarith only [e₃, a₁, a₂]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 ((mul_eq_zero.1 a₃).resolve_left hκ.ne'))

/-! ### The operators -/

/-- The resolvent as a bounded operator. -/
@[expose] noncomputable def resolventCLM (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).comp ((formGraph B μ κ).starProjection.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ))))

theorem resolventCLM_apply (κ : ℝ) (f : Lp ℝ 2 μ) : resolventCLM B μ κ f = diffusionResolvent B μ κ f := rfl

private theorem weak {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) : IsWeakResolvent B μ κ f (resolventCLM B μ κ f) := isWeakResolvent_diffusionResolvent B hκ f

theorem inner_resolventCLM {κ : ℝ} (hκ : 0 < κ) (f h : Lp ℝ 2 μ) : ⟪h, resolventCLM B μ κ f⟫_ℝ = ⟪resolventCLM B μ κ h, f⟫_ℝ := by
  obtain ⟨V, hV, h₁⟩ := weak B hκ f
  obtain ⟨W, hW, h₂⟩ := weak B hκ h
  have e₁ := h₁ _ hW
  have e₂ := h₂ _ hV
  change κ * ⟪f - resolventCLM B μ κ f, resolventCLM B μ κ h⟫_ℝ = ⟪V, W⟫_ℝ at e₁
  change κ * ⟪h - resolventCLM B μ κ h, resolventCLM B μ κ f⟫_ℝ = ⟪W, V⟫_ℝ at e₂
  rw [real_inner_comm V W, ← e₁] at e₂
  have e₃ := mul_left_cancel₀ hκ.ne' e₂
  rw [inner_sub_left, inner_sub_left, real_inner_comm (resolventCLM B μ κ f) (resolventCLM B μ κ h)] at e₃
  rw [real_inner_comm f]
  linarith only [e₃]

private theorem norm_resolventCLM_le {κ : ℝ} (hκ : 0 < κ) : ‖resolventCLM B μ κ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  obtain ⟨V, hV, h⟩ := weak B hκ f
  have e := h _ hV
  change κ * ⟪f - resolventCLM B μ κ f, resolventCLM B μ κ f⟫_ℝ = ⟪V, V⟫_ℝ at e
  have h₁ : 0 ≤ ⟪f - resolventCLM B μ κ f, resolventCLM B μ κ f⟫_ℝ := nonneg_of_mul_nonneg_right (e ▸ real_inner_self_nonneg) hκ
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h₁
  have h₂ := real_inner_le_norm f (resolventCLM B μ κ f)
  rw [one_mul]
  by_contra hn
  rw [not_le] at hn
  have h₃ := mul_lt_mul_of_pos_right hn ((norm_nonneg f).trans_lt hn)
  linarith only [h₁, h₂, h₃, pow_two ‖resolventCLM B μ κ f‖]

private theorem resolventCLM_identity {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    l • resolventCLM B μ κ - κ • resolventCLM B μ l = (l - κ) • (resolventCLM B μ κ * resolventCLM B μ l) := by
  ext1 f
  let g := resolventCLM B μ l f
  have h : IsWeakResolvent B μ κ (l • (f - g) + κ • g) (κ • g) := by
    obtain ⟨V, hV, h⟩ := weak B hl f
    refine ⟨κ • V, Submodule.smul_mem _ κ hV, fun p hp => ?_⟩
    rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left, ← h p hp]
  have e : κ • g = resolventCLM B μ κ (l • (f - g) + κ • g) := h.unique B hκ (weak B hκ _)
  simp only [map_add, map_smul, map_sub] at e
  change l • resolventCLM B μ κ f - κ • g = (l - κ) • resolventCLM B μ κ g
  rw [e, sub_smul, smul_sub]
  abel

/-! ### Test functions -/

omit [DecidableEq X] in
private theorem memLp_comp [IsFiniteMeasure μ] [DecidableEq X] (F : SpinTestFunction X) (c : ℝ) : MemLp (fun φ => (WithLp.toLp 2 (c • (B *ᵥ spinGradient F.1 φ)) : EuclideanSpace ℝ X)) 2 μ := by
  have hg : Continuous (spinGradient F.1) :=
    continuous_pi fun x => ((F.2.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : HasCompactSupport (spinGradient F.1) := by
    refine F.2.2.mono' fun φ hφ => ?_
    by_contra hn
    refine hφ ?_
    ext x
    simp [spinGradient, fderiv_of_notMem_tsupport ℝ hn]
  refine Continuous.memLp_of_hasCompactSupport ((PiLp.continuous_toLp 2 _).comp ((Continuous.matrix_mulVec continuous_const hg).const_smul c)) ?_
  exact hc.comp_left (g := fun v => (WithLp.toLp 2 (c • (B *ᵥ v)) : EuclideanSpace ℝ X)) (by simp)

omit [DecidableEq X] in
private theorem memLp_test [IsFiniteMeasure μ] (F : SpinTestFunction X) : MemLp F.1 2 μ := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2

private noncomputable def testPair [IsFiniteMeasure μ] (κ : ℝ) (F : SpinTestFunction X) : GraphSpace μ :=
  WithLp.toLp 2 ((memLp_test F).toLp F.1, (memLp_comp B F (√κ)⁻¹).toLp _)

private theorem testPair_mem [IsFiniteMeasure μ] (κ : ℝ) (F : SpinTestFunction X) : testPair B κ F ∈ testGraph B μ κ :=
  ⟨F, (memLp_test F).coeFn_toLp, (memLp_comp B F (√κ)⁻¹).coeFn_toLp⟩

omit [DecidableEq X] in
/-- A class that is orthogonal to the test functions vanishes. -/
private theorem eq_zero_of_test [IsFiniteMeasure μ] (g : Lp ℝ 2 μ) (h : ∀ F : SpinTestFunction X, ⟪g, (memLp_test F).toLp F.1⟫_ℝ = 0) : g = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.2 (ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp g).integrable one_le_two).locallyIntegrable fun F h₁ h₂ => ?_)
  rw [← h ⟨F, h₁, h₂⟩, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_test (μ := μ) ⟨F, h₁, h₂⟩).coeFn_toLp] with φ hφ
  rw [hφ]
  rfl

private theorem eq_zero_of_resolventCLM [IsFiniteMeasure μ] {κ : ℝ} (hκ : 0 < κ) {g : Lp ℝ 2 μ} (h : resolventCLM B μ κ g = 0) : g = 0 := by
  obtain ⟨V, hV, h₁⟩ := weak B hκ g
  rw [h] at hV h₁
  simp only [sub_zero] at h₁
  have hz : V = 0 := by
    have e := h₁ _ hV
    change κ * ⟪g, 0⟫_ℝ = ⟪V, V⟫_ℝ at e
    rw [inner_zero_right, mul_zero] at e
    exact inner_self_eq_zero.1 e.symm
  refine eq_zero_of_test g fun F => ?_
  have e := h₁ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (testPair_mem B 1 F)))
  rw [hz, inner_zero_left] at e
  exact (mul_eq_zero.1 e).resolve_left hκ.ne'

/-- The resolvents of the closed form are a resolvent family. -/
theorem isResolventFamily_resolventCLM [IsFiniteMeasure μ] : IsResolventFamily (resolventCLM B μ) where
  norm_le _ hκ := norm_resolventCLM_le B hκ
  identity _ _ hκ hl := resolventCLM_identity B hκ hl
  dense := by
    let T := resolventCLM B μ 1 * resolventCLM B μ 1
    have h : T.range.topologicalClosure = ⊤ := by
      refine (Submodule.topologicalClosure_eq_top_iff).2 ((Submodule.eq_bot_iff _).2 fun g hg => ?_)
      refine eq_zero_of_resolventCLM B one_pos (eq_zero_of_resolventCLM B one_pos (ext_inner_left ℝ fun y => ?_))
      rw [inner_resolventCLM B one_pos, inner_resolventCLM B one_pos, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).1 hg _ ⟨y, rfl⟩
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

/-! ### The response -/

omit [DecidableEq X] in
private theorem spinGradient_add [DecidableEq X] {F G : (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (φ : X → ℝ) : spinGradient (F + G) φ = spinGradient F φ + spinGradient G φ := by
  ext x
  simp only [spinGradient, Pi.add_apply, fderiv_add (hF φ) (hG φ), add_apply]

omit [DecidableEq X] in
private theorem spinGradient_smul [DecidableEq X] {F : (X → ℝ) → ℝ} (c : ℝ) (hF : Differentiable ℝ F) (φ : X → ℝ) : spinGradient (c • F) φ = c • spinGradient F φ := by
  ext x
  simp only [spinGradient, Pi.smul_apply, fderiv_const_smul (hF φ), smul_apply]

private def testSubmodule (μ : Measure (X → ℝ)) (κ : ℝ) : Submodule ℝ (GraphSpace μ) where
  carrier := testGraph B μ κ
  zero_mem' := by
    refine ⟨0, Lp.coeFn_zero _ _ _, (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun φ => ?_)⟩
    have : spinGradient (0 : SpinTestFunction X).1 φ = 0 := by
      ext x
      change fderiv ℝ (fun _ => (0 : ℝ)) φ (Pi.single x 1) = 0
      simp
    simp [this]
  add_mem' := by
    rintro p q ⟨F, hF₁, hF₂⟩ ⟨G, hG₁, hG₂⟩
    refine ⟨⟨F.1 + G.1, ContDiff.add F.2.1 G.2.1, HasCompactSupport.add F.2.2 G.2.2⟩, (Lp.coeFn_add _ _).trans (hF₁.add hG₁), (Lp.coeFn_add _ _).trans ((hF₂.add hG₂).trans (Eventually.of_forall fun φ => ?_))⟩
    simp only [spinGradient_add (F.2.1.differentiable (by simp)) (G.2.1.differentiable (by simp)), Matrix.mulVec_add, smul_add, WithLp.toLp_add, Pi.add_apply]
  smul_mem' := by
    rintro c p ⟨F, hF₁, hF₂⟩
    refine ⟨⟨c • F.1, ContDiff.const_smul c F.2.1, F.2.2.smul_left (f := fun _ => c)⟩, (Lp.coeFn_smul _ _).trans (hF₁.const_smul c), (Lp.coeFn_smul _ _).trans ((hF₂.const_smul c).trans (Eventually.of_forall fun φ => ?_))⟩
    simp only [spinGradient_smul c (F.2.1.differentiable (by simp)), Matrix.mulVec_smul, WithLp.toLp_smul, smul_comm c (√κ)⁻¹, Pi.smul_apply]

omit [Fintype X] [DecidableEq X] in
private theorem norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) : ‖g‖ ^ 2 = ∫ φ, ‖g φ‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The functional of the response is a squared distance in the space of the graph. -/
private theorem functional_eq {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) (F : SpinTestFunction X) {p : GraphSpace μ} (h₁ : (p.fst : (X → ℝ) → ℝ) =ᵐ[μ] F.1)
    (h₂ : (p.snd : (X → ℝ) → EuclideanSpace ℝ X) =ᵐ[μ] fun φ => WithLp.toLp 2 ((√κ)⁻¹ • (B *ᵥ spinGradient F.1 φ))) :
    (∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * dirichletEnergy B μ F.1 = ‖WithLp.toLp 2 (f, 0) - p‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ = ‖f - p.fst‖ ^ 2 + ‖0 - p.snd‖ ^ 2
  rw [zero_sub, norm_neg, norm_sq_eq_integral, norm_sq_eq_integral, dirichletEnergy, ← integral_const_mul]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f p.fst, h₁] with φ h₃ h₄
    rw [h₃, Pi.sub_apply, h₄, Real.norm_eq_abs, sq_abs]
  · refine integral_congr_ae ?_
    filter_upwards [h₂] with φ h₃
    rw [h₃, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hκ.le]

/-- The response is `⟨f, f − κ (κ − 𝓛)⁻¹ f⟩` (paper, lines 5820, 5831). -/
theorem diffusionResponse_eq [IsFiniteMeasure μ] {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) : diffusionResponse B μ κ f = ⟪f, f - diffusionResolvent B μ κ f⟫_ℝ := by
  let z : GraphSpace μ := WithLp.toLp 2 (f, 0)
  let q := (formGraph B μ κ).starProjection z
  have hq : q ∈ formGraph B μ κ := Submodule.starProjection_apply_mem _ _
  have ho (w : GraphSpace μ) (hw : w ∈ formGraph B μ κ) : ⟪z - q, w⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero _ _ hw
  have hval : ‖z - q‖ ^ 2 = ⟪f, f - diffusionResolvent B μ κ f⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, ho q hq, sub_zero, WithLp.prod_inner_apply]
    change ⟪f - q.fst, f⟫_ℝ + ⟪0 - q.snd, 0⟫_ℝ = _
    rw [inner_zero_right, add_zero, real_inner_comm]
    rfl
  have hle (p : GraphSpace μ) (hp : p ∈ formGraph B μ κ) : ‖z - q‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by
    have e : z - p = (z - q) + (q - p) := by abel
    rw [e, norm_add_sq_real, ho _ (Submodule.sub_mem _ hq hp)]
    linarith only [sq_nonneg ‖q - p‖]
  rw [← hval, diffusionResponse]
  have hlow (F : SpinTestFunction X) : ‖z - q‖ ^ 2 ≤ (∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * dirichletEnergy B μ F.1 := by
    rw [functional_eq B hκ f F (p := testPair B κ F) (memLp_test F).coeFn_toLp (memLp_comp B F (√κ)⁻¹).coeFn_toLp]
    exact hle _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (testPair_mem B κ F)))
  refine le_antisymm ?_ (le_ciInf hlow)
  have hs : Submodule.span ℝ (testGraph B μ κ) = testSubmodule B μ κ := Submodule.span_eq (testSubmodule B μ κ)
  have hq' := hq
  rw [formGraph, hs, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hq'
  obtain ⟨p, hp, hlim⟩ := hq'
  refine ge_of_tendsto ((tendsto_const_nhds (x := z)).sub hlim |>.norm.pow 2) (Eventually.of_forall fun n => ?_)
  obtain ⟨F, h₁, h₂⟩ := hp n
  refine (ciInf_le ⟨‖z - q‖ ^ 2, ?_⟩ F).trans_eq (functional_eq B hκ f F h₁ h₂)
  rintro _ ⟨F, rfl⟩
  exact hlow F

end Phi44Eps.Proofs.Semigroup
