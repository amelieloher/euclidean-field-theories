module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Compact smooth test fields approximate the weak inverse in the operator graph. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private def testFields (X : Type*) [Fintype X] (k : ℕ) :
    Submodule ℝ ((X → ℝ) → (Fin k → X) → ℝ) where
  carrier := {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' {_ _} ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' r _ ha := ⟨ha.1.const_smul r,
    ha.2.comp_left (g := fun w : (Fin k → X) → ℝ => r • w) (smul_zero r)⟩

private abbrev TensorL2 (μ : Measure (X → ℝ)) (k : ℕ) :=
  PiLp 2 (fun _ : Fin k → X => Lp ℝ 2 μ)

private noncomputable def tensorToL2 {μ : Measure (X → ℝ)}
    (v : (X → ℝ) → (Fin k → X) → ℝ) (hv : ∀ I, MemLp (fun y => v y I) 2 μ) :
    TensorL2 μ k :=
  WithLp.toLp 2 fun I => (hv I).toLp (fun y => v y I)

omit [DecidableEq X] in
private theorem tensor_inner {μ : Measure (X → ℝ)} (u : TensorL2 μ k)
    {v : (X → ℝ) → (Fin k → X) → ℝ} (hv : ∀ I, MemLp (fun y => v y I) 2 μ) :
    ⟪u, tensorToL2 v hv⟫ = ∫ y, ∑ I, u I y * v y I ∂μ := by
  have hm (I) : Integrable (fun y => u I y * v y I) μ := (Lp.memLp (u I)).integrable_mul (hv I)
  rw [PiLp.inner_apply, integral_finsetSum _ (fun I _ => hm I)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hv I).coeFn_toLp] with y hy
  change inner ℝ (u I y) (((hv I).toLp (fun z => v z I)) y) = _
  rw [hy, Real.inner_apply, mul_comm]

omit [DecidableEq X] in
private theorem tensor_norm_sq {μ : Measure (X → ℝ)} (u : TensorL2 μ k) :
    ‖u‖ ^ 2 = ∑ I, ∫ y, u I y ^ 2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [Real.inner_apply, pow_two])

omit [DecidableEq X] in
private theorem tensor_norm_sq_toL2 {μ : Measure (X → ℝ)}
    {u : (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ I, MemLp (fun y => u y I) 2 μ) :
    ‖tensorToL2 u hu‖ ^ 2 = ∑ I, ∫ y, u y I ^ 2 ∂μ := by
  rw [tensor_norm_sq]
  exact Finset.sum_congr rfl fun I _ =>
    integral_congr_ae ((hu I).coeFn_toLp.mono fun y hy => congrArg (· ^ (2 : ℕ)) hy)

private theorem sitePartial_add (x : X) {f g : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sitePartial x (f + g) = sitePartial x f + sitePartial x g := by
  funext y
  simp only [sitePartial, fderiv_add (hf.differentiable (by simp) y)
    (hg.differentiable (by simp) y), add_apply, Pi.add_apply]

private theorem sitePartial_smul (x : X) (r : ℝ) {f : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    sitePartial x (r • f) = r • sitePartial x f := by
  funext y
  simp only [sitePartial, fderiv_const_smul (hf.differentiable (by simp) y),
    smul_apply, Pi.smul_apply]

private theorem operator_add (W : (X → ℝ) → ℝ) (v w : testFields X k) :
    hsOperator W (v.1 + w.1) =
      hsOperator W v.1 + hsOperator W w.1 := by
  funext y I
  have hs (v : testFields X k) : ContDiff ℝ ∞ fun y => v.1 y I :=
    (ContinuousLinearMap.proj I : ((Fin k → X) → ℝ) →L[ℝ] ℝ).contDiff.comp v.2.1
  have hd (v : testFields X k) (x : X) :
      ContDiff ℝ ∞ (sitePartial x (fun y => v.1 y I)) :=
    ((hs v).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₁ (x : X) : sitePartial x (fun y => v.1 y I + w.1 y I) =
      fun y => sitePartial x (fun z => v.1 z I) y + sitePartial x (fun z => w.1 z I) y :=
    sitePartial_add x (hs v) (hs w)
  have h₂ (x : X) : sitePartial x (fun y => sitePartial x (fun z => v.1 z I) y +
      sitePartial x (fun z => w.1 z I) y) = fun y =>
        sitePartial x (sitePartial x (fun z => v.1 z I)) y +
          sitePartial x (sitePartial x (fun z => w.1 z I)) y :=
    sitePartial_add x (hd v x) (hd w x)
  simp only [hsOperator, Pi.add_apply, h₁, h₂, mul_add, add_sub_add_comm, Finset.sum_add_distrib]
  ring

private theorem operator_smul (W : (X → ℝ) → ℝ) (r : ℝ) (v : testFields X k) :
    hsOperator W (r • (v : (X → ℝ) → (Fin k → X) → ℝ)) =
      r • hsOperator W v.1 := by
  funext y I
  have hs : ContDiff ℝ ∞ fun y => v.1 y I :=
    (ContinuousLinearMap.proj I : ((Fin k → X) → ℝ) →L[ℝ] ℝ).contDiff.comp v.2.1
  have hd (x : X) : ContDiff ℝ ∞ (sitePartial x (fun y => v.1 y I)) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₁ (x : X) : sitePartial x (fun y => r * v.1 y I) =
      fun y => r * sitePartial x (fun z => v.1 z I) y :=
    sitePartial_smul x r hs
  have h₂ (x : X) : sitePartial x (fun y => r * sitePartial x (fun z => v.1 z I) y) =
      fun y => r * sitePartial x (sitePartial x (fun z => v.1 z I)) y :=
    sitePartial_smul x r (hd x)
  simp only [hsOperator, Pi.smul_apply, smul_eq_mul, h₁, h₂,
    mul_left_comm _ r, ← mul_sub, ← Finset.mul_sum, mul_add]

private noncomputable def testMap {μ : Measure (X → ℝ)}
    (B : testFields X k →ₗ[ℝ] ((X → ℝ) → (Fin k → X) → ℝ))
    (hB : ∀ v I, MemLp (fun y => B v y I) 2 μ) :
    testFields X k →ₗ[ℝ] TensorL2 μ k where
  toFun v := tensorToL2 (B v) (hB v)
  map_add' v w := by
    ext1 I
    change (hB (v + w) I).toLp (fun y => B (v + w) y I) =
      (hB v I).toLp (fun y => B v y I) + (hB w I).toLp (fun y => B w y I)
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact ae_of_all _ fun y => by rw [map_add]; rfl
  map_smul' r v := by
    ext1 I
    change (hB (r • v) I).toLp (fun y => B (r • v) y I) = r • (hB v I).toLp (fun y => B v y I)
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact ae_of_all _ fun y => by rw [map_smul]; rfl

omit [DecidableEq X] [Fintype X] in
private theorem tensorToL2_sub {μ : Measure (X → ℝ)}
    {u v : (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ I, MemLp (fun y => u y I) 2 μ)
    (hv : ∀ I, MemLp (fun y => v y I) 2 μ) :
    tensorToL2 (u - v) (fun I => (hu I).sub (hv I)) =
      tensorToL2 u hu - tensorToL2 v hv := by
  ext1 I
  exact MemLp.toLp_sub (hu I) (hv I)

private theorem hsWb_inverse_norm {W : (X → ℝ) → ℝ}
    {F u : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : IsHSInverse W F u) (c : ℝ) (hc : 0 < c) (hk : 1 ≤ k)
    (hex : ∃ U, IsHSInverse W F U ∧
      (∀ U', IsHSInverse W F U' → ∀ I, (fun φ => U' φ I) =ᵐ[gibbsLaw W] fun φ => U φ I) ∧
      ∑ I, ∫ φ, U φ I ^ 2 ∂gibbsLaw W ≤ (k * c)⁻¹ ^ 2 * ∑ I, ∫ φ, F φ I ^ 2 ∂gibbsLaw W) :
    ‖tensorToL2 u hu.memLp‖ ≤
      (k * c)⁻¹ * ‖tensorToL2 F hu.rhsMemLp‖ := by
  obtain ⟨U, hU, hun, hb⟩ := hex
  have he : tensorToL2 u hu.memLp = tensorToL2 U hU.memLp := by
    ext1 I
    exact (MemLp.toLp_eq_toLp_iff (hu.memLp I) (hU.memLp I)).mpr (hun u hu I)
  rw [he]
  have hnn : 0 ≤ (k * c)⁻¹ := by positivity
  have hsq : ‖tensorToL2 U hU.memLp‖ ^ 2 ≤ ((k * c)⁻¹ * ‖tensorToL2 F hu.rhsMemLp‖) ^ 2 := by
    rw [mul_pow, tensor_norm_sq_toL2, tensor_norm_sq_toL2]
    exact hb
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))).mp hsq

private theorem hsWb_inverse_sub {W : (X → ℝ) → ℝ} (hP : IsProbabilityMeasure (gibbsLaw W))
    (hW : ContDiff ℝ ∞ W) {F G u v : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : IsHSInverse W F u) (hv : IsHSInverse W G v) :
    IsHSInverse W (F - G) (u - v) := by
  let := hP
  refine ⟨fun I => (hu.rhsMemLp I).sub (hv.rhsMemLp I),
    fun I => (hu.memLp I).sub (hv.memLp I), ?_⟩
  intro t ht htc
  have he {f g : (X → ℝ) → (Fin k → X) → ℝ} (hf : ∀ I, MemLp (fun y => f y I) 2 (gibbsLaw W))
      (hg : ∀ I, MemLp (fun y => g y I) 2 (gibbsLaw W))
      {a : (X → ℝ) → (Fin k → X) → ℝ} (ha : ∀ I, MemLp (fun y => a y I) 2 (gibbsLaw W)) :
      (∫ y, ∑ I, (f - g) y I * a y I ∂gibbsLaw W) =
        (∫ y, ∑ I, f y I * a y I ∂gibbsLaw W) - ∫ y, ∑ I, g y I * a y I ∂gibbsLaw W := by
    have hi (b : (X → ℝ) → (Fin k → X) → ℝ) (hb : ∀ I, MemLp (fun y => b y I) 2 (gibbsLaw W)) :
        Integrable (fun y => ∑ I, b y I * a y I) (gibbsLaw W) :=
      integrable_finsetSum _ fun I _ => (hb I).integrable_mul (ha I)
    rw [← integral_sub (hi f hf) (hi g hg)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib])
  rw [he hu.memLp hv.memLp (hsTest_operator_memLp hW ht htc),
    he hu.rhsMemLp hv.rhsMemLp (hsTest_memLp ht htc),
    hu.weak t ht htc, hv.weak t ht htc]

/-- The images of compact smooth tensors under the operator approximate every
right-hand side in L². The corresponding tests converge to the weak solution. -/
public theorem hsWb_graph_approx (h1 : HSInverse.ExistsUnique.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c) (hW : HasPolyHigherDerivs W) (hH : HessianGE c W)
    {k : ℕ} (hk : 1 ≤ k) {F u : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : IsHSInverse W F u) :
    ∃ (v : ℕ → (X → ℝ) → (Fin k → X) → ℝ),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n)) ∧
      (∀ I, Tendsto (fun n => eLpNorm (fun y => v n y I - u y I) 2 (gibbsLaw W)) atTop (𝓝 0)) ∧
      (∀ I, Tendsto (fun n => eLpNorm (fun y => hsOperator W (v n) y I - F y I)
        2 (gibbsLaw W)) atTop (𝓝 0)) := by
  obtain ⟨hρ, hex⟩ := h1 X W c hc hW hH
  let := hρ.isProbabilityMeasure
  let μ := gibbsLaw W
  let B : testFields X k →ₗ[ℝ] ((X → ℝ) → (Fin k → X) → ℝ) :=
    { toFun := fun v => hsOperator W v
      map_add' := operator_add W
      map_smul' := operator_smul W }
  let T : testFields X k →ₗ[ℝ] TensorL2 μ k :=
    testMap B fun v => hsTest_operator_memLp hW.contDiff v.2.1 v.2.2
  have horth : (LinearMap.range T)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro w hw
    have hz : IsHSInverse W (fun _ _ => 0) (fun y I => w I y) := by
      refine ⟨fun _ => MemLp.zero, fun I => Lp.memLp (w I), ?_⟩
      intro t ht htc
      have hp := ((LinearMap.range T).mem_orthogonal' w).mp hw (T ⟨t, ht, htc⟩)
        (LinearMap.mem_range_self T ⟨t, ht, htc⟩)
      change ⟪w, tensorToL2 _ _⟫ = 0 at hp
      rw [tensor_inner] at hp
      change (∫ y, ∑ I, w I y * hsOperator W t y I ∂gibbsLaw W) = 0 at hp
      simpa only [zero_mul, Finset.sum_const_zero, integral_zero] using hp
    have hz₀ : IsHSInverse (k := k) W (fun _ _ => 0) (fun _ _ => 0) := by
      refine ⟨fun _ => MemLp.zero, fun _ => MemLp.zero, ?_⟩
      intro t _ _
      simp only [zero_mul, Finset.sum_const_zero, integral_zero]
    obtain ⟨_, _, huniq, _⟩ := hex k hk _ hz₀.rhsMemLp
    ext1 I
    have hzero : (⇑(0 : Lp ℝ 2 μ)) =ᵐ[μ] 0 := Lp.coeFn_zero ℝ 2 μ
    exact Lp.ext ((huniq _ hz I).trans ((huniq _ hz₀ I).symm.trans hzero.symm))
  have hcl := (LinearMap.range T).topologicalClosure_eq_top_iff.mpr horth
  have hm : tensorToL2 F hu.rhsMemLp ∈ closure (Set.range T) := by
    change tensorToL2 F hu.rhsMemLp ∈ (LinearMap.range T).topologicalClosure
    rw [hcl]
    exact Submodule.mem_top
  obtain ⟨G, hG, hGt⟩ := mem_closure_iff_seq_limit.mp hm
  choose v hv using hG
  have hT : Tendsto (fun n => T (v n)) atTop (𝓝 (tensorToL2 F hu.rhsMemLp)) := by
    simpa only [hv] using hGt
  let V (n : ℕ) := (v n).1
  have hV (n : ℕ) : IsHSInverse W (hsOperator W (V n)) (V n) := by
    refine (hsInverseOfClassical X W c hc hW hH).2 k _ _
      (fun I => (smooth_component (v n).2.1 I).of_le (by simp))
      (hsTest_memLp (v n).2.1 (v n).2.2)
      (hsTest_operator_memLp hW.contDiff (v n).2.1 (v n).2.2) (fun _ _ => rfl)
  let U (n : ℕ) := tensorToL2 (V n) (hV n).memLp
  have hUt : Tendsto U atTop (𝓝 (tensorToL2 u hu.memLp)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hT).const_mul ((k * c)⁻¹)
    rw [mul_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    let hd := hsWb_inverse_sub hρ.isProbabilityMeasure hW.contDiff (hV n) hu
    have hb := hsWb_inverse_norm hd c hc hk (hex k hk _ hd.rhsMemLp)
    rw [tensorToL2_sub (hV n).memLp hu.memLp,
      tensorToL2_sub (hV n).rhsMemLp hu.rhsMemLp] at hb
    exact hb
  refine ⟨V, fun n => (v n).2, fun I => ?_, fun I => ?_⟩
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hV n).memLp I) _ (hu.memLp I)).mp
      ((PiLp.continuous_apply 2 _ I).continuousAt.tendsto.comp hUt)
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hV n).rhsMemLp I) _ (hu.rhsMemLp I)).mp
      ((PiLp.continuous_apply 2 _ I).continuousAt.tendsto.comp hT)

end Phi44.Proofs
