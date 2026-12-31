module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.HsInv.Cutoff
import Phi44.Proofs.S7b.HsInv.WeakRegularity
import Phi44.Proofs.S7b.HsInv.RangeFunctional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The weak Helffer–Sjöstrand equation

Use the compact-test coercivity for the operator at paper lines 1236–1240
to construct the weak solution with the (L^2) inverse bound.
-/

open MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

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
private theorem tensor_inner_toL2 {μ : Measure (X → ℝ)}
    {u v : (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ I, MemLp (fun y => u y I) 2 μ)
    (hv : ∀ I, MemLp (fun y => v y I) 2 μ) :
    ⟪tensorToL2 u hu, tensorToL2 v hv⟫ = ∫ y, ∑ I, u y I * v y I ∂μ := by
  rw [tensor_inner]
  apply integral_congr_ae
  have he : ∀ᵐ y ∂μ, ∀ I, ((hu I).toLp (fun z => u z I)) y = u y I :=
    ae_all_iff.2 fun I => (hu I).coeFn_toLp
  filter_upwards [he] with y hy
  exact Finset.sum_congr rfl fun I _ => by rw [← hy I]; rfl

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

/-- The compact-test weak solution exists and satisfies the (L^2) inverse bound. -/
private theorem hsInverse_exists_bound_of (h : GibbsLaw.ExpMoments.Stmt)
    (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ) (hc : 0 < c)
    (hW : HasPolyHigherDerivs W) (hH : HessianGE c W) :
    HasGibbsDensity W ∧
      ∀ k : ℕ, 1 ≤ k → ∀ F : (X → ℝ) → (Fin k → X) → ℝ,
        (∀ I, MemLp (fun y => F y I) 2 (gibbsLaw W)) →
        ∃ u, IsHSInverse W F u ∧
          ∑ I, ∫ y, u y I ^ 2 ∂gibbsLaw W ≤
            (k * c)⁻¹ ^ 2 * ∑ I, ∫ y, F y I ^ 2 ∂gibbsLaw W := by
  obtain ⟨hρ, hμ, _⟩ := h X W c hc (hW.contDiff.of_le (by simp)) hH
  let := hμ
  refine ⟨hρ, ?_⟩
  intro k hk F hF
  let B : testFields X k →ₗ[ℝ] ((X → ℝ) → (Fin k → X) → ℝ) :=
    { toFun := fun v => hsOperator W v
      map_add' := operator_add W
      map_smul' := operator_smul W }
  let A : testFields X k →ₗ[ℝ] TensorL2 (gibbsLaw W) k :=
    testMap (testFields X k).subtype fun v => hsTest_memLp v.2.1 v.2.2
  let T : testFields X k →ₗ[ℝ] TensorL2 (gibbsLaw W) k :=
    testMap B fun v => hsTest_operator_memLp hW.contDiff v.2.1 v.2.2
  have hc' : 0 < (k : ℝ) * c := mul_pos (Nat.cast_pos.mpr hk) hc
  have hA (v : testFields X k) : ‖A v‖ ≤ (k * c)⁻¹ * ‖T v‖ := by
    have hh : (k * c) * ‖A v‖ ^ 2 ≤ ⟪A v, T v⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      change (k * c) * ⟪tensorToL2 _ _, tensorToL2 _ _⟫ ≤ ⟪tensorToL2 _ _, tensorToL2 _ _⟫
      rw [tensor_inner_toL2, tensor_inner_toL2]
      change (k * c) * (∫ y, ∑ I, v.1 y I * v.1 y I ∂gibbsLaw W) ≤
        ∫ y, ∑ I, v.1 y I * hsOperator W v.1 y I ∂gibbsLaw W
      simpa only [pow_two] using hsTest_coercive hμ hW.contDiff hH v.2.1 v.2.2
    have hb := hh.trans (real_inner_le_norm (A v) (T v))
    by_cases hz : ‖A v‖ = 0
    · rw [hz]
      exact mul_nonneg (inv_nonneg.mpr hc'.le) (norm_nonneg _)
    · have hp : 0 < ‖A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← div_eq_inv_mul, le_div_iff₀ hc']
      apply le_of_mul_le_mul_right _ hp
      calc
        ‖A v‖ * (k * c) * ‖A v‖ = (k * c) * ‖A v‖ ^ 2 := by ring
        _ ≤ _ := by simpa only [mul_comm ‖T v‖] using hb
  obtain ⟨u, hu, hb⟩ := exists_inner_eq_of_boundedBelow T A _ (inv_nonneg.mpr hc'.le) hA
    (tensorToL2 F hF)
  refine ⟨fun y I => u I y, ⟨hF, fun I => Lp.memLp (u I), ?_⟩, ?_⟩
  · intro v hv hvc
    have hw := hu ⟨v, hv, hvc⟩
    change ⟪u, tensorToL2 _ _⟫ = ⟪tensorToL2 F hF, tensorToL2 _ _⟫ at hw
    rw [tensor_inner, tensor_inner_toL2] at hw
    exact hw
  · rw [← tensor_norm_sq u, ← tensor_norm_sq_toL2 hF, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private theorem hsInverse_ae_unique {W : (X → ℝ) → ℝ} {c : ℝ} {F u u' : (X → ℝ) → (Fin k → X) → ℝ}
    (hρ : HasGibbsDensity W) (hW : ContDiff ℝ ∞ W) (hH : HessianGE c W)
    (hc : 0 < c) (hk : 1 ≤ k) (hu : IsHSInverse W F u) (hu' : IsHSInverse W F u') :
    ∀ I, (fun y => u' y I) =ᵐ[gibbsLaw W] fun y => u y I := by
  let hP := hρ.isProbabilityMeasure
  let μ := gibbsLaw W
  let w : (X → ℝ) → (Fin k → X) → ℝ := fun y I => u' y I - u y I
  have hw (I : Fin k → X) : MemLp (fun y => w y I) 2 μ := (hu'.memLp I).sub (hu.memLp I)
  have he (v : (X → ℝ) → (Fin k → X) → ℝ) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) :
      ∫ y, ∑ I, w y I * hsOperator W v y I ∂μ = 0 := by
    have hi (I : Fin k → X) := hsTest_operator_memLp (μ := μ) hW hv hcv I
    have hu₂ : Integrable (fun y => ∑ I, u y I * hsOperator W v y I) μ :=
      integrable_finsetSum _ fun I _ => (hu.memLp I).integrable_mul (hi I)
    have hu₂' : Integrable (fun y => ∑ I, u' y I * hsOperator W v y I) μ :=
      integrable_finsetSum _ fun I _ => (hu'.memLp I).integrable_mul (hi I)
    calc
      _ = (∫ y, ∑ I, u' y I * hsOperator W v y I ∂μ) -
          (∫ y, ∑ I, u y I * hsOperator W v y I ∂μ) := by
        rw [← integral_sub hu₂' hu₂]
        exact integral_congr_ae (ae_of_all _ fun y => by simp only [w, sub_mul, Finset.sum_sub_distrib])
      _ = 0 := by
        change (∫ y, ∑ I, u' y I * hsOperator W v y I ∂gibbsLaw W) -
          (∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W) = 0
        rw [hu'.weak v hv hcv, hu.weak v hv hcv, sub_self]
  obtain ⟨U, hU, hEq⟩ := hs_homogeneous_smooth hρ hW hw he
  have hU₂ (I : Fin k → X) : MemLp (fun y => U y I) 2 μ := (hw I).ae_eq (hEq I)
  have hwe (v : (X → ℝ) → (Fin k → X) → ℝ) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) :
      ∫ y, ∑ I, U y I * hsOperator W v y I ∂μ = 0 := by
    refine (integral_congr_ae ?_).trans (he v hv hcv)
    have hAll : ∀ᵐ y ∂μ, ∀ I, w y I = U y I := ae_all_iff.2 hEq
    filter_upwards [hAll] with y hy
    exact Finset.sum_congr rfl fun I _ => congrArg (· * hsOperator W v y I) (hy I).symm
  have hz := hs_homogeneous_smooth_ae_zero hP hW hH hc hk hU hU₂ hwe
  intro I
  exact ((hEq I).trans (hz I)).mono fun y hy => sub_eq_zero.mp hy

/-- On tensors with at least one index, the weak inverse of the Helffer–Sjöstrand
operator exists, is unique almost everywhere, and has the coercivity bound. -/
public theorem hsInverseExistsUnique_of (h : Phi44.GibbsLaw.ExpMoments.Stmt) :
    Phi44.HSInverse.ExistsUnique.Stmt := by
  intro X _ _ W c hc hW hH
  obtain ⟨hρ, hExist⟩ := hsInverse_exists_bound_of h X W c hc hW hH
  refine ⟨hρ, ?_⟩
  intro k hk F hF
  obtain ⟨u, hu, hb⟩ := hExist k hk F hF
  exact ⟨u, hu, fun u' hu' => hsInverse_ae_unique hρ hW.contDiff hH hc hk hu hu', hb⟩

end Phi44.Proofs
