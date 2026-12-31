module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Coercivity on compactly supported tensor fields

The weighted integration by parts for the drift in paper lines 1236–1240
and 3908, and the tensor Hessian lower bound underlying line 1314.
-/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

public theorem contDiff_sitePartial (x : X) {f : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sitePartial x f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [Fintype X] in
public theorem compact_sitePartial (x : X) {f : (X → ℝ) → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (sitePartial x f) :=
  hf.fderiv_apply ℝ _

public theorem hs_sitePartial_mul {f g : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : X) :
    sitePartial x (fun y => f y * g y) =
      fun y => sitePartial x f y * g y + f y * sitePartial x g y := by
  funext y
  unfold sitePartial
  rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partial_exp_neg {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (x : X) :
    sitePartial x (fun y => Real.exp (-W y)) =
      fun y => -(sitePartial x W y) * Real.exp (-W y) := by
  funext y
  unfold sitePartial
  have hd := hW.differentiable (by simp) y
  have he : HasFDerivAt (fun y => Real.exp (-W y))
      (Real.exp (-W y) • (-(fderiv ℝ W y))) y := hd.hasFDerivAt.neg.exp
  rw [he.fderiv]
  simp [mul_comm]

private theorem weighted_ibp {W f g : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : X) :
    (∫ y, f y * (sitePartial x W y * sitePartial x g y -
      sitePartial x (sitePartial x g) y) ∂gibbsLaw W) =
    ∫ y, sitePartial x f y * sitePartial x g y ∂gibbsLaw W := by
  let ρ : (X → ℝ) → ℝ := fun y => Real.exp (-W y)
  let Z : ℝ := ∫ y, ρ y
  let a : (X → ℝ) → ℝ := fun y => f y * ρ y
  let b := sitePartial x g
  have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_exp.comp hW.neg
  have ha : ContDiff ℝ ∞ a := hf.mul hρ
  have hb : ContDiff ℝ ∞ b := contDiff_sitePartial x hg
  have hbc : HasCompactSupport b := compact_sitePartial x hc
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := Pi.single x 1)
    (((contDiff_sitePartial x ha).continuous.mul hb.continuous).integrable_of_hasCompactSupport
      hbc.mul_left)
    ((ha.continuous.mul (contDiff_sitePartial x hb).continuous).integrable_of_hasCompactSupport
      (compact_sitePartial x hbc).mul_left)
    ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left)
    (fun y _ => ha.differentiable (by simp) y) (fun y _ => hb.differentiable (by simp) y)
  change (∫ y, a y * sitePartial x b y) = -(∫ y, sitePartial x a y * b y) at hp
  have hd : sitePartial x a = fun y =>
      sitePartial x f y * ρ y + f y * (-(sitePartial x W y) * ρ y) := by
    change sitePartial x (fun y => f y * ρ y) = _
    rw [hs_sitePartial_mul hf hρ, partial_exp_neg hW x]
  let P : (X → ℝ) → ℝ := fun y => ρ y * (sitePartial x f y * b y)
  let Q : (X → ℝ) → ℝ := fun y => ρ y * (f y * (sitePartial x W y * b y))
  have hP : Integrable P volume :=
    (hρ.continuous.mul ((contDiff_sitePartial x hf).continuous.mul hb.continuous)).integrable_of_hasCompactSupport hbc.mul_left.mul_left
  have hQ : Integrable Q volume :=
    (hρ.continuous.mul (hf.continuous.mul ((contDiff_sitePartial x hW).continuous.mul
      hb.continuous))).integrable_of_hasCompactSupport hbc.mul_left.mul_left.mul_left
  have hB : Integrable (fun y => a y * sitePartial x b y) volume :=
    (ha.continuous.mul (contDiff_sitePartial x hb).continuous).integrable_of_hasCompactSupport
      (compact_sitePartial x hbc).mul_left
  have hderiv : (fun y => sitePartial x a y * b y) = fun y => P y - Q y := by
    rw [hd]
    funext y
    dsimp [P, Q]
    ring
  rw [hderiv, integral_sub hP hQ] at hp
  rw [gibbsLaw, integral_tilted, integral_tilted]
  change (∫ y, (ρ y / Z) * (f y * (sitePartial x W y * b y - sitePartial x b y))) =
    ∫ y, (ρ y / Z) * (sitePartial x f y * b y)
  have he : (fun y => (ρ y / Z) * (f y * (sitePartial x W y * b y - sitePartial x b y))) =
      fun y => Z⁻¹ * (Q y - a y * sitePartial x b y) := by
    funext y
    dsimp [Q, a]
    rw [div_eq_mul_inv]
    ring
  rw [he, integral_const_mul, integral_sub hQ hB, hp]
  calc
    Z⁻¹ * ((∫ y, Q y) - -((∫ y, P y) - ∫ y, Q y)) = Z⁻¹ * ∫ y, P y := by ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [P]
      rw [div_eq_mul_inv]
      ring

private theorem hessian_slot_ge {W : (X → ℝ) → ℝ} {c : ℝ} (hW : HessianGE c W)
    (y : X → ℝ) (v : (Fin k → X) → ℝ) (j : Fin k) :
    c * ∑ I, v I ^ 2 ≤
      ∑ I, ∑ x, v I * sitePartial (I j) (sitePartial x W) y * v (Function.update I j x) := by
  let e := Equiv.funSplitAt j X
  have hj (a : X) (r : {i // i ≠ j} → X) : (e.symm (a, r)) j = a := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hu (a b : X) (r : {i // i ≠ j} → X) :
      Function.update (e.symm (a, r)) j b = e.symm (b, r) := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self, hj]
    · rw [Function.update_of_ne hi]
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hi]
  rw [← e.symm.sum_comp (fun I => v I ^ 2), ← e.symm.sum_comp (fun I =>
    ∑ x, v I * sitePartial (I j) (sitePartial x W) y * v (Function.update I j x))]
  simp only [Fintype.sum_prod_type, hj, hu]
  rw [Finset.sum_comm (f := fun a r => v (e.symm (a, r)) ^ 2),
    Finset.sum_comm (f := fun a r => ∑ x, v (e.symm (a, r)) *
      sitePartial a (sitePartial x W) y * v (e.symm (x, r))), Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => hW y fun a => v (e.symm (a, r))

private theorem hessian_tensor_ge {W : (X → ℝ) → ℝ} {c : ℝ} (hW : HessianGE c W)
    (y : X → ℝ) (v : (Fin k → X) → ℝ) :
    (k * c) * ∑ I, v I ^ 2 ≤
      ∑ I, v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v (Function.update I j x)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j : Fin k, c * ∑ I, v I ^ 2 := by simp [mul_assoc, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      simpa only [Finset.mul_sum, mul_assoc] using hessian_slot_ge hW y v j

omit [DecidableEq X] [Fintype X] in
private theorem compact_of_vanish {E : Type*} [Zero E] {u : (X → ℝ) → E}
    {K : Set (X → ℝ)} (hK : IsCompact K) (h : ∀ y ∉ K, u y = 0) : HasCompactSupport u :=
  HasCompactSupport.of_support_subset_isCompact hK fun y hy =>
    by_contra fun hn => hy (h y hn)

omit [DecidableEq X] [Fintype X] in
public theorem compact_component {v : (X → ℝ) → (Fin k → X) → ℝ}
    (hc : HasCompactSupport v) (I : Fin k → X) :
    HasCompactSupport (fun y => v y I) :=
  hc.comp_left (g := fun z : (Fin k → X) → ℝ => z I) rfl

omit [DecidableEq X] in
public theorem smooth_component {v : (X → ℝ) → (Fin k → X) → ℝ}
    (hv : ContDiff ℝ ∞ v) (I : Fin k → X) :
    ContDiff ℝ ∞ (fun y => v y I) :=
  (ContinuousLinearMap.proj I : ((Fin k → X) → ℝ) →L[ℝ] ℝ).contDiff.comp hv

omit [DecidableEq X] in
private theorem memLp_compact {f : (X → ℝ) → ℝ} {μ : Measure (X → ℝ)}
    [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  have hc₂ : HasCompactSupport (fun y => f y ^ 2) :=
    hc.comp_left (g := fun x : ℝ => x ^ (2 : ℕ)) (zero_pow (by decide))
  exact (hf.pow 2).integrable_of_hasCompactSupport hc₂

omit [DecidableEq X] in
public theorem hsTest_memLp {v : (X → ℝ) → (Fin k → X) → ℝ} {μ : Measure (X → ℝ)}
    [IsFiniteMeasureOnCompacts μ] (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (I : Fin k → X) : MemLp (fun y => v y I) 2 μ :=
  memLp_compact (smooth_component hv I).continuous (compact_component hc I)

private theorem operator_continuous {W : (X → ℝ) → ℝ} {v : (X → ℝ) → (Fin k → X) → ℝ}
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) (I : Fin k → X) :
    Continuous (fun y => hsOperator W v y I) := by
  have h₁ (x : X) := contDiff_sitePartial x hW
  have h₂ (x x' : X) := contDiff_sitePartial x (h₁ x')
  have hv₀ := smooth_component hv
  have hv₁ (x : X) (J : Fin k → X) := contDiff_sitePartial x (hv₀ J)
  have hv₂ (x : X) (J : Fin k → X) := contDiff_sitePartial x (hv₁ x J)
  exact (continuous_finsetSum _ fun x _ =>
    ((h₁ x).continuous.mul (hv₁ x I).continuous).sub (hv₂ x I).continuous).add
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun x _ =>
        (h₂ (I j) x).continuous.mul (hv₀ (Function.update I j x)).continuous)

private theorem operator_compact {W : (X → ℝ) → ℝ} {v : (X → ℝ) → (Fin k → X) → ℝ}
    (hc : HasCompactSupport v) (I : Fin k → X) :
    HasCompactSupport (fun y => hsOperator W v y I) := by
  apply compact_of_vanish hc.isCompact
  intro y hy
  have hv (J : Fin k → X) : v y J = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hy]
    rfl
  have hs (x : X) (f : (X → ℝ) → ℝ) : tsupport (sitePartial x f) ⊆ tsupport f :=
    tsupport_fderiv_apply_subset ℝ _
  have hvI : tsupport (fun y => v y I) ⊆ tsupport v :=
    tsupport_comp_subset (g := fun z : (Fin k → X) → ℝ => z I) rfl v
  have hz₁ (x : X) : sitePartial x (fun y => v y I) y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hvI (hs x _ h)))
  have hz₂ (x : X) : sitePartial x (sitePartial x (fun y => v y I)) y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hvI (hs x _ (hs x _ h))))
  simp [hsOperator, hv, hz₁, hz₂]

public theorem hsTest_operator_memLp {W : (X → ℝ) → ℝ} {v : (X → ℝ) → (Fin k → X) → ℝ}
    {μ : Measure (X → ℝ)} [IsFiniteMeasureOnCompacts μ]
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (I : Fin k → X) : MemLp (fun y => hsOperator W v y I) 2 μ :=
  memLp_compact (operator_continuous hW hv I) (operator_compact hc I)

/-- The weak pairing with a compact test is the derivative and Hessian pairing. -/
public theorem hs_pair_eq {W : (X → ℝ) → ℝ} {u v : (X → ℝ) → (Fin k → X) → ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    (∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W) =
      (∫ y, ∑ I, ∑ x, sitePartial x (fun z => u z I) y *
          sitePartial x (fun z => v z I) y ∂gibbsLaw W) +
        ∫ y, ∑ I, u y I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
          v y (Function.update I j x)) ∂gibbsLaw W := by
  let := hP
  let μ := gibbsLaw W
  let D (I : Fin k → X) (x : X) (y : X → ℝ) :=
    u y I * (sitePartial x W y * sitePartial x (fun z => v z I) y -
      sitePartial x (sitePartial x (fun z => v z I)) y)
  let G (I : Fin k → X) (x : X) (y : X → ℝ) :=
    sitePartial x (fun z => u z I) y * sitePartial x (fun z => v z I) y
  let H (I : Fin k → X) (y : X → ℝ) :=
    u y I * ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y * v y (Function.update I j x)
  have hU := smooth_component hu
  have hV := smooth_component hv
  have hC := compact_component hc
  have hD (I x) : Integrable (D I x) μ := by
    have h₁ := contDiff_sitePartial x (hV I)
    have h₂ := contDiff_sitePartial x h₁
    have hc₁ := compact_sitePartial x (hC I)
    have hc₂ := compact_sitePartial x hc₁
    exact ((hU I).continuous.mul
      (((contDiff_sitePartial x hW).continuous.mul h₁.continuous).sub h₂.continuous))
        |>.integrable_of_hasCompactSupport ((hc₁.mul_left.sub hc₂).mul_left)
  have hG (I x) : Integrable (G I x) μ :=
    ((contDiff_sitePartial x (hU I)).continuous.mul (contDiff_sitePartial x (hV I)).continuous)
      |>.integrable_of_hasCompactSupport (compact_sitePartial x (hC I)).mul_left
  have hHess (I) : Integrable (H I) μ := by
    refine ((hU I).continuous.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun x _ =>
        (contDiff_sitePartial (I j) (contDiff_sitePartial x hW)).continuous.mul
          (hV (Function.update I j x)).continuous)).integrable_of_hasCompactSupport ?_
    apply compact_of_vanish hc.isCompact
    intro y hy
    have he : v y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [he]
  have hsplit : (fun y => ∑ I, u y I * hsOperator W v y I) =
      fun y => (∑ I, ∑ x, D I x y) + ∑ I, H I y := by
    funext y
    simp only [hsOperator, D, H, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsplit, integral_add (integrable_finsetSum _ fun I _ =>
    integrable_finsetSum _ fun x _ => hD I x) (integrable_finsetSum _ fun I _ => hHess I)]
  congr 1
  change (∫ y, ∑ I, ∑ x, D I x y ∂μ) = ∫ y, ∑ I, ∑ x, G I x y ∂μ
  rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hD I x,
    integral_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hG I x]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_finsetSum _ fun x _ => hD I x, integral_finsetSum _ fun x _ => hG I x]
  exact Finset.sum_congr rfl fun x _ => weighted_ibp hW (hU I) (hV I) (hC I) x

public theorem hsTest_coercive {W : (X → ℝ) → ℝ} {c : ℝ} {v : (X → ℝ) → (Fin k → X) → ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W) (hH : HessianGE c W)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    (k * c) * (∫ y, ∑ I, v y I ^ 2 ∂gibbsLaw W) ≤
      ∫ y, ∑ I, v y I * hsOperator W v y I ∂gibbsLaw W := by
  let := hP
  let μ := gibbsLaw W
  let H (I : Fin k → X) (y : X → ℝ) :=
    v y I * ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y * v y (Function.update I j x)
  have hV := smooth_component hv
  have hC := compact_component hc
  have hHess (I) : Integrable (H I) μ :=
    ((hV I).continuous.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun x _ =>
        (contDiff_sitePartial (I j) (contDiff_sitePartial x hW)).continuous.mul
          (hV (Function.update I j x)).continuous)).integrable_of_hasCompactSupport
            (hC I).mul_right
  have hsq (I) : Integrable (fun y => v y I ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hV I).continuous.aestronglyMeasurable).mp
      (hsTest_memLp hv hc I)
  rw [hs_pair_eq hP hW hv hv hc, ← integral_const_mul]
  have hg : 0 ≤ ∫ y, ∑ I, ∑ x, sitePartial x (fun z => v z I) y *
      sitePartial x (fun z => v z I) y ∂μ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (integral_mono ((integrable_finsetSum _ fun I _ => hsq I).const_mul _)
    (integrable_finsetSum _ fun I _ => hHess I) (fun y => hessian_tensor_ge hH y (v y))).trans
      (le_add_of_nonneg_left hg)

end Phi44.Proofs
