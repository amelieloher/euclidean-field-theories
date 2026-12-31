module

public import SigmaModel.Proofs.Step.LowExpansion.NumeratorTaylor

/-! Order-six vanishing of the multiplied order-four terms (L2061). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical Filter
open scoped Topology

theorem deriv_mul_zero {f g : ℝ → ℝ} {a b : ℕ}
    (hf : ContDiffAt ℝ 7 f 0) (hg : ContDiffAt ℝ 7 g 0)
    (hF : ∀ j ≤ 7, j < a → iteratedDeriv j f 0 = 0)
    (hG : ∀ j ≤ 7, j < b → iteratedDeriv j g 0 = 0) :
    ∀ j ≤ 7, j < a+b → iteratedDeriv j (f*g) 0 = 0 := by
  intro j hj hj'
  rw [iteratedDeriv_mul (hf.of_le (by exact_mod_cast hj))
    (hg.of_le (by exact_mod_cast hj))]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rcases (show i < a ∨ j-i < b by omega) with hp | hq
  · rw [hF i (hi'.trans hj) hp, mul_zero, zero_mul]
  · rw [hG (j-i) (by omega) hq, mul_zero]

theorem deriv_sum_zero {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (a : ℕ)
    (hf : ∀ i ∈ S, ContDiffAt ℝ 7 (f i) 0)
    (hz : ∀ i ∈ S, ∀ j ≤ 7, j < a → iteratedDeriv j (f i) 0 = 0) :
    ∀ j ≤ 7, j < a → iteratedDeriv j (fun t => ∑ i ∈ S, f i t) 0 = 0 := by
  intro j hj hj'
  rw [iteratedDeriv_fun_sum]
  · exact Finset.sum_eq_zero fun i hi => hz i hi j hj hj'
  · exact fun i hi => (hf i hi).of_le (by exact_mod_cast hj)

theorem deriv_tsum_zero {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (a : ℕ)
    (hf : ∀ i ∈ S, ContDiffAt ℝ 7 (f i) 0)
    (hz : ∀ i ∈ S, ∀ j ≤ 7, j < a → iteratedDeriv j (f i) 0 = 0)
    (h0 : ∀ i ∉ S, f i = 0) :
    ∀ j ≤ 7, j < a → iteratedDeriv j (fun t => ∑' i, f i t) 0 = 0 := by
  have he : (fun t => ∑' i, f i t) = fun t => ∑ i ∈ S, f i t := by
    funext t
    exact tsum_eq_sum fun i hi => by rw [h0 i hi]; rfl
  rw [he]
  exact deriv_sum_zero S f a hf hz

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)
  (hS : FiniteFieldStencils I) (hM : FieldMass I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hS hM he ht in
theorem pathChart_deriv_tangent (i : X) :
    inner ℝ (φ Leg.pole) (deriv (pathChart I φ i) 0) = 0 := by
  have hc := (pathChart_taylor I φ hS he ht i).contDiffAt.differentiableAt (by norm_num)
  have hr := (pathRef_taylor I φ he ht i).contDiffAt.differentiableAt (by norm_num)
  have h : (fun t => inner ℝ (pathRef I φ i t) (pathChart I φ i t)) =ᶠ[𝓝 0]
      (fun _ => 0) := pathChart_tangent I φ he ht i
  have hd := h.deriv_eq
  rwa [deriv_inner_apply ℝ hr hc, pathChart_zero I φ hS hM, pathRef, pathOut_zero,
    inner_zero_right, add_zero, deriv_const] at hd

include hS hM he ht in
theorem pathMean_deriv_tangent (i : X) :
    inner ℝ (φ Leg.pole) (deriv (pathMean I φ i) 0) = 0 := by
  have hc := (pathMean_taylor I φ hS he ht i).contDiffAt.differentiableAt (by norm_num)
  have hr := (pathRef_taylor I φ he ht i).contDiffAt.differentiableAt (by norm_num)
  have h : (fun t => inner ℝ (pathRef I φ i t) (pathMean I φ i t)) =ᶠ[𝓝 0]
      (fun _ => 0) := by
    filter_upwards [pathRef_unit I φ he ht i] with t hu
    unfold pathMean
    rw [inner_neg_right,tang,inner_sub_right,real_inner_smul_right,hu,mul_one,sub_self,neg_zero]
  have hd := h.deriv_eq
  rwa [deriv_inner_apply ℝ hr hc,pathMean_zero I φ hS hM,pathRef,pathOut_zero,
    inner_zero_right,add_zero,deriv_const] at hd

include he ht in
theorem aligned_inner_zero (U : X → ℝ → Amb n)
    (hU : ∀ i, ContDiffAt ℝ 7 (U i) 0) (hz : ∀ i, U i 0 = 0)
    (hT : ∀ i, inner ℝ (φ Leg.pole) (deriv (U i) 0) = 0)
    (i j : X) (k : ℕ) (hk : k < 2) :
    iteratedDeriv k (fun t => inner ℝ (pathRef I φ j t) (U i t)) 0 = 0 := by
  have hr := (pathRef_taylor I φ he ht j).contDiffAt.differentiableAt (by norm_num)
  have hu := (hU i).differentiableAt (by norm_num)
  interval_cases k
  · simp [hz]
  · rw [iteratedDeriv_one,deriv_inner_apply ℝ hr hu,hz,pathRef,pathOut_zero,
      inner_zero_right,add_zero,hT]

include he ht in
theorem radial_deriv_zero (i j : X) (k : ℕ) (hk : k < 2) :
    iteratedDeriv k (pathRadial I φ i j) 0 = 0 := by
  let f := pathRef I φ i - pathRef I φ j
  have hf : ContDiffAt ℝ 7 f 0 := ((pathRef_taylor I φ he ht i).sub
    (pathRef_taylor I φ he ht j)).contDiffAt
  have h0 : f 0 = 0 := by simp [f,pathRef,pathOut_zero]
  change iteratedDeriv k (fun t => (-I.prec i j / 2) * inner ℝ (f t) (f t)) 0 = 0
  rw [iteratedDeriv_const_mul_field]
  have hz : iteratedDeriv k (fun t => inner ℝ (f t) (f t)) 0 = 0 := by
    interval_cases k
    · simp [h0]
    · rw [iteratedDeriv_one,deriv_inner_apply ℝ
        (hf.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num))]
      simp [h0]
  change _ * iteratedDeriv k (fun t => inner ℝ (f t) (f t)) 0 = 0
  rw [hz,mul_zero]

include hS he ht in
theorem covRadial_deriv_zero (i j : X) (k : ℕ) (hk : k < 2) :
    iteratedDeriv k (pathCovRadial I φ i j) 0 = 0 := by
  let S := (hS.cov i).toFinset
  have h0 (z : X) (hz : z ∉ S) : I.ops.cov i z = 0 := by
    by_contra hn
    exact hz ((Set.Finite.mem_toFinset (hS.cov i)).mpr hn)
  exact deriv_tsum_zero S (fun z t => I.ops.cov i z • pathRadial I φ z j t) 2
    (fun z _ => ((radial_taylor I φ he ht z j).smul (I.ops.cov i z)).smooth)
    (fun z _ k _ hk => by
      change iteratedDeriv k (fun t => I.ops.cov i z * pathRadial I φ z j t) 0 = 0
      rw [iteratedDeriv_const_mul_field,radial_deriv_zero I φ he ht z j k hk,mul_zero])
    (fun z hz => by funext t; simp [h0 z hz]) k (by omega) hk

include hS he ht in
theorem mixed_deriv_zero (U : X → ℝ → Amb n) (F : X → FormalVec X X')
    (hU : ∀ i, VectorRealization φ 7 (U i) (F i)) (hz : ∀ i, U i 0 = 0)
    (hT : ∀ i, inner ℝ (φ Leg.pole) (deriv (U i) 0) = 0)
    (w : X) (k : ℕ) (hk : k < 2) :
    iteratedDeriv k (pathMixed I φ U w) 0 = 0 := by
  let S := (hS.precT w).toFinset
  have h0 (z : X) (hz : z ∉ S) : I.prec z w = 0 := by
    by_contra hn
    exact hz ((Set.Finite.mem_toFinset (hS.precT w)).mpr hn)
  exact deriv_tsum_zero S (fun z t => I.prec z w • inner ℝ (pathRef I φ w t) (U z t)) 2
    (fun z _ => (((pathRef_taylor I φ he ht w).dot (hU z) he ht).smul (I.prec z w)).smooth)
    (fun z _ k _ hk => by
      change iteratedDeriv k (fun t => I.prec z w * inner ℝ (pathRef I φ w t) (U z t)) 0 = 0
      rw [iteratedDeriv_const_mul_field, aligned_inner_zero I φ he ht U
        (fun i => (hU i).contDiffAt) hz hT z w k hk, mul_zero])
    (fun z hz => by funext t; simp [h0 z hz]) k (by omega) hk

end FormalInput

end SigmaModel.LowExpansionAux
