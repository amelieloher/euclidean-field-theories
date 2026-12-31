module

public import SigmaModel.Proofs.Step.LowExpansion.FieldTaylor

/-! The aligned values and tangent first variations of the short sample.
These put the radical arguments in order two (L1949–L1958, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical Filter
open scoped Topology

variable {X X' : Type} {n r : ℕ} {φ : Leg X X' → Amb n}

theorem VectorRealization.contDiffAt {f : ℝ → Amb n} {F : FormalVec X X'}
    (h : VectorRealization φ r f F) : ContDiffAt ℝ r f 0 := by
  obtain ⟨S, a, ha, _, he⟩ := h
  rw [he]
  exact ContDiffAt.sum fun i hi => (ha i).smooth.smul contDiffAt_const

theorem pathApply_const {A B : Type} (K : A → B → ℝ) (hK : FiniteKernelRows K)
    (f : B → ℝ → Amb n) (a : A) (t : ℝ) (e : Amb n) (h : ∀ b, f b t = e) :
    pathApply K f a t = (∑' b, K a b) • e := by
  let S := (hK a).toFinset
  have hz (b : B) (hb : b ∉ S) : K a b = 0 := by
    by_contra h
    exact hb ((Set.Finite.mem_toFinset (hK a)).mpr h)
  rw [pathApply, tsum_eq_sum (s := S) (fun b hb => by simp [hz b hb]),
    tsum_eq_sum (s := S) hz, Finset.sum_smul]
  simp only [h]

namespace FormalInput

variable [AddCommGroup X] [AddCommGroup X'] (I : SigmaModel.FormalInput X X')
  (φ : Leg X X' → Amb n)

omit [AddCommGroup X] [AddCommGroup X'] in
theorem pathOut_zero (Y : X') : pathOut φ Y 0 = φ Leg.pole := by
  simp [pathOut]

/-- The two energy row families kill constants and the block averages have mass one. -/
structure FieldMass : Prop where
  rows : ∀ r, (∑' x, I.rows r x) = 0
  rows' : ∀ r, (∑' Y, I.rows' r Y) = 0
  avg : I.AvgOne

variable (hS : FiniteFieldStencils I) (hM : FieldMass I)

include hS hM in
theorem pathMean_zero (x : X) : pathMean I φ x 0 = 0 := by
  have hr (x : X) : pathRef I φ x 0 = φ Leg.pole := pathOut_zero φ _
  have hd (r : RowOf X') : pathDual I φ r 0 = 0 := by
    unfold pathDual
    rw [pathApply_const _ hS.rows' _ r 0 _ (pathOut_zero φ), hM.rows']
    simp
  have hc (h : RowOf X ⊕ X') : pathCarry I φ h 0 = 0 := by
    unfold pathCarry
    simp [pathApply, hd]
  have hf (r : RowOf X) : pathApply I.rows (pathRef I φ) r 0 = 0 := by
    rw [pathApply_const _ hS.rows _ r 0 _ hr, hM.rows]
    simp
  have ho (r : RowOf X ⊕ X') : pathOffset I φ r 0 = 0 := by
    cases r <;> simp [pathOffset, pathPhysicalAt, hf, hc]
  simp [pathMean, pathApply, ho, SigmaModel.tang]

include hS hM in
theorem pathChart_zero (x : X) : pathChart I φ x 0 = 0 := by
  simp [pathChart, pathMean_zero I φ hS hM]

variable (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hS hM he ht in
theorem chart_norm_orders (x : X) (j : ℕ) (hj : j < 2) :
    iteratedDeriv j (fun t => inner ℝ (pathChart I φ x t) (pathChart I φ x t)) 0 = 0 := by
  have hC := (pathChart_taylor I φ hS he ht x).contDiffAt
  have hCd := hC.differentiableAt (by norm_num)
  interval_cases j
  · simp [pathChart_zero I φ hS hM]
  · rw [iteratedDeriv_one, deriv_inner_apply ℝ hCd hCd]
    simp [pathChart_zero I φ hS hM]

include hS hM in
theorem pathFineSpin_zero (x : X) : pathFineSpin I φ x 0 = φ Leg.pole := by
  simp [pathFineSpin, pathChart_zero I φ hS hM, pathRef, pathOut_zero]

include he ht in
theorem pathRef_unit (x : X) :
    ∀ᶠ t in 𝓝 0, inner ℝ (pathRef I φ x t) (pathRef I φ x t) = 1 := by
  let Y := I.parent x
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ 1 - t ^ 2 *
      inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)) := by
    exact (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t ^ 2 *
      inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y))) 0).eventually
        (le_mem_nhds (by norm_num))
  filter_upwards [hpos] with t ht'
  change inner ℝ (pathOut φ Y t) (pathOut φ Y t) = 1
  have hcross : inner ℝ (φ (Leg.out Y)) (φ Leg.pole) = 0 := by
    rw [real_inner_comm, ht]
  simp only [pathOut, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he, ht Y, hcross, mul_zero, add_zero, zero_add, mul_one]
  nlinarith [Real.sq_sqrt ht']

private theorem tang_inner_zero (e v : Amb n) (he : inner ℝ e e = 1) :
    inner ℝ e (SigmaModel.tang e v) = 0 := by
  rw [SigmaModel.tang, inner_sub_right, real_inner_smul_right, he, mul_one, sub_self]

include he ht in
theorem pathChart_tangent (x : X) :
    ∀ᶠ t in 𝓝 0, inner ℝ (pathRef I φ x t) (pathChart I φ x t) = 0 := by
  filter_upwards [pathRef_unit I φ he ht x] with t hu
  unfold pathChart pathMean
  rw [inner_add_right, inner_neg_right, real_inner_smul_right,
    tang_inner_zero _ _ hu, tang_inner_zero _ _ hu]
  simp

include hS hM he ht in
theorem pathFineSpin_unit (x : X) :
    ∀ᶠ t in 𝓝 0, inner ℝ (pathFineSpin I φ x t) (pathFineSpin I φ x t) = 1 := by
  have hC := (pathChart_taylor I φ hS he ht x).contDiffAt
  have hnorm : ∀ᶠ t in 𝓝 0, 0 ≤ 1 - inner ℝ (pathChart I φ x t) (pathChart I φ x t) := by
    have hc : ContinuousAt (fun t => 1 -
        inner ℝ (pathChart I φ x t) (pathChart I φ x t)) 0 :=
      continuousAt_const.sub (hC.continuousAt.inner hC.continuousAt)
    exact hc.eventually (le_mem_nhds (by simp [pathChart_zero I φ hS hM]))
  filter_upwards [pathRef_unit I φ he ht x, pathChart_tangent I φ he ht x, hnorm]
    with t hu htan hnorm
  have htan' : inner ℝ (pathChart I φ x t) (pathRef I φ x t) = 0 := by
    rw [real_inner_comm, htan]
  simp only [pathFineSpin, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hu, htan, htan', mul_zero, add_zero, zero_add, mul_one]
  nlinarith [Real.sq_sqrt hnorm]

include hS hM he ht in
theorem fineSpin_tangent_deriv (x : X) :
    inner ℝ (φ Leg.pole) (deriv (pathFineSpin I φ x) 0) = 0 := by
  have hq := (pathFineSpin_taylor I φ hS he ht x
    (chart_norm_orders I φ hS hM he ht x)).contDiffAt
  have hqd := hq.differentiableAt (by norm_num)
  have heq : (fun t => inner ℝ (pathFineSpin I φ x t) (pathFineSpin I φ x t)) =ᶠ[𝓝 0]
      (fun _ => 1) := pathFineSpin_unit I φ hS hM he ht x
  have h := heq.deriv_eq
  rw [deriv_inner_apply ℝ hqd hqd, pathFineSpin_zero I φ hS hM x] at h
  simp only [deriv_const] at h
  have hc : inner ℝ (deriv (pathFineSpin I φ x) 0) (φ Leg.pole) =
      inner ℝ (φ Leg.pole) (deriv (pathFineSpin I φ x) 0) := real_inner_comm _ _
  linarith only [h,hc]

include hS hM in
theorem pathBlockMean_zero (Y : X') : pathBlockMean I φ Y 0 = φ Leg.pole := by
  unfold pathBlockMean
  rw [pathApply_const _ hS.avg _ Y 0 _ (pathFineSpin_zero I φ hS hM),
    (hM.avg Y).tsum_eq]
  simp

include hS hM he ht in
theorem blockMean_norm_orders (Y : X') (j : ℕ) (hj : j < 2) :
    iteratedDeriv j (fun t => 1 -
      inner ℝ (pathBlockMean I φ Y t) (pathBlockMean I φ Y t)) 0 = 0 := by
  let S := (hS.avg Y).toFinset
  have hzero (x : X) (hx : x ∉ S) : I.ops.avg Y x = 0 := by
    by_contra h
    exact hx ((Set.Finite.mem_toFinset (hS.avg Y)).mpr h)
  have hf (x : X) := (pathFineSpin_taylor I φ hS he ht x
    (chart_norm_orders I φ hS hM he ht x)).contDiffAt
  have ha (x : X) := (hf x).differentiableAt (by norm_num : (7 : WithTop ℕ∞) ≠ 0)
  have heq : pathBlockMean I φ Y =
      fun t => ∑ x ∈ S, I.ops.avg Y x • pathFineSpin I φ x t := by
    funext t
    exact tsum_eq_sum fun x hx => by simp [hzero x hx]
  have hM' : HasDerivAt (pathBlockMean I φ Y)
      (∑ x ∈ S, I.ops.avg Y x • deriv (pathFineSpin I φ x) 0) 0 := by
    rw [heq]
    have hh := HasDerivAt.sum (u := S) fun x _ => (ha x).hasDerivAt.const_smul (I.ops.avg Y x)
    have he : (∑ i ∈ S, I.ops.avg Y i • pathFineSpin I φ i) =
        fun t => ∑ i ∈ S, I.ops.avg Y i • pathFineSpin I φ i t := by
      funext t
      rw [Finset.sum_apply]
      rfl
    rwa [he] at hh
  have hderiv : inner ℝ (φ Leg.pole) (deriv (pathBlockMean I φ Y) 0) = 0 := by
    rw [hM'.deriv, inner_sum]
    simp [real_inner_smul_right, fineSpin_tangent_deriv I φ hS hM he ht]
  interval_cases j
  · rw [iteratedDeriv_zero, pathBlockMean_zero I φ hS hM, he, sub_self]
  · rw [iteratedDeriv_one, deriv_const_sub,
      deriv_inner_apply ℝ hM'.differentiableAt hM'.differentiableAt,
      pathBlockMean_zero I φ hS hM]
    have hd' : inner ℝ (deriv (pathBlockMean I φ Y) 0) (φ Leg.pole) = 0 := by
      rw [real_inner_comm, hderiv]
    simp [hderiv, hd']

end FormalInput

end SigmaModel.LowExpansionAux

