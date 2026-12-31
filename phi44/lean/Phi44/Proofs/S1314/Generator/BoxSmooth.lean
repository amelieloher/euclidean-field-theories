module

public import Phi44.Proofs.S1314.Generator.BoxFlow
public import Mathlib.Topology.ContinuousMap.Compact
import Phi44.Proofs.S1314.Generator.CubicBounds
import Phi44.Proofs.S1314.Generator.VariationalBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smooth dependence of the zero-exterior box trajectory on its initial spins
for every fixed continuous driver, as used in paper line 4493. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff NNReal Topology InnerProductSpace

namespace Phi44.Proofs.Generator

private def coord (S : Finset Site) (x : S) : BoxE S →L[ℝ] ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) x

private def coordOrZero (S : Finset Site) (x : Site) : BoxE S →L[ℝ] ℝ :=
  if h : x ∈ S then coord S ⟨x, h⟩ else 0

private theorem coordOrZero_apply (S : Finset Site) (x : Site) (u : BoxE S) :
    coordOrZero S x u = extend S u x := by
  unfold coordOrZero extend
  split_ifs <;> rfl

private def boxLinearDrift (S : Finset Site) (m : ℝ) : BoxE S →L[ℝ] BoxE S :=
  ∑ x : S, ((∑ i : Fin 4, (coordOrZero S (x.val + unitVec i) + coordOrZero S (x.val - unitVec i) -
    2 • coord S x)) - m • coord S x).smulRight (EuclideanSpace.basisFun S ℝ x)

private theorem basis_apply (S : Finset Site) (x y : S) :
    EuclideanSpace.basisFun S ℝ x y = if y = x then 1 else 0 := by
  classical
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]

private theorem boxCubicDrift_apply (S : Finset Site) (m g : ℝ) (u : BoxE S) (x : S) :
    cubicDrift (boxLinearDrift S m) (coord S)
      (fun i => -g • EuclideanSpace.basisFun S ℝ i) u x =
      langevinDrift m g (extend S u) x := by
  classical
  unfold cubicDrift boxLinearDrift langevinDrift latticeLaplacian
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, basis_apply,
    extend, x.property, dite_true]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp only [ite_true, mul_one, sub_apply, smul_apply, sum_apply,
      add_apply, smul_eq_mul, coordOrZero_apply, coord, PiLp.proj_apply, extend]
    norm_num [nsmul_eq_mul]
    ring
  · intro j _ hj
    simp only [ite_eq_right (Ne.symm hj), mul_zero]
  · intro j _ hj
    simp only [ite_eq_right (Ne.symm hj), mul_zero]

/-- Initial spins mapped to the full trajectory on the time interval of length (T). -/
@[expose] public def boxPathOn (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (w : C(ℝ≥0, BoxE S)) (T : ℝ) (u : BoxE S) : C(Icc (0 : ℝ) T, BoxE S) :=
  ⟨fun s => WithLp.toLp 2 (fun i : S => boxPath S m g hg u w s i),
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun x : S => ((box_path_spec S m g hg u w).1 x).comp continuous_subtype_val)⟩

private theorem extend_boxPathOn (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (w : C(ℝ≥0, BoxE S)) (T : ℝ) (u : BoxE S) (t : Icc (0 : ℝ) T) :
    extend S (boxPathOn S m g hg w T u t) = boxPath S m g hg u w t := by
  funext x
  by_cases hx : x ∈ S
  · exact dite_eq_left hx
  · exact (dite_eq_right hx).trans ((box_path_spec S m g hg u w).2.2.1 _ _ hx).symm

private theorem boxPathOn_continuous (hwalk : WalkBounds.Stmt) (S : Finset Site) (m g : ℝ)
    (hg : 0 ≤ g) (w : C(ℝ≥0, BoxE S)) {T : ℝ} :
    Continuous (boxPathOn S m g hg w T) := by
  let X := boxPathOn S m g hg w T
  let B := Real.exp (|m| * T) * Real.exp (16 * T) * S.card
  have hB : 0 ≤ B := by positivity
  have hdiff (u v : BoxE S) (s : Icc (0 : ℝ) T) (x : S) :
      ‖(X u s - X v s) x‖ ≤ B * ‖u - v‖ := by
    let U := boxPath S m g hg u w
    let V := boxPath S m g hg v w
    have hu := box_path_spec S m g hg u w
    have hv := box_path_spec S m g hg v w
    have hnoise (y : Site) (hy : y ∈ S) (t : ℝ) (ht : 0 ≤ t) :
        U t y - U 0 y - (∫ r in (0 : ℝ)..t, langevinDrift m g (U r) y) =
        V t y - V 0 y - ∫ r in (0 : ℝ)..t, langevinDrift m g (V r) y := by
      have h₁ := hu.2.2.2 ⟨y, hy⟩ t ht
      have h₂ := hv.2.2.2 ⟨y, hy⟩ t ht
      change U t y = _ at h₁
      change V t y = _ at h₂
      rw [h₁, h₂, show U 0 = extend S u from hu.2.1, show V 0 = extend S v from hv.2.1]
      simp only [extend, hy, dite_true]
      abel
    have hsource (y : Site) (r : ℝ) : comparisonSource S m m U V r y = 0 := by
      have hterm (z : Site) : (if z ∈ S then 0 else |U r z| + |V r z|) = 0 := by
        split_ifs with hz
        · rfl
        · rw [show U r z = 0 from hu.2.2.1 r z hz, show V r z = 0 from hv.2.2.1 r z hz,
            abs_zero, add_zero]
      simp only [comparisonSource, sub_self, abs_zero, zero_mul, zero_add, hterm, Finset.sum_const_zero]
    have H := hwalk.1 m m g hg S U V hu.1 hv.1 hnoise s s.2.1 x x.property
    change |U s x - V s x| ≤ Real.exp (|m| * s) * ∑ y ∈ S,
      expTail s (siteDistOne x y) *
        (|U 0 y - V 0 y| + ∫ r in (0 : ℝ)..(s : ℝ), comparisonSource S m m U V r y) at H
    simp only [hsource, intervalIntegral.integral_zero, add_zero] at H
    have H' (y : Site) (hy : y ∈ S) : ‖U 0 y - V 0 y‖ ≤ ‖u - v‖ := by
      rw [show U 0 = extend S u from hu.2.1, show V 0 = extend S v from hv.2.1]
      simpa only [extend, hy, dite_true, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) (⟨y, hy⟩ : S)
    have hsum : (∑ y ∈ S, expTail s (siteDistOne x y) * |U 0 y - V 0 y|) ≤
        S.card * (Real.exp (16 * T) * ‖u - v‖) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro y hy
      have htail := expTail_le_geom s.2.1 (siteDistOne x y)
      have hgeom : (1 / 2 : ℝ) ^ siteDistOne x y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hx : Real.exp (16 * (s : ℝ)) ≤ Real.exp (16 * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.2.2 (by norm_num))
      exact mul_le_mul ((htail.trans (mul_le_of_le_one_right (Real.exp_nonneg _) hgeom)).trans hx)
        (H' y hy) (abs_nonneg _) (Real.exp_nonneg _)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    change |U s x - V s x| ≤ _
    exact H.trans ((mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left s.2.2 (abs_nonneg _))) (by positivity)).trans_eq (by unfold B; ring)))
  have hb (u v : BoxE S) (s : Icc (0 : ℝ) T) :
      ‖X u s - X v s‖ ≤ Real.sqrt S.card * B * ‖u - v‖ := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _ : S, (B * ‖u - v‖) ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hdiff u v s i) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_pow]; ring
  have hL : LipschitzWith (Real.sqrt S.card * B).toNNReal X := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    exact hb u v s
  exact hL.continuous

/-- The box driver restricted to the time interval, with its initial value subtracted. -/
@[expose] public def boxForcingOn {S : Finset Site}
    (w : C(ℝ≥0, BoxE S)) (T : ℝ) : C(Icc (0 : ℝ) T, BoxE S) :=
  ⟨fun s => w (s : ℝ).toNNReal - w 0,
    (w.continuous.comp (continuous_real_toNNReal.comp continuous_subtype_val)).sub continuous_const⟩

private theorem boxPathOn_integral (S : Finset Site) (m g : ℝ)
    (hg : 0 ≤ g) (w : C(ℝ≥0, BoxE S)) {T : ℝ} (hT : 0 ≤ T)
    (u : BoxE S) (s : Icc (0 : ℝ) T) :
    boxPathOn S m g hg w T u s = u + boxForcingOn w T s +
      ∫ r in (0 : ℝ)..(s : ℝ), cubicDrift (boxLinearDrift S m) (coord S)
        (fun i => -g • EuclideanSpace.basisFun S ℝ i)
        (boxPathOn S m g hg w T u (projIcc 0 T hT r)) := by
  let Y := boxPathOn S m g hg w T
  apply WithLp.ofLp_injective 2
  funext i
  let b (r : ℝ) := cubicDrift (boxLinearDrift S m) (coord S)
    (fun i => -g • EuclideanSpace.basisFun S ℝ i) (Y u (projIcc 0 T hT r))
  have hb : Continuous b := (cubicDrift_smooth _ _ _).continuous.comp
    ((Y u).continuous.comp continuous_projIcc)
  have hc := (coord S i).intervalIntegral_comp_comm (hb.intervalIntegrable (μ := volume) 0 s)
  change (∫ r in (0 : ℝ)..(s : ℝ), b r i) = (∫ r in (0 : ℝ)..(s : ℝ), b r) i at hc
  change boxPath S m g hg u w s i =
    u i + (w (s : ℝ).toNNReal i - w 0 i) + (∫ r in (0 : ℝ)..(s : ℝ), b r) i
  rw [← hc]
  have h := (box_path_spec S m g hg u w).2.2.2 i s s.2.1
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le s.2.1] at hr
  have hrt : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans s.2.2⟩
  change langevinDrift m g (boxPath S m g hg u w r) i = b r i
  dsimp only [b]
  rw [boxCubicDrift_apply, projIcc_of_mem hT hrt]
  rw [show extend S (Y u ⟨r, hrt⟩) = _ from extend_boxPathOn S m g hg w T u ⟨r, hrt⟩]

/-- Smooth dependence on the initial configuration as a map into continuous trajectories
on each finite time interval. -/
public theorem boxPathOn_smooth (hwalk : WalkBounds.Stmt) (S : Finset Site) (m g : ℝ)
    (hg : 0 ≤ g) (w : C(ℝ≥0, BoxE S)) {T : ℝ} (hT : 0 ≤ T) :
    ContDiff ℝ ∞ (boxPathOn S m g hg w T) :=
  cubic_integral_ode_smooth hT (boxLinearDrift S m) (coord S)
    (fun i => -g • EuclideanSpace.basisFun S ℝ i) (boxForcingOn w T)
    (boxPathOn S m g hg w T) (boxPathOn_continuous hwalk S m g hg w)
    (boxPathOn_integral S m g hg w hT)

/-- On a bounded time interval the first variation is uniformly bounded. The second
variation is bounded by a linear function of the initial norm and a cubic function
of the forcing norm. -/
public theorem box_variation_bounds (hwalk : WalkBounds.Stmt) (S : Finset Site) (m g : ℝ)
    (hg : 0 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : C(ℝ≥0, BoxE S)) (x u v : BoxE S) (s : Icc (0 : ℝ) T),
      ‖fderiv ℝ (boxPathOn S m g hg w T) x u s‖ ≤ C * ‖u‖ ∧
      ‖fderiv ℝ (fun y => fderiv ℝ (boxPathOn S m g hg w T) y u) x v s‖ ≤
        C * (1 + ‖x‖ + ‖boxForcingOn w T‖ ^ 3) * ‖u‖ * ‖v‖ := by
  let L := boxLinearDrift S m
  let a (i : S) := -g • EuclideanSpace.basisFun S ℝ i
  let b := cubicDrift L (coord S) a
  let B := liftCubicDrift (T := Icc (0 : ℝ) T) L (coord S) a
  let K := ‖L‖
  let A := ∑ i, ‖coord S i‖ ^ 3 * ‖a i‖
  let H := Real.exp ((2 * K + 1) * T / 2)
  let D := 1 + H * (1 + Real.sqrt T * (K + A))
  let C := 1 + H + H ^ 3 * Real.sqrt T * (6 * A * D)
  have hK : 0 ≤ K := norm_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hH : 0 < H := Real.exp_pos _
  have hD : 0 ≤ D := add_nonneg zero_le_one
    (mul_nonneg hH.le (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hK hA))))
  have hA₆ : 0 ≤ 6 * A := mul_nonneg (by norm_num) hA
  have hTail : 0 ≤ H ^ 3 * Real.sqrt T * (6 * A * D) :=
    mul_nonneg (mul_nonneg (pow_nonneg hH.le _) (Real.sqrt_nonneg _)) (mul_nonneg hA₆ hD)
  have hC : 0 < C := by dsimp only [C]; linarith only [hTail, hH]
  refine ⟨C, hC, fun w x u v s => ?_⟩
  let Y := boxPathOn S m g hg w T
  let W := boxForcingOn w T
  have hY := boxPathOn_smooth hwalk S m g hg w hT
  have hB := liftCubicDrift_smooth (T := Icc (0 : ℝ) T) L (coord S) a
  have hb := cubicDrift_smooth L (coord S) a
  have hB₁ := fderiv_liftCubicDrift (T := Icc (0 : ℝ) T) L (coord S) a
  have he (z : BoxE S) (t : Icc (0 : ℝ) T) :
      Y z t = z + W t + ∫ r in (0 : ℝ)..(t : ℝ), B (Y z) (projIcc 0 T hT r) := by
    simpa only [B, liftCubicDrift_apply] using boxPathOn_integral S m g hg w hT z t
  have hk (p q : BoxE S) : ⟪q, fderiv ℝ b p q⟫_ℝ ≤ K * ‖q‖ ^ 2 :=
    cubic_one_sided_derivative L g hg p q
  have hX : ‖Y x‖ ≤ D * (1 + ‖x‖ + ‖W‖ ^ 3) :=
    forced_path_cubic_bound hT (hb.differentiable (by simp)) W (Y x) x
      (boxPathOn_integral S m g hg w hT x) hK hA hk (cubic_drift_bound L (coord S) a)
  have h₁ := first_variation_bound hT hB hb hY W hB₁ he hK hk x u s
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)), ?_⟩
  · dsimp only [C]
    linarith only [hTail]
  let M := 6 * A * (D * (1 + ‖x‖ + ‖W‖ ^ 3))
  have hR : 0 ≤ 1 + ‖x‖ + ‖W‖ ^ 3 :=
    add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  have hM : 0 ≤ M := mul_nonneg hA₆ (mul_nonneg hD hR)
  have hm (r : Icc (0 : ℝ) T) : ‖fderiv ℝ (fderiv ℝ b) (Y x r)‖ ≤ M := by
    refine (cubic_second_derivative_bound L (coord S) a (Y x r)).trans ?_
    simp_rw [mul_assoc (6 : ℝ)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm (Y x) r).trans hX)
      hA₆
  have h₂ := second_variation_bound hT hB hb hY W hB₁ he hK hM hk x u v hm s
  refine h₂.trans ?_
  change H ^ 3 * Real.sqrt T * M * ‖u‖ * ‖v‖ ≤ C * (1 + ‖x‖ + ‖W‖ ^ 3) * ‖u‖ * ‖v‖
  rw [show H ^ 3 * Real.sqrt T * M = (H ^ 3 * Real.sqrt T * (6 * A * D)) *
    (1 + ‖x‖ + ‖W‖ ^ 3) by unfold M; ring]
  have hC' : H ^ 3 * Real.sqrt T * (6 * A * D) ≤ C := by
    dsimp only [C]
    linarith only [hH]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hR) (norm_nonneg _))
    (norm_nonneg _)

end Phi44.Proofs.Generator
