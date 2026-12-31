module

public import Phi44.Proofs.S1314.Generator.Boundary
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.ForcedGlobal
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The finite-dimensional zero-exterior flow used at paper line 4493. -/

noncomputable section

open MeasureTheory Set Filter
open InnerProductSpace
open scoped Gradient Matrix ContDiff InnerProductSpace Topology NNReal

namespace Phi44.Proofs.Generator

/-- Euclidean coordinates for a finite set of spins. -/
public abbrev BoxE (S : Finset Site) := EuclideanSpace ℝ S

/-- A box configuration viewed as a field with zero exterior spins. -/
@[expose] public def extend (S : Finset Site) (u : BoxE S) : Field :=
  fun x => if h : x ∈ S then u ⟨x, h⟩ else 0

private def adjacency (S : Finset Site) : Matrix S S ℝ :=
  fun x y => ∑ i : Fin 4,
    ((if y.val = x.val + unitVec i then 1 else 0) +
      (if y.val = x.val - unitVec i then 1 else 0))

private theorem adjacency_transpose (S : Finset Site) :
    (adjacency S).conjTranspose = adjacency S := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, adjacency]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show x.val = y.val + unitVec i ↔ y.val = x.val - unitVec i by
    exact ⟨fun h => eq_sub_iff_add_eq.mpr h.symm, fun h => (eq_sub_iff_add_eq.mp h).symm⟩]
  simp only [show x.val = y.val - unitVec i ↔ y.val = x.val + unitVec i by
    exact ⟨fun h => (eq_sub_iff_add_eq.mp h).symm, fun h => eq_sub_iff_add_eq.mpr h.symm⟩]
  exact add_comm _ _

private def adj (S : Finset Site) : BoxE S →L[ℝ] BoxE S :=
  (adjacency S).toEuclideanLin.toContinuousLinearMap

private theorem adj_inner (S : Finset Site) (u v : BoxE S) :
    ⟪adj S u, v⟫_ℝ = ⟪u, adj S v⟫_ℝ := by
  have he := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (adjacency S)
  rw [adjacency_transpose] at he
  change ⟪(adjacency S).toEuclideanLin u, v⟫_ℝ =
    ⟪u, (adjacency S).toEuclideanLin v⟫_ℝ
  rw [← LinearMap.adjoint_inner_left, ← he]

private theorem sum_pick (S : Finset Site) (u : BoxE S) (z : Site) :
    (∑ y : S, if y.val = z then u y else 0) = extend S u z := by
  unfold extend
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨z, h⟩ (Finset.mem_univ _)]
    · simp only [ite_true]
    · intro w _ hw
      exact ite_eq_right (fun e => hw (Subtype.ext e))
  · apply Finset.sum_eq_zero
    intro y _
    have hne : y.val ≠ z := fun e => h (e ▸ y.property)
    simp only [hne, ite_false]

private theorem adj_apply (S : Finset Site) (u : BoxE S) (x : S) :
    adj S u x = ∑ i : Fin 4, (extend S u (x.val + unitVec i) + extend S u (x.val - unitVec i)) := by
  change (adjacency S *ᵥ WithLp.ofLp u) x = _
  simp only [Matrix.mulVec, dotProduct, adjacency, Finset.sum_mul, add_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, sum_pick]

private def potential (S : Finset Site) (m g : ℝ) (u : BoxE S) : ℝ :=
  (∑ x : S, ((8 + m) / 2 * u x ^ 2 + g / 4 * u x ^ 4)) - 1 / 2 * ⟪u, adj S u⟫_ℝ

private def force (S : Finset Site) (m g : ℝ) (u : BoxE S) : BoxE S :=
  WithLp.toLp 2 (fun x => (8 + m) * u x + g * u x ^ 3) - adj S u

private theorem force_grad (S : Finset Site) (m g : ℝ) :
    ∇ (potential S m g) = force S m g := by
  apply gradient_eq
  intro u
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp (x : S) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : S => ℝ) 2 u x
  have h₁ := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (((hp x).pow 2).const_mul ((8 + m) / 2)).add (((hp x).pow 4).const_mul (g / 4))
  have h₂ := ((hasFDerivAt_id u).inner ℝ (adj S).hasFDerivAt).const_mul (1 / 2 : ℝ)
  convert h₁.sub h₂ using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  rw [toDual_apply_apply]
  have hadj : ⟪u, adj S v⟫_ℝ = ⟪v, adj S u⟫_ℝ :=
    (adj_inner S u v).symm.trans (real_inner_comm _ _)
  simp only [force, inner_sub_left, sub_apply, add_apply, smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, Nat.add_one_sub_one, pow_one,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, id_eq,
    ContinuousLinearMap.id_apply, hadj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ i : S, v.ofLp i * ((8 + m) * u.ofLp i + g * u.ofLp i ^ 3)) =
      ∑ i : S, ((8 + m) / 2 * (2 • u.ofLp i * v.ofLp i) +
        g / 4 * (4 • u.ofLp i ^ 3 * v.ofLp i)) := by
    exact Finset.sum_congr rfl fun i _ => by simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have ha : (∑ i : S, v.ofLp i * (adj S u).ofLp i) =
      ∑ i : S, (adj S u).ofLp i * v.ofLp i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum, ha]
  ring

private theorem potential_smooth (S : Finset Site) (m g : ℝ) :
    ContDiff ℝ 2 (potential S m g) := by
  unfold potential
  have hi : ContDiff ℝ 2 (fun u : BoxE S => ⟪u, adj S u⟫_ℝ) :=
    contDiff_id.inner ℝ (adj S).contDiff
  exact (by fun_prop : ContDiff ℝ 2 (fun u : BoxE S =>
    ∑ x : S, ((8 + m) / 2 * u x ^ 2 + g / 4 * u x ^ 4))).sub
      (contDiff_const.mul hi)

private def curvatureBound (S : Finset Site) (m : ℝ) : ℝ :=
  |8 + m| + ‖adj S‖

private theorem potential_hess (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u v : BoxE S) :
    -(curvatureBound S m) * ‖v‖ ^ 2 ≤
      ⟪v, TorusRev.Infra.HelfferSjostrand.hess (potential S m g) u v⟫_ℝ := by
  let d : BoxE S := WithLp.toLp 2 (fun x => ((8 + m) + 3 * g * u x ^ 2) * v x)
  have hc : ContDiff ℝ 1 (force S m g) := by
    unfold force
    refine (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)).sub (adj S).contDiff
    fun_prop
  have hd : HasDerivAt (fun r : ℝ => force S m g (u + r • v)) (d - adj S v) 0 := by
    have hline : HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hprod (i : S) :
        HasDerivAt (fun r : ℝ => (8 + m) * (u + r • v) i + g * (u + r • v) i ^ 3)
          (((8 + m) + 3 * g * u i ^ 2) * v i) 0 := by
      have hi := (PiLp.proj 2 (fun _ : S => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline
      have H := (hi.const_mul (8 + m)).add ((hi.pow 3).const_mul g)
      convert H using 1
      · rfl
      · simp only [Function.comp_apply, zero_smul, add_zero, PiLp.proj_apply,
          Nat.reduceSubDiff, Nat.cast_ofNat]
        ring
    have hf := hasDerivAt_pi.mpr hprod
    have he := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 hf
    exact he.sub ((adj S).hasFDerivAt.comp_hasDerivAt 0 hline)
  have hline : HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hD : HasFDerivAt (force S m g) (fderiv ℝ (force S m g) u) (u + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hc.differentiable one_ne_zero u).hasFDerivAt
  have hd' := hD.comp_hasDerivAt 0 hline
  have hd'' : fderiv ℝ (force S m g) u v = d - adj S v := hd'.deriv.symm.trans hd.deriv
  unfold TorusRev.Infra.HelfferSjostrand.hess
  rw [force_grad, hd'', inner_sub_right, curvatureBound]
  have hA : ⟪v, adj S v⟫_ℝ ≤ ‖adj S‖ * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖v‖ * ‖adj S v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖adj S‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((adj S).le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have hdiag : -|8 + m| * ‖v‖ ^ 2 ≤ ⟪v, d⟫_ℝ := by
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [RCLike.inner_apply, conj_trivial]
    change -|8 + m| * v i ^ 2 ≤ ((8 + m) + 3 * g * u i ^ 2) * v i * v i
    have hscalar : -|8 + m| ≤ (8 + m) + 3 * g * u i ^ 2 :=
      (neg_abs_le _).trans (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ ((8 + m) + 3 * g * u i ^ 2) * v i ^ 2 :=
        mul_le_mul_of_nonneg_right hscalar (sq_nonneg _)
      _ = _ := by ring
  linarith

private theorem force_eq (S : Finset Site) (m g : ℝ) (u : BoxE S) (x : S) :
    force S m g u x = -langevinDrift m g (extend S u) x := by
  simp only [force, PiLp.sub_apply]
  rw [adj_apply]
  have hx : extend S u x = u x := dite_eq_left x.property
  unfold langevinDrift latticeLaplacian
  simp only [hx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The box trajectory is the unique gradient-diffusion path extended by zero. -/
public def boxPath (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u : BoxE S) (w : C(ℝ≥0, BoxE S)) (t : ℝ) : Field :=
  extend S (TorusRev.Infra.gradientDiffusionPath (potential S m g) (potential_smooth S m g)
    (curvatureBound S m) (potential_hess S m g hg) u w t.toNNReal)

/-- Zero-exterior trajectories with continuous additive forcing satisfy the box equation. -/
public theorem box_path_spec (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u : BoxE S) (w : C(ℝ≥0, BoxE S)) :
    let X := boxPath S m g hg u w
    (∀ x, Continuous fun t => X t x) ∧ X 0 = extend S u ∧
      (∀ t x, x ∉ S → X t x = 0) ∧
      ∀ x : S, ∀ t : ℝ, 0 ≤ t →
        X t x = u x + (w t.toNNReal x - w 0 x) +
          ∫ r in (0 : ℝ)..t, langevinDrift m g (X r) x := by
  let Y := TorusRev.Infra.gradientDiffusionPath (potential S m g) (potential_smooth S m g)
    (curvatureBound S m) (potential_hess S m g hg) u w
  let X (t : ℝ) := extend S (Y t.toNNReal)
  dsimp only [boxPath]
  change (∀ x, Continuous fun t => X t x) ∧ X 0 = extend S u ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · simp only [X, extend, hx, dite_true]
      exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) ⟨x, hx⟩).continuous.comp
        (Y.continuous.comp continuous_real_toNNReal)
    · simpa only [X, extend, hx, dite_false] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · have hy := TorusRev.Infra.gradientDiffusionPath_apply (potential S m g) (potential_smooth S m g)
      (curvatureBound S m) (potential_hess S m g hg) u w 0
    change Y 0 = _ at hy
    simp only [sub_self, add_zero, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero] at hy
    rw [show X 0 = extend S (Y 0) by simp only [X, Real.toNNReal_zero], hy]
  · intro t x hx
    exact dite_eq_right hx
  · intro x t ht
    have hy := TorusRev.Infra.gradientDiffusionPath_apply (potential S m g) (potential_smooth S m g)
      (curvatureBound S m) (potential_hess S m g hg) u w t.toNNReal
    change Y t.toNNReal = _ at hy
    rw [Real.coe_toNNReal _ ht, force_grad] at hy
    have he := congrArg (fun z : BoxE S => z x) hy
    change Y t.toNNReal x = _ at he
    have hcf : Continuous (force S m g) := by
      unfold force
      fun_prop
    have hci : Continuous (fun r : ℝ => force S m g (Y r.toNNReal)) :=
      hcf.comp (Y.continuous.comp continuous_real_toNNReal)
    have hcomm := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) x).intervalIntegral_comp_comm
      (hci.intervalIntegrable (μ := volume) 0 t)
    change (∫ r in (0 : ℝ)..t, force S m g (Y r.toNNReal) x) =
      (∫ r in (0 : ℝ)..t, force S m g (Y r.toNNReal)) x at hcomm
    simp only [PiLp.sub_apply, PiLp.add_apply] at he
    rw [← hcomm] at he
    simpa only [X, extend, x.property, dite_true, force_eq, intervalIntegral.integral_neg,
      sub_neg_eq_add] using he

/-- The box flow is Lipschitz in one initial spin, with spatial decay. -/
public theorem box_path_coordinate_lipschitz (hwalk : WalkBounds.Stmt)
    (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u : BoxE S) (w : C(ℝ≥0, BoxE S)) (x y : S) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.exp (|m| * t) * expTail t (siteDistOne x y)).toNNReal
      (fun a : ℝ => boxPath S m g hg (u + a • EuclideanSpace.basisFun S ℝ y) w t x) := by
  let q : BoxE S := EuclideanSpace.basisFun S ℝ y
  let u' (a : ℝ) := u + a • q
  let X (a : ℝ) := boxPath S m g hg (u' a) w
  let M := Real.exp (|m| * t) * expTail t (siteDistOne x y)
  have hM : 0 ≤ M := by
    refine mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun k => ?_)
    split_ifs <;> positivity
  have he (z : S) : q z = if z = y then 1 else 0 := by
    simp [q, EuclideanSpace.basisFun_apply, eq_comm]
  have hzero (a : ℝ) : X a 0 = extend S (u' a) :=
    (box_path_spec S m g hg (u' a) w).2.1
  have hi (a b : ℝ) :
      ∀ z ≠ (y : Site), X a 0 z = X b 0 z := by
    intro z hzy
    rw [hzero a, hzero b]
    unfold extend
    split_ifs with hz
    · have hne : (⟨z, hz⟩ : S) ≠ y := fun h => hzy (congrArg Subtype.val h)
      simp only [u', PiLp.add_apply, PiLp.smul_apply, he, hne, ite_false, smul_zero, add_zero]
    · rfl
  have hs (a b : ℝ) : X a 0 y - X b 0 y = a - b := by
    rw [hzero a, hzero b]
    simp only [extend, y.property, dite_true, u', PiLp.add_apply, PiLp.smul_apply, he, ite_true,
      smul_eq_mul, mul_one]
    abel
  have hlip : LipschitzWith M.toNNReal (fun a : ℝ => X a t x) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have ha := box_path_spec S m g hg (u' a) w
    have hb := box_path_spec S m g hg (u' b) w
    have hnoise (z : Site) (hz : z ∈ S) (s : ℝ) (hs : 0 ≤ s) :
        X a s z - X a 0 z - ∫ r in (0 : ℝ)..s, langevinDrift m g (X a r) z =
          X b s z - X b 0 z - ∫ r in (0 : ℝ)..s, langevinDrift m g (X b r) z := by
      have hpath (c : ℝ) : X c s z = u' c ⟨z, hz⟩ +
          (w s.toNNReal ⟨z, hz⟩ - w 0 ⟨z, hz⟩) +
          ∫ r in (0 : ℝ)..s, langevinDrift m g (X c r) z :=
        (box_path_spec S m g hg (u' c) w).2.2.2 ⟨z, hz⟩ s hs
      rw [hpath a, hpath b, hzero a, hzero b]
      simp only [extend, hz, dite_true]
      abel
    have H := box_single_spin_comparison hwalk hg S (X a) (X b) ha.1 hb.1
      (fun s z hz => ⟨ha.2.2.1 s z hz, hb.2.2.1 s z hz⟩) hnoise y.property x.property
      (hi a b) ht
    rw [hs a b] at H
    simpa only [Real.dist_eq, Real.coe_toNNReal _ hM] using H
  exact hlip

/-- Evaluation of the box solution is continuous in the additive driver. -/
public theorem box_path_continuous_driver (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u : BoxE S) (t : ℝ) (x : S) : Continuous (fun w => boxPath S m g hg u w t x) := by
  have H := TorusRev.Infra.continuous_gradientDiffusionPath_eval (potential S m g)
    (potential_smooth S m g) (curvatureBound S m) (potential_hess S m g hg) t.toNNReal
  change Continuous (fun w => extend S
    (TorusRev.Infra.gradientDiffusionPath (potential S m g) (potential_smooth S m g)
      (curvatureBound S m) (potential_hess S m g hg) u w t.toNNReal) x)
  simp only [extend, x.property, dite_true]
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) x).continuous.comp
    (H.comp (continuous_const.prodMk continuous_id))

/-- Evaluation of the box solution is continuous in the initial configuration. -/
public theorem box_path_continuous_initial (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (w : C(ℝ≥0, BoxE S)) (t : ℝ) (x : S) : Continuous (fun u => boxPath S m g hg u w t x) := by
  have H := TorusRev.Infra.continuous_gradientDiffusionPath_eval (potential S m g)
    (potential_smooth S m g) (curvatureBound S m) (potential_hess S m g hg) t.toNNReal
  change Continuous (fun u => extend S
    (TorusRev.Infra.gradientDiffusionPath (potential S m g) (potential_smooth S m g)
      (curvatureBound S m) (potential_hess S m g hg) u w t.toNNReal) x)
  simp only [extend, x.property, dite_true]
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) x).continuous.comp
    (H.comp (continuous_id.prodMk continuous_const))

end Phi44.Proofs.Generator
