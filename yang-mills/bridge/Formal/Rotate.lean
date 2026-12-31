import Ambient
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Averaging a C¹ test over all vertex gauges. This produces invariant
tests with support in the saturation of a prescribed neighborhood.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter MeasureTheory Lattice Wilson RG
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

abbrev Vertices (G : Gauge) (m : Side) := Site m → G.El

def rotations (G : Gauge) (m : Side) : Measure (Vertices G m) :=
  Measure.pi (fun _ => G.probHaar)

variable {G : Gauge} {m : Side}

instance : IsProbabilityMeasure (rotations G m) := by unfold rotations; infer_instance

theorem continuous_gauge :
    Continuous (fun x : Vertices G m × Config G m => Lattice.gauge x.1 x.2) := by
  unfold Lattice.gauge
  fun_prop

theorem serial (u v : Vertices G m) (X : Config G m) :
    Lattice.gauge u (Lattice.gauge v X) = Lattice.gauge (u*v) X := by
  funext e
  simp [Lattice.gauge,mul_assoc]

theorem trivial (X : Config G m) : Lattice.gauge 1 X = X := by
  funext e
  simp [Lattice.gauge]

def rotate (u : Vertices G m) (A : Tangent G m) : Tangent G m :=
  WithLp.toLp 2 fun e => G.adjoint (u e.1) (A e)

theorem continuous_rotate :
    Continuous (fun x : Vertices G m × Tangent G m => rotate x.1 x.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Edge (Site m) => G.Color)).comp
  apply continuous_pi
  intro i
  have hc : Continuous G.colorMat := G.colorMat.continuous_of_finiteDimensional
  have hp : Continuous G.projectColor := G.projectColor.continuous_of_finiteDimensional
  change Continuous (fun x : Vertices G m × Tangent G m =>
    G.projectColor (G.conjugate (x.1 i.1) (G.colorMat (x.2 i))))
  apply hp.comp
  unfold Gauge.conjugate
  fun_prop

theorem rotate_pair (u : Vertices G m) (A B : Tangent G m) :
    ⟪rotate u⁻¹ B,A⟫_ℝ = ⟪B,rotate u A⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro e _
  let k := u e.1
  have iso (x y : G.Color) : ⟪G.adjoint k x,G.adjoint k y⟫_ℝ = ⟪x,y⟫_ℝ := by
    simp [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,← map_sub]
  change ⟪G.adjoint k⁻¹ (B e), A e⟫_ℝ = ⟪B e,G.adjoint k (A e)⟫_ℝ
  rw [← iso,← Gauge.adjoint_mul,mul_inv_cancel,Gauge.adjoint_one]

theorem shift_gauge (u : Vertices G m) (X : Config G m) (A : Tangent G m) (t : ℝ) :
    Lattice.gauge u (stepExp (t • A) * X) = stepExp (t • rotate u A) * Lattice.gauge u X := by
  funext e
  have he (k : G.El) (a : G.Color) : G.lieExp (G.adjoint k a) = k * G.lieExp a * k⁻¹ := by
    apply G.mat_injective
    simp only [Gauge.mat_mul,Gauge.mat_lieExp,Gauge.mat_adjoint,Gauge.exp_conjugate,Gauge.mat_inv]
    rfl
  change u e.1 * (G.lieExp (t • A e) * X e) * (u (e.1 + step e.2))⁻¹ =
    G.lieExp (t • G.adjoint (u e.1) (A e)) * (u e.1 * X e * (u (e.1 + step e.2))⁻¹)
  rw [← map_smul,he]
  simp [mul_assoc]

private lemma continuous_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config G m → Vertices G m → E} (h : Continuous (Function.uncurry F)) :
    Continuous (fun X => ∫ u, F X u ∂rotations G m) := by
  obtain ⟨C,hC⟩ := (isCompact_range h.norm).bddAbove
  refine continuous_of_dominated (fun X => ?_)
    (fun X => Eventually.of_forall fun u => hC ⟨(X,u),rfl⟩) (integrable_const C) ?_
  · exact (h.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall fun u => h.comp (continuous_id.prodMk continuous_const)

namespace Test

variable (P : Test G m)

private def rotated (X : Config G m) (u : Vertices G m) :=
  rotate u⁻¹ (P.d (Lattice.gauge u X))

private lemma orbitJoint : Continuous (fun x : Config G m × Vertices G m =>
    Lattice.gauge x.2 x.1) := by
  unfold Lattice.gauge
  fun_prop

private lemma joint : Continuous (Function.uncurry (rotated P)) := by
  let f (x : Config G m × Vertices G m) := (x.2⁻¹,P.d (Lattice.gauge x.2 x.1))
  have hf : Continuous f := continuous_snd.inv.prodMk (P.first.comp orbitJoint)
  exact (continuous_rotate (G:=G) (m:=m)).comp (f:=f) hf

private lemma orbit (X : Config G m) : Continuous (fun u => P.f (Lattice.gauge u X)) := by
  have ha : Continuous (fun t : Vertices G m => Lattice.gauge t X) :=
    (orbitJoint (G:=G) (m:=m)).comp (f:=fun t : Vertices G m => (X,t))
      (continuous_const.prodMk continuous_id)
  exact P.cont.comp ha

private lemma tangent (X : Config G m) (A : Tangent G m) :
    HasDerivAt (fun t : ℝ => ∫ u, P.f (Lattice.gauge u (stepExp (t • A) * X)) ∂rotations G m)
      ⟪∫ u, rotated P X u ∂rotations G m,A⟫_ℝ 0 := by
  let φ (Y : Config G m) (u : Vertices G m) := ⟪A,rotated P Y u⟫_ℝ
  have hφ : Continuous (Function.uncurry φ) := continuous_const.inner P.joint
  obtain ⟨C,hC⟩ := (isCompact_range hφ.norm).bddAbove
  rw [real_inner_comm]
  change HasDerivAt _ (innerSL ℝ A (∫ u, rotated P X u ∂rotations G m)) 0
  have hX : Continuous (rotated P X) := P.joint.comp
    (f:=fun u : Vertices G m => (X,u)) (continuous_const.prodMk continuous_id)
  have int : Integrable (rotated P X) (rotations G m) := integrable hX
  rw [← ContinuousLinearMap.integral_comp_comm _ int]
  let F (t : ℝ) (u : Vertices G m) := P.f (Lattice.gauge u (stepExp (t • A) * X))
  let D (t : ℝ) := φ (stepExp (t • A) * X)
  have he : D 0 = fun u => innerSL ℝ A (rotated P X u) := by simp [D,φ]
  have dc : Continuous (D 0) := hφ.comp
    (f:=fun u : Vertices G m => (stepExp ((0:ℝ) • A)*X,u)) (continuous_const.prodMk continuous_id)
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) Filter.univ_mem
    (Eventually.of_forall fun _ => (P.orbit _).aestronglyMeasurable)
    (integrable (P.orbit _))
    dc.aestronglyMeasurable
    (Eventually.of_forall fun u t _ => hC ⟨(stepExp (t • A)*X,u),rfl⟩)
    (integrable_const C) (Eventually.of_forall fun u t _ => ?_)).2
  simp only [F,D,φ,rotated,shift_gauge]
  rw [real_inner_comm,rotate_pair]
  exact P.shift (Lattice.gauge u X) (rotate u A) t

def average : Test G m where
  f X := ∫ u, P.f (Lattice.gauge u X) ∂rotations G m
  d X := ∫ u, rotated P X u ∂rotations G m
  cont := continuous_mean (F:=fun X u => P.f (Lattice.gauge u X)) (P.cont.comp orbitJoint)
  first := continuous_mean P.joint
  along := P.tangent

theorem invariant : GaugeInvariant P.average.f := by
  haveI : (rotations G m).IsMulRightInvariant := by unfold rotations; infer_instance
  intro v X
  simp only [average,serial]
  exact integral_mul_right_eq_self (μ:=rotations G m) (fun u => P.f (Lattice.gauge u X)) v

theorem average_pos {X : Config G m} (hp : 0 ≤ P.f) (he : P.f X ≠ 0) :
    0 < P.average.f X := by
  haveI : (rotations G m).IsOpenPosMeasure := by unfold rotations; infer_instance
  exact integral_pos_of_integrable_nonneg_nonzero (P.orbit X) (integrable (P.orbit X))
    (fun _ => hp _) (x:=1) (by rwa [trivial])

theorem average_nonneg (hp : 0 ≤ P.f) : 0 ≤ P.average.f :=
  fun _ => integral_nonneg (fun _ => hp _)

theorem average_support {X : Config G m} (h : P.average.f X ≠ 0) :
    ∃ k, P.f (Lattice.gauge k X) ≠ 0 := by
  by_contra! h'
  simp [average,h'] at h

end Test

#print axioms Test.invariant
#print axioms Test.average_support

end YM.HS.Weak
