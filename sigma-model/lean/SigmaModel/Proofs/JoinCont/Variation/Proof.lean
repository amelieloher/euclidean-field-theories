module

public import SigmaModel.Statements.JoinCont.Variation
public import SigmaModel.Proofs.Join.Variation.Calculus
public import SigmaModel.Proofs.JoinCont.Variation.Jet
public import SigmaModel.Proofs.JoinCont.Variation.Sphere

/-!
# JoinContVariation (A5, P2:L4162–4171 replaced)

The squared spatial derivative of each compensated step is an explicit rational function of
the time. Its first two derivatives at zero give the generator, the squared first derivatives
on the cutoff plateau and the regularized root estimate.
-/

public section

namespace SigmaModel

open JoinContVariationJet JoinContVariationSphere
open scoped Topology

namespace JoinContVariation

/-- A unit field has velocities tangent to the sphere. -/
private theorem inner_fderiv_eq_zero {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v)
    {x : E2} (hx : x ∈ joinContRegion R) (d : E2) :
    inner ℝ (v x) (fderiv ℝ v x d) = 0 := by
  have hn : joinContRegion R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have hdv : DifferentiableAt ℝ v x :=
    (hv.1.contDiffAt hn).differentiableAt (by norm_num)
  have h1 := hdv.hasFDerivAt.inner ℝ hdv.hasFDerivAt
  have he : (fun y => inner ℝ (v y) (v y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hn] with y hy
    rw [real_inner_self_eq_norm_sq, hv.2 y hy, one_pow]
  have h2 := DFunLike.congr_fun
    (h1.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he)) d
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply] at h2
  rw [real_inner_comm (v x) (fderiv ℝ v x d)] at h2
  linarith

/-- The squared spatial derivative of one step, as a function of the time. -/
private theorem norm_sq_fderiv_step {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v)
    (c : Sph 3) {χ : E2 → ℝ} (hχ : ContDiff ℝ 2 χ) {x : E2} (hx : x ∈ joinContRegion R)
    (d : E2) (a : Fin 3) (τ : ℝ) :
    ‖fderiv ℝ (joinContStep v c χ a τ) x d‖ ^ 2 =
      speedSq (v x) (χ x • vec c (v x) a) ((χ x ^ 2 / 2) • drift c (v x))
        (fderiv ℝ v x d)
        (fderiv ℝ χ x d • vec c (v x) a + χ x • vecD c (v x) (fderiv ℝ v x d) a)
        ((χ x * fderiv ℝ χ x d) • drift c (v x) +
          (χ x ^ 2 / 2) • driftD c (v x) (fderiv ℝ v x d)) τ := by
  have hn : joinContRegion R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have hdv : DifferentiableAt ℝ v x :=
    (hv.1.contDiffAt hn).differentiableAt (by norm_num)
  have hdχ : DifferentiableAt ℝ χ x := hχ.contDiffAt.differentiableAt (by norm_num)
  let raw : E2 → Amb 3 := fun y =>
    v y + (τ * χ y) • vec c (v y) a + (τ ^ 2 * χ y ^ 2 / 2) • drift c (v y)
  have hraw0 : raw x = v x + τ • (χ x • vec c (v x) a) +
      τ ^ 2 • ((χ x ^ 2 / 2) • drift c (v x)) := by
    simp only [raw]
    module
  have hne : raw x ≠ 0 := by
    have hw : ‖v x‖ = 1 := hv.2 x hx
    rw [hraw0]
    apply position_ne_zero hw
    · rw [real_inner_smul_right, inner_vec c hw, mul_zero]
    · rw [real_inner_smul_right, inner_drift c hw, mul_zero]
  have hdraw : DifferentiableAt ℝ raw x :=
    (hdv.add (((differentiableAt_const τ).mul hdχ).smul (differentiableAt_vec c a hdv))).add
      ((((differentiableAt_const (τ ^ 2)).mul (hdχ.pow 2)).mul_const _).smul
        (differentiableAt_drift c hdv))
  have heq : joinContStep v c χ a τ =ᶠ[𝓝 x] fun y => ‖raw y‖⁻¹ • raw y := by
    filter_upwards [hn] with y hy
    unfold joinContStep
    rw [dite_eq_left (hv.2 y hy), joinCurve_eq]
  have hdG : DifferentiableAt ℝ (fun y => ‖raw y‖⁻¹ • raw y) x :=
    ((hdraw.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hdraw
  have hγ : HasDerivAt (fun t : ℝ => v (x + t • d)) (fderiv ℝ v x d) 0 :=
    hdv.hasFDerivAt.hasLineDerivAt d
  have hk : HasDerivAt (fun t : ℝ => χ (x + t • d)) (fderiv ℝ χ x d) 0 :=
    hdχ.hasFDerivAt.hasLineDerivAt d
  have hg : HasDerivAt (fun t : ℝ => raw (x + t • d))
      (fderiv ℝ v x d +
        τ • (fderiv ℝ χ x d • vec c (v x) a + χ x • vecD c (v x) (fderiv ℝ v x d) a) +
        τ ^ 2 • ((χ x * fderiv ℝ χ x d) • drift c (v x) +
          (χ x ^ 2 / 2) • driftD c (v x) (fderiv ℝ v x d))) 0 := by
    have h := (hγ.add ((hk.const_mul τ).smul (hasDerivAt_vec (c := c) hγ a))).add
      ((((hk.pow 2).const_mul (τ ^ 2)).div_const 2).smul (hasDerivAt_drift (c := c) hγ))
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    module
  obtain ⟨q, hq, hqn⟩ := exists_hasDerivAt_normalize hg (by simpa using hne)
  have hline : HasDerivAt (fun t : ℝ => ‖raw (x + t • d)‖⁻¹ • raw (x + t • d))
      (fderiv ℝ (fun y => ‖raw y‖⁻¹ • raw y) x d) 0 :=
    hdG.hasFDerivAt.hasLineDerivAt d
  rw [heq.fderiv_eq, hline.unique hq, hqn]
  simp only [zero_smul, add_zero]
  rw [hraw0, speedSq_apply]

end JoinContVariation

open JoinContVariation in
/-- The spatial derivative identities and the root estimate for the compensated steps. -/
theorem JoinContVariation.proof : JoinContVariation.Stmt := by
  intro R v hv c χ hχ _ x hx d σ κ P f
  have hw : ‖v x‖ = 1 := hv.2 x hx
  have hu : inner ℝ (v x) (fderiv ℝ v x d) = 0 := inner_fderiv_eq_zero hv hx d
  let u := fderiv ℝ v x d
  let r1 := fun a => χ x • vec c (v x) a
  let r2 := (χ x ^ 2 / 2) • drift c (v x)
  let s1 := fun a => κ • vec c (v x) a + χ x • vecD c (v x) u a
  let s2 := (χ x * κ) • drift c (v x) + (χ x ^ 2 / 2) • driftD c (v x) u
  have hf (a : Fin 3) : f a = speedSq (v x) (r1 a) r2 u (s1 a) s2 :=
    funext fun τ => norm_sq_fderiv_step hv c hχ hx d a τ
  have hjet (a : Fin 3) := speedSq_jet (r0 := v x) (r1 := r1 a) (r2 := r2) (s0 := u)
    (s1 := s1 a) (s2 := s2) hw
    (by simp only [r1, real_inner_smul_right, inner_vec c hw, mul_zero])
    (by simp only [r2, real_inner_smul_right, inner_drift c hw, mul_zero]) hu
    (by
      simp only [r1, s1, inner_add_right, real_inner_smul_right, real_inner_smul_left,
        inner_vec c hw, mul_zero, zero_add, ← mul_add]
      rw [inner_vecD_add c hw hu, mul_zero])
  have h2 (a : Fin 3) : deriv (deriv (f a)) 0 =
      2 * (‖s1 a‖ ^ 2 + 2 * inner ℝ u s2 - ‖u‖ ^ 2 * ‖r1 a‖ ^ 2) := by
    rw [hf]
    exact (hjet a).2.2.2
  have hgen : ∑ a : Fin 3, (‖s1 a‖ ^ 2 + 2 * inner ℝ u s2 - ‖u‖ ^ 2 * ‖r1 a‖ ^ 2) =
      κ ^ 2 * (2 * σ + σ ^ 2) :=
    generator_sum c hw hu (χ x) κ
  have hsum : joinSecond f = 2 * (κ ^ 2 * (2 * σ + σ ^ 2)) := by
    rw [joinSecond, ← hgen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => h2 a
  refine ⟨?_, fun h1 hκ => ?_⟩
  · have hhalf (a : Fin 3) :
        deriv (deriv (fun τ => f a τ / 2)) 0 = deriv (deriv (f a)) 0 / 2 := by
      have h : deriv (fun τ => f a τ / 2) = fun τ => deriv (f a) τ / 2 :=
        funext fun τ => deriv_div_const _
      rw [h, deriv_div_const]
    rw [joinSecond]
    simp only [hhalf]
    rw [← Finset.sum_div, ← joinSecond, hsum]
    ring
  have hzero : joinSecond f = 0 := by
    rw [hsum, hκ]
    ring
  have hfirst (a : Fin 3) : deriv (f a) 0 = 2 * inner ℝ u (vecD c (v x) u a) := by
    have hs : s1 a = vecD c (v x) u a := by
      simp only [s1, hκ, h1, zero_smul, one_smul, zero_add]
    rw [hf, (hjet a).2.2.1, hs]
  have hsq : ∑ a : Fin 3, (deriv (f a) 0) ^ 2 = 4 * P ^ 2 := by
    simp only [hfirst]
    exact square_sum c hw hu
  refine ⟨hzero, hsq, fun η hη => ?_⟩
  have hroot (a : Fin 3) : deriv (deriv (fun τ => Real.sqrt (f a τ + η))) 0 =
      deriv (deriv (f a)) 0 / (2 * Real.sqrt (P + η)) -
        (deriv (f a) 0) ^ 2 / (4 * Real.sqrt (P + η) ^ 3) := by
    have hs : ContDiff ℝ (1 + 1) (fun τ => f a τ + η) := by
      rw [one_add_one_eq_two, hf]
      exact (hjet a).1.add contDiff_const
    have h0 : f a 0 = P := by
      rw [hf]
      exact (hjet a).2.1
    have hder : deriv (fun τ => f a τ + η) = deriv (f a) :=
      funext fun τ => deriv_add_const _
    have hpos (τ : ℝ) : 0 < f a τ + η := add_pos_of_nonneg_of_pos (sq_nonneg _) hη
    rw [JoinVariationTools.deriv_sqrt_second
      ((contDiff_succ_iff_deriv.mp hs).1)
      ((contDiff_succ_iff_deriv.mp hs).2.2.differentiable one_ne_zero 0) hpos, hder, h0]
  rw [joinSecond]
  simp only [hroot]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← joinSecond, hzero, hsq,
    zero_div, zero_sub, ← neg_div]
  exact root_bound P η (sq_nonneg _) hη

end SigmaModel
