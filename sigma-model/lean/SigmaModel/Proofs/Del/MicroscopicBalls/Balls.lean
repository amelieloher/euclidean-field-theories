module

public import SigmaModel.Proofs.Del.MicroscopicBalls.Fibre
public import SigmaModel.Defs.Grad.Cost
import SigmaModel.Proofs.Prob.BallPoincare.Proof
import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Averages over small product balls of a patch, for l.del.balls (P2:L3933–3937)

The product Poincaré inequality on a fibre, in terms of the tangential derivatives at the sites
of the patch, and the resulting bounds for averages over nearby balls. The constants do not
depend on the torus, the patch of at most `N` sites, the exterior or the function.
-/

public section

namespace SigmaModel.DelMicroscopicBalls

open Compact Del Grad MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal ContDiff

variable {R : ℕ} [NeZero R] (P : Finset (Site R R))

/-- The squared tangential gradient on the patch. -/
@[expose] noncomputable def siteSum (g : Spins R 3 → ℝ) (q : Spins R 3) : ℝ :=
  ∑ x ∈ P, siteDerivativeSq g q x

/-- Functions whose normalized ambient extension is smooth. -/
@[expose] def Smooth (g : Spins R 3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (normalizedExtension g) (ambientChart Set.univ)

theorem siteSum_nonneg (g : Spins R 3 → ℝ) (q : Spins R 3) : 0 ≤ siteSum P g q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem isOpen_univChart : IsOpen (ambientChart (Set.univ : Set (Spins R 3))) := by
  have h : ambientChart (Set.univ : Set (Spins R 3)) =
      ⋂ x : Site R R, {v : Site R R → Amb 3 | v x ≠ 0} := by
    ext v
    simp [ambientChart]
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_ne.preimage (continuous_apply x)

omit [NeZero R] in
private theorem mem_univChart (q : Spins R 3) :
    Bg.ambientConfig q ∈ ambientChart (Set.univ : Set (Spins R 3)) :=
  ⟨fun x => ne_zero_of_mem_unit_sphere (q x), mem_univ _⟩

omit [NeZero R] in
private theorem continuous_ambientSpins :
    Continuous (fun q : Spins R 3 => Bg.ambientConfig q) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

variable {g : Spins R 3 → ℝ}

theorem Smooth.continuous (hg : Smooth g) : Continuous g := by
  have h := hg.continuousOn.comp_continuous continuous_ambientSpins mem_univChart
  refine h.congr fun q => ?_
  exact CompactLocalCentres.normalizedExtension_coe g q

theorem Smooth.continuous_siteSum (hg : Smooth g) : Continuous (siteSum P g) := by
  have hd : Continuous (fun q : Spins R 3 => derivative g q) := by
    unfold derivative
    exact (hg.continuousOn_fderiv_of_isOpen isOpen_univChart (by simp)).comp_continuous
      continuous_ambientSpins mem_univChart
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ => ?_
  refine (hd.clm_apply ?_).pow 2
  have hx : Continuous (fun q : Spins R 3 => (q x : Amb 3)) :=
    continuous_subtype_val.comp (continuous_apply x)
  refine (continuous_single x).comp ?_
  unfold Bg.spinProj
  fun_prop

/-- The derivative along a tangent vector at one site. -/
private theorem sq_derivative_single_le (g : Spins R 3 → ℝ) (q : Spins R 3) (x : Site R R)
    (a : Amb 3) (ha : inner ℝ (q x : Amb 3) a = 0) :
    (derivative g q (Pi.single x a)) ^ 2 ≤ ‖a‖ ^ 2 * siteDerivativeSq g q x := by
  have hsum : ∑ j : Fin 3, a j • EuclideanSpace.single j (1 : ℝ) = a := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  have he : a = ∑ j : Fin 3, a j • Bg.spinProj (q x : Amb 3) (EuclideanSpace.single j 1) := by
    simp only [Bg.spinProj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have h0 : ∑ j : Fin 3, a j * inner ℝ (q x : Amb 3) (EuclideanSpace.single j (1 : ℝ)) =
        0 := by
      rw [← ha]
      conv_rhs => rw [← hsum]
      simp only [inner_sum, real_inner_smul_right]
    rw [h0, zero_smul, sub_zero, hsum]
  have hs : derivative g q (Pi.single x a) = ∑ j : Fin 3, a j *
      derivative g q (Pi.single x (Bg.spinProj (q x : Amb 3) (EuclideanSpace.single j 1))) := by
    conv_lhs => rw [he]
    have hp : ∀ v : Fin 3 → Amb 3, (Pi.single x (∑ j, v j) : Site R R → Amb 3) =
        ∑ j, Pi.single x (v j) := fun v =>
      map_sum (AddMonoidHom.single (fun _ : Site R R => Amb 3) x) v Finset.univ
    rw [hp, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.single_smul, map_smul, smul_eq_mul]
  rw [hs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem generator_tangent (p : Bg.RotPlane 3) (u : Amb 3) :
    inner ℝ u (Bg.planeGenerator p u) = 0 := by
  simp only [Bg.planeGenerator, Bg.spinGenerator, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right,
    real_inner_smul_right]
  rw [real_inner_comm u, real_inner_comm u]
  ring

private theorem generator_norm (p : Bg.RotPlane 3) (u : Amb 3) (hu : ‖u‖ = 1) :
    ‖Bg.planeGenerator p u‖ ≤ 2 := by
  have h : ∀ i j : Fin 3, ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) u •
      (EuclideanSpace.single j (1 : ℝ) : Amb 3)‖ ≤ 1 := by
    intro i j
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [PiLp.norm_single, norm_one, one_mul, hu]
  simp only [Bg.planeGenerator, Bg.spinGenerator, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith [h p.1.1 p.1.2, h p.1.2 p.1.1]

/-- The patch coordinates, completed by the exterior of `e`. -/
private noncomputable def lift (e : Spins R 3) (y : P → Amb 3) : Site R R → Amb 3 :=
  fun x => if h : x ∈ P then y ⟨x, h⟩ else e x

omit [NeZero R] in
private theorem lift_ambient (e : Spins R 3) (w : Config P 3) :
    lift P e (Bg.ambientConfig w) = Bg.ambientConfig (att P w e) := by
  funext x
  by_cases hx : x ∈ P <;> simp [lift, att, Bg.ambientConfig, hx]

private noncomputable def incl : (P → Amb 3) →L[ℝ] (Site R R → Amb 3) :=
  ContinuousLinearMap.pi fun x =>
    if h : x ∈ P then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P => Amb 3) ⟨x, h⟩ else 0

omit [NeZero R] in
private theorem incl_single (i : P) (a : Amb 3) :
    incl P (Pi.single i a) = Pi.single i.val a := by
  funext x
  by_cases hx : x ∈ P
  · by_cases hxi : x = i.val
    · subst hxi
      simp [incl, hx]
    · have : (⟨x, hx⟩ : P) ≠ i := fun h => hxi (congrArg Subtype.val h)
      simp [incl, hx, hxi, this]
  · have hxi : x ≠ i.val := fun h => hx (h ▸ i.property)
    simp [incl, hx, hxi]

omit [NeZero R] in
private theorem lift_eq (e : Spins R 3) :
    lift P e = fun z => lift P e 0 + incl P z := by
  funext z x
  by_cases hx : x ∈ P <;> simp [lift, incl, hx]

private theorem hasFDerivAt_lift (e : Spins R 3) (y : P → Amb 3) :
    HasFDerivAt (lift P e) (incl P) y := by
  rw [lift_eq P e]
  exact ((incl P).hasFDerivAt (x := y)).const_add (lift P e 0)

private theorem contDiff_lift (e : Spins R 3) : ContDiff ℝ 1 (lift P e) := by
  rw [lift_eq P e]
  exact contDiff_const.add (incl P).contDiff

private theorem rotation_le (hg : Smooth g) (e : Spins R 3) (w : Config P 3) :
    ∑ i : P, ∑ p : Bg.RotPlane 3, |Bg.rotDeriv i (Bg.planeGenerator p)
      (fun y => normalizedExtension g (lift P e y)) (Bg.ambientConfig w)| ^ 2 ≤
      12 * siteSum P g (att P w e) := by
  have hd : HasFDerivAt (fun y => normalizedExtension g (lift P e y))
      ((derivative g (att P w e)).comp (incl P)) (Bg.ambientConfig w) := by
    have h := ((hg.contDiffAt (isOpen_univChart.mem_nhds
      (mem_univChart (att P w e)))).differentiableAt (by simp)).hasFDerivAt
    rw [← lift_ambient P e w] at h
    have h' := h.comp (Bg.ambientConfig w) (hasFDerivAt_lift P e _)
    rw [lift_ambient] at h'
    exact h'
  have hb : ∀ (i : P) (p : Bg.RotPlane 3), |Bg.rotDeriv i (Bg.planeGenerator p)
      (fun y => normalizedExtension g (lift P e y)) (Bg.ambientConfig w)| ^ 2 ≤
      4 * siteDerivativeSq g (att P w e) i.val := by
    intro i p
    have hs : Bg.siteGenerator i (Bg.planeGenerator p) (Bg.ambientConfig w) =
        Pi.single i (Bg.planeGenerator p (w i : Amb 3)) := rfl
    have hv : att P w e i.val = w i := by simp [att, i.property]
    rw [Bg.rotDeriv, hd.fderiv, hs, ContinuousLinearMap.comp_apply, incl_single, sq_abs]
    refine (sq_derivative_single_le g _ _ _ (hv ▸ generator_tangent p _)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have := generator_norm p (w i : Amb 3) (by simp)
    nlinarith [norm_nonneg (Bg.planeGenerator p (w i : Amb 3))]
  have hc : Fintype.card (Bg.RotPlane 3) = 3 := by decide
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hb i p).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  rw [siteSum, ← Finset.sum_coe_sort P, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- Poincaré on a product ball of the patch, in tangential derivatives. -/
private theorem poincare (N : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s < 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (P : Finset (Site R R)), P.card ≤ N →
      ∀ (g : Spins R 3 → ℝ), Smooth g → ∀ (e : Spins R 3) (v : Config P 3),
      variance (fun w => g (att P w e)) (probProductBall v s) ≤
        C * ∫ w, siteSum P g (att P w e) ∂probProductBall v (3 * s) := by
  obtain ⟨C, hC, h⟩ := ProbProductBallPoincare.proof N s hs hs'
  refine ⟨C * 12, by positivity, fun R _ P hP g hg e v => ?_⟩
  obtain ⟨-, hprob, hvar⟩ := h P (by simpa using hP) v
    (fun y => normalizedExtension g (lift P e y)) (fun u _ => by
      have hc : ContDiffAt ℝ 1 (normalizedExtension g) (lift P e (Bg.ambientConfig u)) := by
        rw [lift_ambient]
        exact (hg.contDiffAt (isOpen_univChart.mem_nhds (mem_univChart _))).of_le
          (by exact_mod_cast le_top)
      exact hc.comp _ (contDiff_lift P e).contDiffAt)
  have he : (fun y => normalizedExtension g (lift P e y)) ∘ Bg.ambientConfig =
      fun w => g (att P w e) := by
    funext w
    change normalizedExtension g (lift P e (Bg.ambientConfig w)) = _
    rw [lift_ambient]
    exact CompactLocalCentres.normalizedExtension_coe g _
  rw [he] at hvar
  refine hvar.trans ?_
  rw [mul_assoc, ← integral_const_mul 12]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun w => by positivity) ?_ (ae_of_all _ fun w => rotation_le P hg e w)) hC.le
  have hc : Continuous (fun w : Config P 3 => 12 * siteSum P g (att P w e)) :=
    continuous_const.mul ((hg.continuous_siteSum P).comp
      ((continuous_att P).comp (continuous_id.prodMk continuous_const)))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sphere_ball_mass {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ x : Sph 3, κ ≤ (sphUnif 3).real (ball x r) := by
  classical
  have : (sphUnif 3).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set (Sph 3))) (half_pos hr)
  have h1 : ∀ y : Sph 3, (sphUnif 3).real (ball y (r / 2)) ≤ 1 := fun y => measureReal_le_one
  have h0 : ∀ y : Sph 3, 0 < (sphUnif 3).real (ball y (r / 2)) := fun y =>
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨y, mem_ball_self (half_pos hr)⟩).ne'
      (measure_ne_top _ _)
  refine ⟨∏ y ∈ ht.toFinset, (sphUnif 3).real (ball y (r / 2)),
    Finset.prod_pos fun y _ => h0 y,
    Finset.prod_le_one₀ (fun y _ => (h0 y).le) fun y _ => h1 y, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
  rw [← Finset.mul_prod_erase _ _ (ht.mem_toFinset.2 hy)]
  refine (mul_le_of_le_one_right (h0 y).le
    (Finset.prod_le_one₀ (fun z _ => (h0 z).le) fun z _ => h1 z)).trans ?_
  refine measureReal_mono (ball_subset_ball' ?_)
  rw [mem_ball, dist_comm] at hxy
  linarith

/-- The average over the product ball of radius `s` about `v`. -/
@[expose] noncomputable def avg {I : Type*} [Fintype I] (F : Config I 3 → ℝ) (v : Config I 3)
    (s : ℝ) : ℝ :=
  ((productUnif I 3).real (ball v s))⁻¹ * ∫ w in ball v s, F w ∂productUnif I 3

private theorem integral_probProductBall {I : Type*} [Fintype I] (F : Config I 3 → ℝ)
    (v : Config I 3) {s : ℝ} (hs : 0 < s) :
    ∫ w, F w ∂probProductBall v s = avg F v s := by
  have he : {w : Config I 3 | ∀ i, dist (w i) (v i) < s} = ball v s := by
    ext w
    simp [dist_pi_lt_iff hs]
  rw [probProductBall, SigmaModel.normalize, he, integral_smul_measure,
    Measure.restrict_apply_univ, ENNReal.toReal_inv, smul_eq_mul]
  rfl

private theorem sq_setIntegral_le {I : Type*} [Fintype I] {F : Config I 3 → ℝ}
    (hF : Continuous F) (B : Set (Config I 3)) (hB : 0 < (productUnif I 3).real B) :
    (((productUnif I 3).real B)⁻¹ * ∫ w in B, F w ∂productUnif I 3) ^ 2 ≤
      ((productUnif I 3).real B)⁻¹ * ∫ w in B, F w ^ 2 ∂productUnif I 3 := by
  set m := (productUnif I 3).real B with hm
  set a := m⁻¹ * ∫ w in B, F w ∂productUnif I 3 with ha
  have hi : ∀ G : Config I 3 → ℝ, Continuous G → IntegrableOn G B (productUnif I 3) :=
    fun G hG => (hG.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have h0 : 0 ≤ ∫ w in B, (F w - a) ^ 2 ∂productUnif I 3 :=
    integral_nonneg fun _ => sq_nonneg _
  have he : ∫ w in B, (F w - a) ^ 2 ∂productUnif I 3 =
      (∫ w in B, F w ^ 2 ∂productUnif I 3) - m * a ^ 2 := by
    have h2 : (fun w => (F w - a) ^ 2) = fun w => F w ^ 2 - 2 * a * F w + a ^ 2 := by
      funext w
      ring
    have h3 := hi (fun w => F w ^ 2 - 2 * a * F w) (by fun_prop)
    have h4 := hi (fun w => F w ^ 2) (by fun_prop)
    have h5 := hi (fun w => 2 * a * F w) (by fun_prop)
    rw [h2, integral_add h3 (hi _ continuous_const), integral_sub h4 h5, integral_const_mul,
      setIntegral_const, smul_eq_mul, ← hm]
    have h6 : ∫ w in B, F w ∂productUnif I 3 = m * a := by
      rw [ha, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    rw [h6]
    ring
  have h := mul_le_mul_of_nonneg_left (show m * a ^ 2 ≤ ∫ w in B, F w ^ 2 ∂productUnif I 3 by
    linarith) (inv_nonneg.2 hB.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul] at h

/-- The two ball estimates: the variance on one ball and the difference of the averages over
two nearby balls. -/
theorem ball_estimates (N : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 30) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℕ) [NeZero R] (P : Finset (Site R R)), P.card ≤ N →
      ∀ (g : Spins R 3 → ℝ), Smooth g → ∀ (e : Spins R 3),
      (∀ a : Config P 3,
        ∫ w in ball a r, (g (att P w e) - avg (fun w => g (att P w e)) a r) ^ 2
            ∂productUnif P 3 ≤
          A * ∫ w in ball a (3 * r), siteSum P g (att P w e) ∂productUnif P 3) ∧
      ∀ v v' : Config P 3, dist v v' ≤ r →
        (avg (fun w => g (att P w e)) v r - avg (fun w => g (att P w e)) v' r) ^ 2 ≤
          A * ∫ w in ball v (6 * r), siteSum P g (att P w e) ∂productUnif P 3 := by
  obtain ⟨κ, hκ, hκ1, hmass⟩ := sphere_ball_mass hr
  obtain ⟨C₁, hC₁, h₁⟩ := poincare N r hr (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := poincare N (2 * r) (by positivity) (by linarith)
  set k := κ ^ N with hk
  have hk0 : 0 < k := pow_pos hκ N
  refine ⟨C₁ * k⁻¹ + 4 * k⁻¹ * (C₂ * k⁻¹), by positivity, fun R _ P hP g hg e => ?_⟩
  set h : Config P 3 → ℝ := fun w => g (att P w e) with hh
  set S : Config P 3 → ℝ := fun w => siteSum P g (att P w e) with hS
  have hatt : Continuous (fun w : Config P 3 => att P w e) :=
    (continuous_att P).comp (continuous_id.prodMk continuous_const)
  have hhc : Continuous h := hg.continuous.comp hatt
  have hball : ∀ (v : Config P 3) (s : ℝ), r ≤ s → k ≤ (productUnif P 3).real (ball v s) := by
    intro v s hs
    have he : (productUnif P 3).real (ball v s) = ∏ i, (sphUnif 3).real (ball (v i) s) := by
      rw [ball_pi _ (hr.trans_le hs)]
      unfold productUnif
      simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rw [he]
    refine (pow_le_pow_of_le_one hκ.le hκ1 (show Fintype.card P ≤ N by simpa using hP)).trans ?_
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hκ.le) fun i _ =>
      (hmass (v i)).trans (measureReal_mono (ball_subset_ball hs))
  have hSn : ∀ (v : Config P 3) (s : ℝ), 0 ≤ ∫ w in ball v s, S w ∂productUnif P 3 :=
    fun v s => integral_nonneg fun w => siteSum_nonneg _ _ _
  -- the variance on one ball, without normalization of the left side
  have hvar : ∀ (C s : ℝ), r ≤ s → 0 ≤ C → (∀ v : Config P 3,
      variance h (probProductBall v s) ≤ C * ∫ w, S w ∂probProductBall v (3 * s)) →
      ∀ v : Config P 3, ∫ w in ball v s, (h w - avg h v s) ^ 2 ∂productUnif P 3 ≤
        C * k⁻¹ * ∫ w in ball v (3 * s), S w ∂productUnif P 3 := by
    intro C s hs hC hp v
    have hs0 : 0 < s := hr.trans_le hs
    have hm : 0 < (productUnif P 3).real (ball v s) := hk0.trans_le (hball v s hs)
    have hv := hp v
    rw [variance_eq_integral hhc.aemeasurable, integral_probProductBall h v hs0,
      integral_probProductBall _ v hs0, integral_probProductBall S v (by positivity)] at hv
    have hv' : ∫ w in ball v s, (h w - avg h v s) ^ 2 ∂productUnif P 3 ≤
        avg (fun w => (h w - avg h v s) ^ 2) v s := by
      refine le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) ?_
      exact one_le_inv_iff₀.2 ⟨hm, measureReal_le_one⟩
    refine hv'.trans (hv.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hk0 (hball v (3 * s) (by linarith))) (hSn _ _)
  refine ⟨fun a => ?_, fun v v' hv => ?_⟩
  · refine (hvar C₁ r le_rfl hC₁ (h₁ R P hP g hg e) a).trans ?_
    refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hSn _ _)
  · set c := avg h v (2 * r) with hc
    set J := ∫ w in ball v (2 * r), (h w - c) ^ 2 ∂productUnif P 3 with hJ
    have hclose : ∀ u : Config P 3, dist u v ≤ r → (avg h u r - c) ^ 2 ≤ k⁻¹ * J := by
      intro u hu
      have hm : 0 < (productUnif P 3).real (ball u r) := hk0.trans_le (hball u r le_rfl)
      have hsub : ball u r ⊆ ball v (2 * r) := ball_subset_ball' (by linarith)
      have hdiff : avg h u r - c = ((productUnif P 3).real (ball u r))⁻¹ *
          ∫ w in ball u r, (h w - c) ∂productUnif P 3 := by
        have hi : Integrable h (productUnif P 3) :=
          hhc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_sub hi.integrableOn (integrable_const c).integrableOn, setIntegral_const,
          smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
        rfl
      rw [hdiff]
      refine (sq_setIntegral_le (hhc.sub continuous_const) _ hm).trans ?_
      refine mul_le_mul (inv_anti₀ hk0 (hball u r le_rfl)) ?_
        (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      have hi : Integrable (fun w => (h w - c) ^ 2) (productUnif P 3) :=
        ((hhc.sub continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        hsub.eventuallyLE
    have h1 := hclose v (by rw [dist_self]; exact hr.le)
    have h2 := hclose v' (by rwa [dist_comm])
    have h3 := hvar C₂ (2 * r) (by linarith) hC₂ (h₂ R P hP g hg e) v
    rw [show 3 * (2 * r) = 6 * r by ring] at h3
    have h4 : (avg h v r - avg h v' r) ^ 2 ≤ 4 * k⁻¹ * J := by
      nlinarith [sq_nonneg (avg h v r - c + (avg h v' r - c))]
    refine h4.trans ?_
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hSn _ _)

end SigmaModel.DelMicroscopicBalls
