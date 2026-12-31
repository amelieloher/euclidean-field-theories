module

public import SigmaModel.Proofs.Grad.CompactLift.Chart
public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidCovarianceIdentity
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
The derivative identity of the finite-wall expectation for `GradCompactLift.Stmt` (Paper 2,
P2:L2465–2497): the derivative of the expectation of a test function along a tangent coarse
direction is the expectation of its derivative in the velocity given by the Witten response of
the prescribed frame motion.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

noncomputable local instance : NormedAddCommGroup (Param g d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Param g d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem temperate_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {a c : E → Amb n} (ha : a.HasTemperateGrowth) (hc : c.HasTemperateGrowth) :
    (fun z => inner ℝ (a z) (c z)).HasTemperateGrowth := by
  have h : (fun z => inner ℝ (a z) (c z)) = fun z => ∑ i, a z i * c z i := by
    funext z
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h]
  refine Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.mul ?_ ?_
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth.comp ha
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth.comp hc

theorem meanGenerator_skew (D : ConditionalData g d) (V : Config g.Y (d + 1))
    (w : g.Y → Amb (d + 1)) (x : g.X) (a c : Amb (d + 1)) :
    inner ℝ (meanGenerator D V w x a) c = -inner ℝ a (meanGenerator D V w x c) := by
  unfold meanGenerator
  simp only [sum_apply, smul_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [generator, Bg.spinGenerator, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (V Y : Amb (d + 1)) a, real_inner_comm (w Y) a]
  ring

namespace Setup

variable (S : Setup g d) (w : g.Y → Amb (d + 1))

/-- The frame velocity of the prescribed variation is the generator applied to the frame. -/
theorem frameDot_apply (x : g.X) (u : Amb d) :
    (gradVariation S.D S.V S.E w).frameDot x u =
      frameVelocity S.D S.V w x (S.F0 x u) := by
  have hu : u = ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
    refine PiLp.ext fun i => ?_
    simp [Pi.single_apply]
  have h1 : (gradVariation S.D S.V S.E w).frameDot x u =
      ∑ j, u j • frameVelocity S.D S.V w x (S.F0 x (EuclideanSpace.single j 1)) := by
    unfold gradVariation
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, map_one, one_mul, S.F0_apply]
  rw [h1]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul]

/-- The frame together with the normal spans the ambient space. -/
theorem F0_adjoint (x : g.X) (y : Amb (d + 1)) :
    S.F0 x (ContinuousLinearMap.adjoint (S.F0 x) y) =
      y - inner ℝ (S.T0 x) y • S.T0 x := by
  have hT : inner ℝ (S.T0 x) (S.T0 x) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, S.norm_T0, one_pow]
  have h0 (u : Amb d) : inner ℝ (S.T0 x) (S.F0 x u) = 0 := S.inner_F0 x u
  have h0' (u : Amb d) : inner ℝ (S.F0 x u) (S.T0 x) = 0 := by
    rw [real_inner_comm]
    exact h0 u
  have hiso (u u' : Amb d) : inner ℝ (S.F0 x u) (S.F0 x u') = inner ℝ u u' :=
    (LinearMap.norm_map_iff_inner_map_map (S.F0 x)).mp (S.norm_F0 x) u u'
  set L : Amb d × ℝ →ₗ[ℝ] Amb (d + 1) :=
    (S.F0 x).toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ (S.T0 x)) with hL
  have hLa (p : Amb d × ℝ) : L p = S.F0 x p.1 + p.2 • S.T0 x := rfl
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun p hp => ?_
    rw [hLa] at hp
    have h1 : p.2 = 0 := by
      have h := congrArg (inner ℝ (S.T0 x)) hp
      rwa [inner_add_right, h0, zero_add, real_inner_smul_right, hT, mul_one,
        inner_zero_right] at h
    have h2 : p.1 = 0 := by
      rw [h1, zero_smul, add_zero] at hp
      have h3 := S.norm_F0 x p.1
      rw [hp, norm_zero] at h3
      exact norm_eq_zero.mp h3.symm
    exact Prod.ext h2 h1
  have hsurj : Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    simp
  obtain ⟨p, hp⟩ := hsurj y
  rw [hLa] at hp
  have h1 : inner ℝ (S.T0 x) y = p.2 := by
    rw [← hp, inner_add_right, h0, zero_add, real_inner_smul_right, hT, mul_one]
  have h2 : ContinuousLinearMap.adjoint (S.F0 x) y = p.1 := by
    refine ext_inner_left ℝ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← hp, inner_add_right, hiso,
      real_inner_smul_right, h0', mul_zero, add_zero]
  rw [h2, h1, ← hp, add_sub_cancel_right]

theorem inner_dotT_T0 (x : g.X) : inner ℝ (dotT S.D S.V w x) (S.T0 x) = 0 := by
  have hT : inner ℝ (S.T0 x) (S.T0 x) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, S.norm_T0, one_pow]
  have h : S.D.pred S.V x = S.T0 x := rfl
  unfold dotT Bg.spinProj
  rw [h, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hT, mul_one,
    real_inner_comm, sub_self, mul_zero]

theorem frameVelocity_apply (x : g.X) (y : Amb (d + 1)) :
    frameVelocity S.D S.V w x y = meanGenerator S.D S.V w x y +
      (inner ℝ (S.T0 x) y •
          (dotT S.D S.V w x - meanGenerator S.D S.V w x (S.T0 x)) -
        inner ℝ (dotT S.D S.V w x - meanGenerator S.D S.V w x (S.T0 x)) y • S.T0 x) := rfl

theorem frameVelocity_T0 (x : g.X) :
    frameVelocity S.D S.V w x (S.T0 x) = dotT S.D S.V w x := by
  have hT : inner ℝ (S.T0 x) (S.T0 x) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, S.norm_T0, one_pow]
  have hM : inner ℝ (meanGenerator S.D S.V w x (S.T0 x)) (S.T0 x) = 0 := by
    have h := meanGenerator_skew S.D S.V w x (S.T0 x) (S.T0 x)
    rw [real_inner_comm (meanGenerator S.D S.V w x (S.T0 x)) (S.T0 x)] at h
    linarith
  rw [S.frameVelocity_apply, hT, one_smul, inner_sub_left, S.inner_dotT_T0, hM, sub_self,
    zero_smul, sub_zero, add_sub_cancel]

/-- The infinitesimal rotation left over by the local frame. -/
@[expose] noncomputable def Omega (x : g.X) : Amb d →L[ℝ] Amb d :=
  (ContinuousLinearMap.adjoint (S.F0 x)).comp
    ((meanGenerator S.D S.V w x).comp (S.F0 x))

theorem Omega_skew (x : g.X) (u v : Amb d) :
    inner ℝ (S.Omega w x u) v = -inner ℝ u (S.Omega w x v) := by
  unfold Omega
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    meanGenerator_skew]

theorem frameDot_eq (x : g.X) :
    (gradVariation S.D S.V S.E w).frameDot x =
      S.dEloc w x + (S.F0 x).comp (S.Omega w x) := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h0 : inner ℝ (S.T0 x) (S.F0 x u) = 0 := S.inner_F0 x u
  have hM := meanGenerator_skew S.D S.V w x (S.T0 x) (S.F0 x u)
  have h1 : (S.F0 x).comp (S.Omega w x) u = meanGenerator S.D S.V w x (S.F0 x u) -
      inner ℝ (S.T0 x) (meanGenerator S.D S.V w x (S.F0 x u)) • S.T0 x :=
    S.F0_adjoint x _
  have h2 : S.dEloc w x u = -(inner ℝ (dotT S.D S.V w x) (S.F0 x u) • S.T0 x) := rfl
  rw [add_apply, h1, h2, S.frameDot_apply, S.frameVelocity_apply, h0, zero_smul, zero_sub,
    inner_sub_left, hM]
  module

/-! ### The moving parameters -/

/-- The parameters of the potential along the variation of the statement. -/
@[expose] noncomputable def curve (t : ℝ) : Param g d :=
  (fun Y => hat (S.v0 Y + t • w Y),
    fun x => S.F0 x + t • (gradVariation S.D S.V S.E w).frameDot x)

/-- The velocity of the parameters. -/
@[expose] noncomputable def direction : Param g d :=
  (w, (gradVariation S.D S.V S.E w).frameDot)

theorem curve_zero : S.curve w 0 = S.p0 := by
  refine Prod.ext (funext fun Y => ?_) (funext fun x => ?_)
  · change hat (S.v0 Y + (0 : ℝ) • w Y) = S.v0 Y
    rw [zero_smul, add_zero, S.hat_v0]
  · change S.F0 x + (0 : ℝ) • (gradVariation S.D S.V S.E w).frameDot x = S.F0 x
    refine add_eq_left.mpr (ContinuousLinearMap.ext fun u => ?_)
    exact zero_smul ℝ ((gradVariation S.D S.V S.E w).frameDot x u)

variable (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0)

include hw

theorem hasDerivAt_curve : HasDerivAt (S.curve w) (S.direction w) 0 := by
  refine (hasDerivAt_pi.mpr fun Y => S.hasDerivAt_hat_line w hw Y).prodMk
    (hasDerivAt_pi.mpr fun x => ?_)
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    ((gradVariation S.D S.V S.E w).frameDot x)).const_add (S.F0 x)

theorem eventually_curve : ∀ᶠ t in 𝓝 (0 : ℝ),
    (∀ Y, S.v0 Y + t • w Y ≠ 0) ∧ S.curve w t ∈ S.nbhd := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Y, S.v0 Y + t • w Y ≠ 0 := by
    refine eventually_all.mpr fun Y => ?_
    have hc : Continuous fun t : ℝ => S.v0 Y + t • w Y :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine hc.continuousAt.eventually_ne ?_
    rw [zero_smul, add_zero]
    exact ne_zero_of_norm_one (norm_config S.V Y)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), S.curve w t ∈ S.nbhd := by
    have h := (S.hasDerivAt_curve w hw).continuousAt
    rw [ContinuousAt, S.curve_zero] at h
    exact h (S.isOpen_nbhd.mem_nhds S.p0_mem)
  exact h1.and h2

/-- The derivative in the parameters of the configuration is the frame velocity applied to the
configuration (P2:L3082). -/
theorem hasDerivAt_qc (z : EuclidCoords g.X d) (x : g.X) :
    HasDerivAt (fun t => qc S.D (S.curve w t) (cuts S.D z) x)
      (frameVelocity S.D S.V w x (S.D.q S.V S.E z x)) 0 := by
  set c : Amb d := cuts S.D z x with hc
  set a : ℝ := Real.sqrt (1 - ‖c‖ ^ 2) with ha
  have h1 : HasDerivAt (fun t : ℝ => a • predP S.D (fun Y => S.v0 Y + t • w Y) x +
      (S.F0 x c + t • (gradVariation S.D S.V S.E w).frameDot x c))
      (a • dotT S.D S.V w x + (gradVariation S.D S.V S.E w).frameDot x c) 0 := by
    refine ((S.hasDerivAt_predP w hw x).const_smul a).add ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((gradVariation S.D S.V S.E w).frameDot x c)).const_add (S.F0 x c)
  have hq : S.D.q S.V S.E z x = a • S.T0 x + S.F0 x c := by
    rw [S.F0_apply]
    rfl
  have h2 : frameVelocity S.D S.V w x (S.D.q S.V S.E z x) =
      a • dotT S.D S.V w x + (gradVariation S.D S.V S.E w).frameDot x c := by
    rw [hq, map_add, map_smul, S.frameVelocity_T0, S.frameDot_apply]
  rw [h2]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(S.eventually_curve w hw)] with t ht
  have h3 : predP S.D (S.curve w t).1 x = predP S.D (fun Y => S.v0 Y + t • w Y) x := by
    refine congrArg hat (Finset.sum_congr rfl fun Y _ => congrArg _ ?_)
    exact hat_eq_self (norm_hat (ht.1 Y))
  change a • predP S.D (S.curve w t).1 x + _ = _
  rw [h3]
  rfl

/-- The source of the Witten equation is the derivative of the potential. -/
theorem variationW_eq (m : ℕ) (z : EuclidCoords g.X d) :
    S.D.variationW S.V S.E (some m) (gradVariation S.D S.V S.E w) z =
      S.dPhi m S.p0 z (S.direction w) := by
  have h1 : HasDerivAt (fun t => phiM S.D m (S.curve w t) z)
      (S.dPhi m S.p0 z (S.direction w)) 0 := by
    have h := S.hasFDerivAt_phiM m S.p0_mem z
    rw [← S.curve_zero w] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) (S.hasDerivAt_curve w hw)
    rwa [S.curve_zero] at h'
  refine (h1.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(S.eventually_curve w hw)] with t ht
  set V' : Config g.Y (d + 1) := fun Y => unitSpin (S.v0 Y + t • w Y) (ht.1 Y) with hV'
  have hframe : (gradVariation S.D S.V S.E w).frames S.E t =
      fun x u => (S.curve w t).2 x u := by
    funext x u
    change S.E x u + t • _ = S.F0 x u + t • _
    rw [S.F0_apply]
    rfl
  have hv : ∀ Y, (gradVariation S.D S.V S.E w).field S.V t Y ≠ 0 := ht.1
  have hne (x : g.X) : qc S.D (S.curve w t) (cuts S.D z) x ≠ 0 :=
    S.qc_ne (S.good0_of_mem ht.2 z) x
  unfold normalizedExtension
  rw [dite_eq_left hv]
  change S.D.WM V' ((gradVariation S.D S.V S.E w).frames S.E t) m z = _
  rw [hframe]
  exact S.WM_eq V' (S.curve w t).2 m z hne

/-- The velocity of the statement. -/
theorem velocity_eq (r : EuclidCoords g.X d → EuclidTensor g.X d 1)
    (z : EuclidCoords g.X d) (x : g.X) :
    S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z x =
      frameVelocity S.D S.V w x (S.D.q S.V S.E z x) -
        fderiv ℝ (fun u => S.D.q S.V S.E u x) z (fun c => r z (fun _ => c)) := by
  unfold ConditionalData.velocity
  refine congrArg₂ (· - ·) ?_ rfl
  refine ((S.hasDerivAt_qc w hw z x).congr_of_eventuallyEq ?_).deriv
  filter_upwards [(S.eventually_curve w hw)] with t ht
  set V' : Config g.Y (d + 1) := fun Y => unitSpin (S.v0 Y + t • w Y) (ht.1 Y) with hV'
  have hframe : (gradVariation S.D S.V S.E w).frames S.E t =
      fun x u => (S.curve w t).2 x u := by
    funext x u
    change S.E x u + t • _ = S.F0 x u + t • _
    rw [S.F0_apply]
    rfl
  have hv : ∀ Y, (gradVariation S.D S.V S.E w).field S.V t Y ≠ 0 := ht.1
  unfold normalizedExtension
  rw [dite_eq_left hv]
  change S.D.q V' ((gradVariation S.D S.V S.E w).frames S.E t) z x = _
  rw [hframe, S.q_eq_qc]
  rfl

omit hw

/-! ### The configuration as a function of the coordinates -/

theorem differentiableAt_q (z : EuclidCoords g.X d) (x : g.X) :
    DifferentiableAt ℝ (fun u => S.D.q S.V S.E u x) z := by
  have h1 : (fun u => S.D.q S.V S.E u x) = fun u => qc S.D S.p0 (cuts S.D u) x := by
    funext u
    rw [S.qc_p0]
  rw [h1]
  have hg := S.base_good0 z
  have h2 := S.at_qc hg.1 x (hg.2.1 x) (hg.2.2.1 x)
  have h3 : ContDiffAt ℝ ∞ (fun u => (S.p0, cuts S.D u)) z :=
    contDiffAt_const.prodMk (temperate_cuts S.D S.tau_pos).1.contDiffAt
  exact (ContDiffAt.comp z (g := fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2 x)
    (f := fun u => (S.p0, cuts S.D u)) h2 h3).differentiableAt (by simp)

/-! ### Polynomial growth -/

variable {T : Config g.X (d + 1) → ℝ}

theorem temperate_test (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    (fun z : EuclidCoords g.X d => testF S.D T S.p0 (cuts S.D z)).HasTemperateGrowth := by
  set U : Set (g.X → Amb d) := {c | (S.p0, c) ∈ S.good0} with hU
  have hUo : IsOpen U := S.isOpen_good0.preimage (continuous_const.prodMk continuous_id)
  have hsub : range (cuts S.D : EuclidCoords g.X d → g.X → Amb d) ⊆ U := by
    rintro - ⟨z, rfl⟩
    exact S.base_good0 z
  obtain ⟨k, hk, heq⟩ := exists_temperate_eqOn (k := fun c => testF S.D T S.p0 c) hUo
    S.isCompact_cuts hsub fun c hc => by
      exact ContDiffAt.comp c (g := fun y : Param g d × (g.X → Amb d) => testF S.D T y.1 y.2)
        (f := fun c => (S.p0, c)) (S.at_testF hT hc) (contDiffAt_const.prodMk contDiffAt_id)
  have h : (fun z : EuclidCoords g.X d => testF S.D T S.p0 (cuts S.D z)) = k ∘ cuts S.D :=
    funext fun z => (heq ⟨z, rfl⟩).symm
  rw [h]
  exact hk.comp (temperate_cuts S.D S.tau_pos)

theorem temperate_core (h : Param g d) : (fun z : EuclidCoords g.X d =>
    fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) S.p0 h).HasTemperateGrowth := by
  set U : Set (g.X → Amb d) := {c | (S.p0, c) ∈ S.good} with hU
  have hUo : IsOpen U := S.isOpen_good.preimage (continuous_const.prodMk continuous_id)
  have hsub : range (cuts S.D : EuclidCoords g.X d → g.X → Amb d) ⊆ U := by
    rintro - ⟨z, rfl⟩
    exact S.base_good z
  obtain ⟨k, hk, heq⟩ := exists_temperate_eqOn
    (k := fun c => fderiv ℝ (fun p => coreS S.D p c) S.p0 h) hUo
    S.isCompact_cuts hsub fun c hc => by
      set G : Param g d × (g.X → Amb d) → ℝ := fun y => coreS S.D y.1 y.2 with hG
      have h1 : ContDiffAt ℝ ∞ (fun c => fderiv ℝ G (S.p0, c)) c := by
        have h2 : ContDiffAt ℝ ∞ (fderiv ℝ G) (S.p0, c) :=
          (S.at_coreS hc).fderiv_right (by simp)
        exact ContDiffAt.comp c (g := fderiv ℝ G) (f := fun c => (S.p0, c)) h2
          (contDiffAt_const.prodMk contDiffAt_id)
      have h3 := h1.clm_apply (contDiffAt_const (c := (h, (0 : g.X → Amb d))))
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hc] with c' hc'
      rw [(partial_fderiv (f := coreS S.D) (S.at_coreS hc')).2]
      rfl
  have e : (fun z : EuclidCoords g.X d =>
      fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) S.p0 h) = k ∘ cuts S.D :=
    funext fun z => (heq ⟨z, rfl⟩).symm
  rw [e]
  exact hk.comp (temperate_cuts S.D S.tau_pos)

theorem temperate_dPhi (m : ℕ) (h : Param g d) :
    (fun z : EuclidCoords g.X d => S.dPhi m S.p0 z h).HasTemperateGrowth := by
  have hsite (x : g.X) := temperate_site (g := g) (d := d) x
  have hF (p : Param g d) (x : g.X) :
      (fun z : EuclidCoords g.X d => p.2 x (euclidSite z x)).HasTemperateGrowth :=
    ((p.2 x).comp (siteL x)).hasTemperateGrowth
  have hquad : (fun z : EuclidCoords g.X d =>
      quadD S.D S.p0 (sites z) h).HasTemperateGrowth := by
    have e : (fun z : EuclidCoords g.X d => quadD S.D S.p0 (sites z) h) = fun z =>
        (∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
          (inner ℝ (S.p0.2 x (euclidSite z x)) (h.2 y (euclidSite z y)) +
            inner ℝ (h.2 x (euclidSite z x)) (S.p0.2 y (euclidSite z y)))) * (2 : ℝ)⁻¹ := by
      funext z
      rw [quadD_apply, div_eq_mul_inv]
      rfl
    rw [e]
    refine Function.HasTemperateGrowth.mul (Function.HasTemperateGrowth.sum fun x _ =>
      Function.HasTemperateGrowth.sum fun y _ => Function.HasTemperateGrowth.mul
        (.const _) (Function.HasTemperateGrowth.add ?_ ?_)) (.const _)
    · exact temperate_inner (hF S.p0 x) (hF h y)
    · exact temperate_inner (hF h x) (hF S.p0 y)
  have hrad (x : g.X) : (fun z : EuclidCoords g.X d =>
      radial S.D.radial (euclidSite z x)).HasTemperateGrowth :=
    (temperate_radial S.D.radial).comp (hsite x)
  have harg (x : g.X) : (fun z : EuclidCoords g.X d => S.arg S.p0 x z).HasTemperateGrowth := by
    have e : (fun z : EuclidCoords g.X d => S.arg S.p0 x z) = fun z =>
        1 - S.height x S.p0 + S.height x S.p0 * radial S.D.radial (euclidSite z x) -
          inner ℝ (kappaP S.D S.p0 x) (euclidSite z x) := funext fun z => S.arg_eq _ _ _
    rw [e]
    exact ((Function.HasTemperateGrowth.const _).add
      ((Function.HasTemperateGrowth.const _).mul (hrad x))).sub
      (temperate_inner (.const _) (hsite x))
  have hpen : (fun z : EuclidCoords g.X d => ∑ x, (∫ r in (0 : ℝ)..S.arg S.p0 x z,
      penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) *
        S.argD S.p0 x z h).HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.sum fun x _ => Function.HasTemperateGrowth.mul ?_ ?_
    · obtain ⟨-, -, -, -, hg, -⟩ := (S.bumpPen m).prim2_facts
      exact hg.comp (harg x)
    · have e : (fun z : EuclidCoords g.X d => S.argD S.p0 x z h) = fun z =>
          (radial S.D.radial (euclidSite z x) - 1) * fderiv ℝ (S.height x) S.p0 h -
            inner ℝ (euclidSite z x) (fderiv ℝ (fun p => kappaP S.D p x) S.p0 h) := rfl
      rw [e]
      exact (((hrad x).sub (.const _)).mul (.const _)).sub
        (temperate_inner (hsite x) (.const _))
  have e : (fun z : EuclidCoords g.X d => S.dPhi m S.p0 z h) = fun z =>
      fderiv ℝ (fun p => coreS S.D p (cuts S.D z)) S.p0 h + quadD S.D S.p0 (sites z) h +
      ∑ x, (∫ r in (0 : ℝ)..S.arg S.p0 x z,
        penDensity S.D.tests S.D.penCut S.D.wallCut S.D.b m r) * S.argD S.p0 x z h := by
    funext z
    simp only [dPhi, add_apply, sum_apply, smul_apply, smul_eq_mul]
  rw [e]
  exact ((S.temperate_core h).add hquad).add hpen

/-! ### The identity -/

/-- The derivative of the expectation in the parameters, as a mean and a covariance. -/
theorem hasFDerivAt_expect (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) (m : ℕ)
    (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    ∃ L : Param g d →L[ℝ] ℝ, HasFDerivAt (S.expect m T) L S.p0 ∧ ∀ h : Param g d,
      Integrable (fun z => fderiv ℝ (fun p => testF S.D T p (cuts S.D z)) S.p0 h)
        (euclidLaw S.D.b (phiM S.D m S.p0)) ∧
      L h = (∫ z, fderiv ℝ (fun p => testF S.D T p (cuts S.D z)) S.p0 h
          ∂euclidLaw S.D.b (phiM S.D m S.p0)) -
        S.D.b * ((∫ z, testF S.D T S.p0 (cuts S.D z) * S.dPhi m S.p0 z h
            ∂euclidLaw S.D.b (phiM S.D m S.p0)) -
          (∫ z, testF S.D T S.p0 (cuts S.D z) ∂euclidLaw S.D.b (phiM S.D m S.p0)) *
            ∫ z, S.dPhi m S.p0 z h ∂euclidLaw S.D.b (phiM S.D m S.p0)) := by
  have h1c : ContDiffOn ℝ ∞ (normalizedExtension fun _ : Config g.X (d + 1) => (1 : ℝ))
      (ambientChart univ) := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    rw [normalizedExtension_of _ hv.1]
  obtain ⟨LN, hN, hNh⟩ := S.hasFDerivAt_num hρ m hT
  obtain ⟨LZ, hZ, hZh⟩ := S.hasFDerivAt_num hρ m h1c
  obtain ⟨δ, hδ, hball, hint⟩ := S.exists_integrable hρ
  have hone : ∀ p ∈ S.nbhd, ∀ c ∈ range (cuts S.D : EuclidCoords g.X d → g.X → Amb d),
      testF S.D (fun _ => (1 : ℝ)) p c = 1 := by
    rintro p hp - ⟨z, rfl⟩
    exact normalizedExtension_of (fun _ => (1 : ℝ)) fun x => S.qc_ne (S.good0_of_mem hp z) x
  have hb := S.b_pos
  set e : EuclidCoords g.X d → ℝ := fun z => Real.exp (-S.D.b * phiM S.D m S.p0 z) with he
  have hei : Integrable e := by
    have h := hint S.p0 (mem_closedBall_self hδ.le) m 0
    simp only [pow_zero, one_mul] at h
    exact h
  have hZ0 : 0 < ∫ z, e z := integral_exp_pos hei
  have hZe : HasFDerivAt (fun p => ∫ z, Real.exp (-S.D.b * phiM S.D m p z)) LZ S.p0 := by
    refine hZ.congr_of_eventuallyEq ?_
    filter_upwards [S.isOpen_nbhd.mem_nhds S.p0_mem] with p hp
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hone p hp _ ⟨z, rfl⟩, one_mul]
  have hinv := (hasDerivAt_inv hZ0.ne').comp_hasFDerivAt S.p0 hZe
  have hmul := hN.mul hinv
  refine ⟨_, hmul, fun h => ?_⟩
  obtain ⟨hA, hB, hLN⟩ := hNh h
  obtain ⟨-, hB1, hLZ⟩ := hZh h
  have hlaw (f : EuclidCoords g.X d → ℝ) :
      ∫ z, f z ∂euclidLaw S.D.b (phiM S.D m S.p0) = (∫ z, e z)⁻¹ * ∫ z, e z * f z :=
    euclidLaw_integral hei (S.continuous_phiM m S.p0_mem) f
  have hint' : Integrable (fun z => fderiv ℝ (fun p => testF S.D T p (cuts S.D z)) S.p0 h)
      (euclidLaw S.D.b (phiM S.D m S.p0)) := by
    unfold euclidLaw
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    have hm : Measurable fun z => ENNReal.ofReal (Real.exp (-S.D.b * phiM S.D m S.p0 z)) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (S.continuous_phiM m S.p0_mem))).measurable.ennreal_ofReal
    rw [integrable_withDensity_iff hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hA.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  refine ⟨hint', ?_⟩
  have h0 : (∫ z, Real.exp (-S.D.b * phiM S.D m S.p0 z) *
      fderiv ℝ (fun p => testF S.D (fun _ => (1 : ℝ)) p (cuts S.D z)) S.p0 h) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    have h2 : (fun p => testF S.D (fun _ => (1 : ℝ)) p (cuts S.D z)) =ᶠ[𝓝 S.p0]
        fun _ => (1 : ℝ) := by
      filter_upwards [S.isOpen_nbhd.mem_nhds S.p0_mem] with p hp
      exact hone p hp _ ⟨z, rfl⟩
    simp [h2.fderiv_eq]
  have h3 : (∫ z, Real.exp (-S.D.b * phiM S.D m S.p0 z) *
      (testF S.D (fun _ => (1 : ℝ)) S.p0 (cuts S.D z) * S.dPhi m S.p0 z h)) =
      ∫ z, e z * S.dPhi m S.p0 z h := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hone S.p0 S.p0_mem _ ⟨z, rfl⟩, one_mul]
  have h4 : (∫ z, testF S.D T S.p0 (cuts S.D z) * Real.exp (-S.D.b * phiM S.D m S.p0 z)) =
      ∫ z, e z * testF S.D T S.p0 (cuts S.D z) :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [h0, h3, zero_sub] at hLZ
  have hgoal : ∀ (N Z : ℝ) (LN LZ : Param g d →L[ℝ] ℝ),
      (N • (-(Z ^ 2)⁻¹ • LZ) + Z⁻¹ • LN) h = N * (-(Z ^ 2)⁻¹ * LZ h) + Z⁻¹ * LN h :=
    fun _ _ _ _ => rfl
  refine (hgoal _ _ _ _).trans ?_
  rw [hLN, hLZ, h4, hlaw, hlaw, hlaw, hlaw]
  have hZne : (∫ z, e z) ≠ 0 := hZ0.ne'
  field_simp
  simp only [he, neg_mul]
  ring

/-- The finite-wall derivative identity: the derivative of the expectation of a test function
along a tangent direction is the expectation of its derivative along the velocity. -/
theorem fderiv_familyMean (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) {m : ℕ} {γ : ℝ}
    (hconv : EuclidPotential (S.D.WM S.V S.E m) γ)
    (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0)
    {rm : EuclidCoords g.X d → EuclidTensor g.X d 1}
    {drm : EuclidCoords g.X d → EuclidIndex g.X d 1 → EuclidCoord g.X d → ℝ}
    (hsol : EuclidSolves (j := 1) S.D.b (S.D.WM S.V S.E m)
      (fun z A => euclidGrad (S.D.variationW S.V S.E (some m)
        (gradVariation S.D S.V S.E w)) z (A 0)) rm drm)
    (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    fderiv ℝ (normalizedExtension (S.familyMean m T)) S.v0 w =
      ∫ z, fderiv ℝ (normalizedExtension T) (S.D.q S.V S.E z)
          (fun x => S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) rm z x)
        ∂euclidLaw S.D.b (S.D.WM S.V S.E m) := by
  -- the potential
  have hWM : S.D.WM S.V S.E m = phiM S.D m S.p0 := by
    funext z
    have h := S.WM_eq S.V S.F0 m z fun x => S.qc_ne (S.base_good0 z) x
    rw [S.coe_F0] at h
    exact h
  have hb := S.b_pos
  -- the derivative through the parameters
  obtain ⟨L, hL, hLh⟩ := S.hasFDerivAt_expect hρ m hT
  have h1 : HasFDerivAt (normalizedExtension (S.familyMean m T))
      (L.comp (fderiv ℝ S.chartP S.v0)) S.v0 := by
    have h2 := S.differentiableAt_chartP.hasFDerivAt
    rw [← S.chartP_v0] at hL
    exact (hL.comp S.v0 h2).congr_of_eventuallyEq (S.familyMean_eventually hρ m T)
  have hDP : fderiv ℝ S.chartP S.v0 w = (w, S.dEloc w) := by
    have h2 := S.differentiableAt_chartP.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => S.v0 + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add S.v0
    have h4 : S.v0 + (0 : ℝ) • w = S.v0 := by rw [zero_smul, add_zero]
    rw [← h4] at h2
    have h5 := h2.comp_hasDerivAt (0 : ℝ) h3
    rw [h4] at h5
    exact h5.unique (S.hasDerivAt_chartP w hw)
  have hskew := S.expect_fderiv_skew m T L hL (S.Omega w) (S.Omega_skew w)
  have hdir : L (w, S.dEloc w) = L (S.direction w) := by
    have e : S.direction w =
        (w, S.dEloc w) + (0, fun x => (S.F0 x).comp (S.Omega w x)) := by
      refine Prod.ext (add_zero w).symm (funext fun x => ?_)
      exact S.frameDot_eq w x
    rw [e, map_add, hskew, add_zero]
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, hDP, hdir]
  obtain ⟨hdf, hLdir⟩ := hLh (S.direction w)
  rw [hLdir]
  -- the covariance identity
  set μ := euclidLaw S.D.b (phiM S.D m S.p0) with hμ
  set f0 : EuclidCoords g.X d → ℝ := fun z => testF S.D T S.p0 (cuts S.D z) with hf0
  set F : EuclidCoords g.X d → ℝ := fun z => S.dPhi m S.p0 z (S.direction w) with hF
  have hFv : S.D.variationW S.V S.E (some m) (gradVariation S.D S.V S.E w) = F :=
    funext fun z => S.variationW_eq w hw m z
  have hjf0 : Bg.HasPolynomialJets f0 := hasPolynomialJets_of_temperate (S.temperate_test hT)
  have hjF : Bg.HasPolynomialJets F :=
    hasPolynomialJets_of_temperate (S.temperate_dPhi m (S.direction w))
  have hconv' : EuclidPotential (phiM S.D m S.p0) γ := hWM ▸ hconv
  have hsol' : EuclidSolves (j := 1) S.D.b (phiM S.D m S.p0)
      (fun z A => euclidGrad F z (A 0)) rm drm := by
    rw [hWM, hFv] at hsol
    exact hsol
  have hcov := EuclidCovarianceIdentity.proof d γ S.D.b (phiM S.D m S.p0) F f0 hb hconv'
    hjF hjf0 rm drm hsol'
  obtain ⟨-, -, -, hmem⟩ := EuclidNormalize.proof d γ S.D.b (phiM S.D m S.p0) hb hconv'
  have hmem2 (f : EuclidCoords g.X d → ℝ) (hf : Bg.HasPolynomialJets f) : MemLp f 2 μ := by
    have h := hmem f hf 2
    simpa using h
  -- the derivative in the coordinates
  have hsum (z : EuclidCoords g.X d) :
      ∑ A : EuclidIndex g.X d 1, rm z A * euclidGrad f0 z (A 0) =
        fderiv ℝ f0 z (fun c => rm z (fun _ => c)) := by
    have h2 : ∑ A : EuclidIndex g.X d 1, rm z A * euclidGrad f0 z (A 0) =
        ∑ c, rm z (fun _ => c) * euclidGrad f0 z c := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (EuclidCoord g.X d)) _ _ fun A => ?_
      have h3 : (fun _ : Fin 1 => A 0) = A := by
        funext i
        rw [Subsingleton.elim i 0]
      change rm z A * _ = rm z (fun _ => A 0) * euclidGrad f0 z (A 0)
      rw [h3]
    rw [h2]
    have h4 : (fun c => rm z (fun _ => c)) =
        ∑ c, rm z (fun _ => c) • (Pi.single c 1 : EuclidCoords g.X d) := by
      funext c'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h4]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hDf : Integrable (fun z => fderiv ℝ f0 z (fun c => rm z (fun _ => c))) μ := by
    have h2 : Integrable (fun z => ∑ A : EuclidIndex g.X d 1,
        rm z A * euclidGrad f0 z (A 0)) μ := by
      refine integrable_finsetSum _ fun A _ => ?_
      exact (hsol'.1.1 A).integrable_mul
        (hmem2 _ (Bg.Homotopy.jets_coordDeriv hjf0 (A 0)))
    exact h2.congr (Eventually.of_forall hsum)
  have hmain : S.D.b * ((∫ z, f0 z * F z ∂μ) - (∫ z, f0 z ∂μ) * ∫ z, F z ∂μ) =
      ∫ z, fderiv ℝ f0 z (fun c => rm z (fun _ => c)) ∂μ := by
    have h2 : (∫ z, F z * f0 z ∂μ) = ∫ z, f0 z * F z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    unfold euclidCov at hcov
    rw [← hμ, h2, mul_comm (∫ z, F z ∂μ)] at hcov
    rw [hcov]
    exact integral_congr_ae (Eventually.of_forall hsum)
  rw [hmain, ← integral_sub hdf hDf, hWM]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  -- the chain rule
  have hq : (fun u => normalizedExtension T (S.D.q S.V S.E u)) = f0 := by
    funext u
    rw [hf0]
    dsimp only [testF]
    rw [S.qc_p0]
  have hqne : S.D.q S.V S.E z ∈ ambientChart (univ : Set (Config g.X (d + 1))) := by
    rw [← S.qc_p0]
    exact ⟨fun x => S.qc_ne (S.base_good0 z) x, mem_univ _⟩
  have hTd : HasFDerivAt (normalizedExtension T)
      (fderiv ℝ (normalizedExtension T) (S.D.q S.V S.E z)) (S.D.q S.V S.E z) :=
    ((hT.contDiffAt (isOpen_ambient_univ.mem_nhds hqne)).differentiableAt
      (by simp)).hasFDerivAt
  have hqd : DifferentiableAt ℝ (S.D.q S.V S.E) z :=
    differentiableAt_pi.mpr fun x => S.differentiableAt_q z x
  have hDf0 : fderiv ℝ f0 z (fun c => rm z (fun _ => c)) =
      fderiv ℝ (normalizedExtension T) (S.D.q S.V S.E z)
        (fderiv ℝ (S.D.q S.V S.E) z (fun c => rm z (fun _ => c))) := by
    rw [← hq]
    have h2 := hTd.comp z hqd.hasFDerivAt
    exact congrArg (fun A => A (fun c => rm z (fun _ => c))) h2.fderiv
  have hdfz : fderiv ℝ (fun p => testF S.D T p (cuts S.D z)) S.p0 (S.direction w) =
      fderiv ℝ (normalizedExtension T) (S.D.q S.V S.E z)
        (fun x => frameVelocity S.D S.V w x (S.D.q S.V S.E z x)) := by
    have h2 := S.hasFDerivAt_testF hT S.p0_mem z
    rw [← S.curve_zero w] at h2
    have h3 := h2.comp_hasDerivAt (0 : ℝ) (S.hasDerivAt_curve w hw)
    rw [S.curve_zero] at h3
    have h4 : HasDerivAt (fun t => qc S.D (S.curve w t) (cuts S.D z))
        (fun x => frameVelocity S.D S.V w x (S.D.q S.V S.E z x)) 0 :=
      hasDerivAt_pi.mpr fun x => S.hasDerivAt_qc w hw z x
    have h5 : qc S.D (S.curve w 0) (cuts S.D z) = S.D.q S.V S.E z := by
      rw [S.curve_zero, S.qc_p0]
    rw [← h5] at hTd
    have h6 := hTd.comp_hasDerivAt (0 : ℝ) h4
    rw [h5] at h6
    exact h3.unique h6
  rw [hdfz, hDf0, ← map_sub]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.sub_apply, S.velocity_eq w hw, fderiv_apply hqd]
  rfl

end Setup

end SigmaModel.GradCompactLift
