module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import SigmaModel.Proofs.Grad.CompactLift.Wall

/-!
The joint laws, at one finite wall, of the coordinates, of the output configuration and of the
velocity, for `GradCompactLift.Stmt` (Paper 2, l.grad.lift/compact, P2:L3184–3188). All bounds
here are uniform in the wall.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

-- `SigmaModel.SpinVelocity` (window variations) would otherwise shadow the pair type used here
local notation "SpinVelocity" => SigmaModel.Grad.SpinVelocity

variable {g : Grid} {d : ℕ}

/-- The closed set of tangent pairs. -/
@[expose] def tangentSet (g : Grid) (d : ℕ) : Set (EuclidCoords g.X d × SpinVelocity g d) :=
  {z | Grad.Tangent z.2.1 z.2.2}

theorem isClosed_tangentSet : IsClosed (tangentSet g d) := by
  have e : tangentSet g d = ⋂ x : g.X, {z : EuclidCoords g.X d × SpinVelocity g d |
      inner ℝ (z.2.1 x : Amb (d + 1)) (z.2.2 x) = 0} := by
    ext z
    simp only [mem_iInter]
    rfl
  rw [e]
  refine isClosed_iInter fun x => isClosed_eq (Continuous.inner ?_ ?_) continuous_const
  · exact continuous_subtype_val.comp ((continuous_apply x).comp
      (continuous_fst.comp continuous_snd))
  · exact (continuous_apply x).comp (continuous_snd.comp continuous_snd)

/-- The derivative of a test function, as a function of the joint variables. -/
@[expose] noncomputable def testD (T : Config g.X (d + 1) → ℝ)
    (z : EuclidCoords g.X d × SpinVelocity g d) : ℝ :=
  fderiv ℝ (normalizedExtension T) (Bg.ambientConfig z.2.1) z.2.2

theorem continuous_fderiv_test {T : Config g.X (d + 1) → ℝ}
    (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    Continuous fun q : Config g.X (d + 1) =>
      fderiv ℝ (normalizedExtension T) (Bg.ambientConfig q) := by
  have h1 := hT.continuousOn_fderiv_of_isOpen isOpen_ambient_univ (by simp)
  exact h1.comp_continuous
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
    fun q => ⟨fun x => ne_zero_of_norm_one (norm_config q x), mem_univ _⟩

theorem continuous_testD {T : Config g.X (d + 1) → ℝ}
    (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    Continuous (testD (g := g) (d := d) T) :=
  ((continuous_fderiv_test hT).comp (continuous_fst.comp continuous_snd)).clm_apply
    (continuous_snd.comp continuous_snd)

theorem exists_bound_testD {T : Config g.X (d + 1) → ℝ}
    (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclidCoords g.X d × SpinVelocity g d,
      ENNReal.ofReal (|testD T z| ^ 2) ≤ ENNReal.ofReal (C ^ 2) * ‖z.2.2‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_fderiv_test hT).continuousOn
  refine ⟨|C|, abs_nonneg _, fun z => ?_⟩
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ z.2.2).trans
    (mul_le_mul_of_nonneg_right ((hC _ (mem_univ _)).trans (le_abs_self _)) (norm_nonneg _))

namespace Setup

variable (S : Setup g d) (w : g.Y → Amb (d + 1))

/-- The configuration as a spin configuration. -/
@[expose] noncomputable def spin (z : EuclidCoords g.X d) : Config g.X (d + 1) :=
  fun x => ⟨S.D.q S.V S.E z x, mem_sphere_zero_iff_norm.mpr (S.norm_q z x)⟩

theorem continuous_spin : Continuous S.spin :=
  continuous_pi fun x => (S.continuous_q_site x).subtype_mk _

/-- From the coupled coordinates to the coordinates, configuration and velocity. -/
@[expose] noncomputable def jointMap (r : EuclidCoords g.X d → EuclidIndex g.X d 1 → ℝ)
    (z : EuclidCoords g.X d × EuclidCoords g.X d) :
    EuclidCoords g.X d × SpinVelocity g d :=
  (z.1, (S.spin z.2, S.vel w r z.2))

/-- The bound of the velocity in `L²`, uniform in the wall. -/
@[expose] noncomputable def momentConst (a : ℝ) (Cp cp : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∑ x : g.X, (ENNReal.ofReal (Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b)) +
    ENNReal.ofReal (Cp 2 * S.D.H a w x))

theorem momentConst_ne_top (a : ℝ) (Cp cp : ℝ≥0 → ℝ) : S.momentConst w a Cp cp ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

variable {u : EuclidCoords g.X d → EuclidCoords g.X d} {a : ℝ} {Cp cp : ℝ≥0 → ℝ} {m : ℕ}

/-- The joint law at one wall. -/
@[expose] noncomputable def joint (W : S.WallData w u a Cp cp m) :
    Measure (EuclidCoords g.X d × SpinVelocity g d) :=
  W.ν.map (S.jointMap w W.rm)

variable (W : S.WallData w u a Cp cp m)

theorem aestronglyMeasurable_rm (A : EuclidIndex g.X d 1) :
    AEStronglyMeasurable (fun z => W.rm z A) (euclidLaw S.D.b (S.D.WM S.V S.E m)) :=
  (W.solves.1.1 A).aestronglyMeasurable

theorem aestronglyMeasurable_vel_snd (x : g.X) : AEStronglyMeasurable
    (fun z : EuclidCoords g.X d × EuclidCoords g.X d => S.vel w W.rm z.2 x) W.ν := by
  have h := S.aemeasurable_vel w (S.aestronglyMeasurable_rm w W) x
  rw [← W.snd] at h
  exact h.comp_measurable measurable_snd

theorem aestronglyMeasurable_velocity : AEStronglyMeasurable
    (fun z : EuclidCoords g.X d × EuclidCoords g.X d => S.vel w W.rm z.2) W.ν :=
  (AEMeasurable.of_eval fun x =>
    (S.aestronglyMeasurable_vel_snd w W x).aemeasurable).aestronglyMeasurable

theorem aemeasurable_jointMap : AEMeasurable (S.jointMap w W.rm) W.ν :=
  measurable_fst.aemeasurable.prodMk
    ((S.continuous_spin.comp continuous_snd).aemeasurable.prodMk
      (S.aestronglyMeasurable_velocity w W).aemeasurable)

theorem isProbabilityMeasure_joint : IsProbabilityMeasure (S.joint w W) := by
  have := W.prob
  unfold joint
  infer_instance

/-- The joint law at one wall as a probability measure. -/
@[expose] noncomputable def jointP :
    ProbabilityMeasure (EuclidCoords g.X d × SpinVelocity g d) :=
  ⟨S.joint w W, S.isProbabilityMeasure_joint w W⟩

theorem joint_fst : (S.joint w W).map Prod.fst = euclidLaw S.D.b (S.D.W S.V S.E) := by
  unfold joint
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (S.aemeasurable_jointMap w W), ← W.fst]
  rfl

theorem lintegral_joint_le :
    ∫⁻ z, ‖z.2.2‖ₑ ^ 2 ∂(S.joint w W) ≤ S.momentConst w a Cp cp ^ 2 := by
  set f : EuclidCoords g.X d × EuclidCoords g.X d → (g.X → Amb (d + 1)) :=
    fun z => S.vel w W.rm z.2 with hf
  have hfm : AEStronglyMeasurable f W.ν := S.aestronglyMeasurable_velocity w W
  have hfst : MeasurePreserving Prod.fst W.ν (euclidLaw S.D.b (S.D.W S.V S.E)) :=
    ⟨measurable_fst, W.fst⟩
  have h2 (x : g.X) : eLpNorm (fun z => f z x) 2 W.ν ≤
      ENNReal.ofReal (Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b)) +
        ENNReal.ofReal (Cp 2 * S.D.H a w x) := by
    have e : (fun z => f z x) = (fun z => S.vel w W.rm z.2 x -
        liftVelocity S.D S.V S.E w u z.1 x) +
        fun z => liftVelocity S.D S.V S.E w u z.1 x := by
      funext z
      simp [hf]
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add (W.diff x).2 ?_)
    have h3 := eLpNorm_comp_measurePreserving (p := 2)
      ((W.lift2 x).1).aestronglyMeasurable hfst
    exact h3.le.trans (W.lift2 x).2
  have h1 : eLpNorm f 2 W.ν ≤ S.momentConst w a Cp cp := by
    have h4 : eLpNorm f 2 W.ν ≤ eLpNorm (∑ x, fun z => ‖f z x‖) 2 W.ν := by
      refine eLpNorm_mono_real hfm fun z => ?_
      rw [Finset.sum_apply]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
        fun x => ?_
      exact Finset.single_le_sum (f := fun x => ‖f z x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ x)
    refine h4.trans ((eLpNorm_sum_le one_le_two).trans ?_)
    refine Finset.sum_le_sum fun x _ => ?_
    rw [eLpNorm_norm _ (S.aestronglyMeasurable_vel_snd w W x)]
    exact h2 x
  have h5 : ∫⁻ z, ‖z.2.2‖ₑ ^ 2 ∂(S.joint w W) = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂W.ν :=
    lintegral_map' ((measurable_snd.comp measurable_snd).enorm.pow_const 2).aemeasurable
      (S.aemeasurable_jointMap w W)
  have h6 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂W.ν = eLpNorm f 2 W.ν ^ 2 := by
    have h7 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := W.ν) two_ne_zero hfm
    have h8 (b : ℝ≥0∞) : b ^ ((2 : ℝ≥0) : ℝ) = b ^ 2 := by
      rw [NNReal.coe_ofNat, ← ENNReal.rpow_natCast]
      norm_num
    simp only [h8, ENNReal.coe_ofNat] at h7
    exact h7.symm
  rw [h5, h6]
  exact pow_le_pow_left' h1 2

theorem eLpNorm_spin_joint_le {K : ℝ≥0} (hK : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord S.D.trunc τ z - cutCoord S.D.trunc τ z'‖ ≤ K * ‖z - z'‖) (x : g.X) :
    eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      (z.2.1 x : Amb (d + 1)) - S.D.q S.V S.E z.1 x) 2 (S.joint w W) ≤
      ENNReal.ofReal (2 * K * (Cp 2 * Real.exp (-cp 2 * S.D.b))) := by
  have hfc : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d =>
      (z.2.1 x : Amb (d + 1)) - S.D.q S.V S.E z.1 x :=
    (continuous_subtype_val.comp ((continuous_apply x).comp
      (continuous_fst.comp continuous_snd))).sub ((S.continuous_q_site x).comp continuous_fst)
  unfold joint
  rw [eLpNorm_map_measure hfc.aestronglyMeasurable (S.aemeasurable_jointMap w W)]
  have e : (fun z : EuclidCoords g.X d × SpinVelocity g d =>
        (z.2.1 x : Amb (d + 1)) - S.D.q S.V S.E z.1 x) ∘ S.jointMap w W.rm =
      fun z => S.D.q S.V S.E z.2 x - S.D.q S.V S.E z.1 x := rfl
  rw [e]
  have hcm : Continuous fun z : EuclidCoords g.X d × EuclidCoords g.X d =>
      S.D.q S.V S.E z.2 x - S.D.q S.V S.E z.1 x :=
    ((S.continuous_q_site x).comp continuous_snd).sub
      ((S.continuous_q_site x).comp continuous_fst)
  have hle (z : EuclidCoords g.X d × EuclidCoords g.X d) :
      ‖S.D.q S.V S.E z.2 x - S.D.q S.V S.E z.1 x‖ ≤ 2 * K * ‖euclidSite (z.2 - z.1) x‖ := by
    have e2 : euclidSite (z.2 - z.1) x = euclidSite z.2 x - euclidSite z.1 x := by
      ext a
      simp [euclidSite]
    have h := S.dist_q_le hK z.2 z.1 x
    rw [← e2] at h
    exact h
  have h1 : eLpNorm (fun z => S.D.q S.V S.E z.2 x - S.D.q S.V S.E z.1 x) 2 W.ν ≤
      ENNReal.ofReal (2 * K) * eLpNorm (fun z => euclidSite (z.2 - z.1) x) 2 W.ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcm.aestronglyMeasurable (Eventually.of_forall hle) 2
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * K)]
  exact mul_le_mul_right (W.site x).2 _

theorem eLpNorm_vel_joint_le (x : g.X) :
    eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      z.2.2 x - liftVelocity S.D S.V S.E w u z.1 x) 2 (S.joint w W) ≤
      ENNReal.ofReal (Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b)) := by
  have hm : AEStronglyMeasurable (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      z.2.2 x - liftVelocity S.D S.V S.E w u z.1 x) (S.joint w W) :=
    ((continuous_apply x).comp (continuous_snd.comp
      continuous_snd)).aestronglyMeasurable.sub
      ((W.lift2 x).1.aestronglyMeasurable.comp_measurePreserving
        ⟨measurable_fst, S.joint_fst w W⟩)
  unfold joint at hm ⊢
  rw [eLpNorm_map_measure hm (S.aemeasurable_jointMap w W)]
  exact (W.diff x).2

theorem joint_tangentSet : S.joint w W (tangentSet g d) = 1 := by
  have := W.prob
  unfold joint
  rw [Measure.map_apply_of_aemeasurable (S.aemeasurable_jointMap w W)
    isClosed_tangentSet.measurableSet]
  have e : S.jointMap w W.rm ⁻¹' tangentSet g d = univ :=
    eq_univ_of_forall fun z x => S.inner_vel w W.rm z.2 x
  rw [e, measure_univ]

theorem integral_joint_spin {F : Config g.X (d + 1) → ℝ} (hF : Continuous F) :
    ∫ z, F z.2.1 ∂(S.joint w W) =
      ∫ z, F (S.spin z) ∂euclidLaw S.D.b (S.D.WM S.V S.E m) := by
  have h : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d => F z.2.1 :=
    hF.comp (continuous_fst.comp continuous_snd)
  unfold joint
  have h' : Continuous fun z => F (S.spin z) := hF.comp S.continuous_spin
  rw [integral_map (S.aemeasurable_jointMap w W) h.aestronglyMeasurable, ← W.snd,
    integral_map measurable_snd.aemeasurable h'.aestronglyMeasurable]
  rfl

/-- The derivative identity at one wall, written with the joint law. -/
theorem fderiv_familyMean_joint (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) {γ : ℝ}
    (hconv : EuclidPotential (S.D.WM S.V S.E m) γ)
    (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0) {T : Config g.X (d + 1) → ℝ}
    (hT : ContDiffOn ℝ ∞ (normalizedExtension T) (ambientChart univ)) :
    fderiv ℝ (normalizedExtension (S.familyMean m T)) S.v0 w =
      ∫ z, testD T z ∂(S.joint w W) := by
  have h1 := continuous_testD (g := g) (d := d) hT
  rw [S.fderiv_familyMean w hρ hconv hw W.solves hT]
  unfold joint
  rw [integral_map (S.aemeasurable_jointMap w W) h1.aestronglyMeasurable]
  have h2 : AEStronglyMeasurable (fun z =>
      fderiv ℝ (normalizedExtension T) (S.D.q S.V S.E z)
        (fun x => S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) W.rm z x))
      (W.ν.map Prod.snd) := by
    rw [W.snd]
    have h3 : AEStronglyMeasurable (fun z => fun x => S.vel w W.rm z x)
        (euclidLaw S.D.b (S.D.WM S.V S.E m)) :=
      (AEMeasurable.of_eval fun x =>
        (S.aemeasurable_vel w (S.aestronglyMeasurable_rm w W) x).aemeasurable
        ).aestronglyMeasurable
    have h4 : Continuous fun z =>
        fderiv ℝ (normalizedExtension T) (Bg.ambientConfig (S.spin z)) :=
      (continuous_fderiv_test hT).comp S.continuous_spin
    have h5 := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (h4.aestronglyMeasurable.prodMk h3)
    refine h5.congr (Eventually.of_forall fun z => ?_)
    change fderiv ℝ (normalizedExtension T) (Bg.ambientConfig (S.spin z))
      (fun x => S.vel w W.rm z x) = _
    refine congrArg _ (funext fun x => ?_)
    rw [S.velocity_eq w hw]
    rfl
  rw [← W.snd, integral_map measurable_snd.aemeasurable h2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = fderiv ℝ (normalizedExtension T) (Bg.ambientConfig (S.spin z.2))
    (S.vel w W.rm z.2)
  refine congrArg _ (funext fun x => ?_)
  rw [S.velocity_eq w hw]
  rfl

end Setup

end SigmaModel.GradCompactLift
