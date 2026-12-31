module

public import SigmaModel.Proofs.Grad.CompactLift.Identity

/-!
What the conditional coupling of `GradCompactLift.Stmt` (Paper 2, P2:L2510–2515, L3186) gives at
one wall index: the velocity of the regularized response is tangent and close to the given lift,
and the two configurations are close.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

/-! ## The cut coordinates are Lipschitz, uniformly in the cutoff -/

theorem exists_lipschitz_cut (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ K : ℝ≥0, ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord χ τ z - cutCoord χ τ z'‖ ≤ K * ‖z - z'‖ := by
  obtain ⟨K, hK⟩ := (contDiff_cutCoord (d := d) χ one_pos
    ).lipschitzWith_of_hasCompactSupport (hasCompactSupport_cutCoord χ one_pos) (by simp)
  refine ⟨K, fun τ hτ z z' => ?_⟩
  have h (z : Amb d) : cutCoord χ τ z = τ • cutCoord χ 1 (τ⁻¹ • z) := by
    unfold cutCoord
    rw [div_one, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_eq_div, smul_comm,
      smul_inv_smul₀ hτ.ne']
  rw [h z, h z', ← smul_sub, norm_smul, Real.norm_of_nonneg hτ.le]
  have h1 := hK.norm_sub_le (τ⁻¹ • z) (τ⁻¹ • z')
  rw [← smul_sub τ⁻¹ z, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le] at h1
  refine (mul_le_mul_of_nonneg_left h1 hτ.le).trans_eq ?_
  field_simp

theorem abs_sqrt_sub_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a ≤ 1/2) (hc' : c ≤ 1/2) :
    |Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - c ^ 2)| ≤ |a - c| := by
  have h (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2) : 1 / 2 ≤ Real.sqrt (1 - a ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have h1 := h a ha ha'
  have h2 := h c hc hc'
  have e1 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have e2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  set s := Real.sqrt (1 - a ^ 2)
  set t := Real.sqrt (1 - c ^ 2)
  have h3 : (s - t) * (s + t) = (c - a) * (c + a) := by linear_combination e1 - e2
  have h4 := congrArg abs h3
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ s + t by linarith),
    abs_of_nonneg (show 0 ≤ c + a by linarith), abs_sub_comm c a] at h4
  calc |s - t| ≤ |s - t| * (s + t) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |a - c| * (c + a) := h4
    _ ≤ |a - c| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)

namespace Setup

variable (S : Setup g d) (w : g.Y → Amb (d + 1))

theorem q_eq (z : EuclidCoords g.X d) (x : g.X) :
    S.D.q S.V S.E z x =
      Real.sqrt (1 - ‖cuts S.D z x‖ ^ 2) • S.T0 x + S.F0 x (cuts S.D z x) := by
  rw [S.F0_apply]
  rfl

theorem norm_q (z : EuclidCoords g.X d) (x : g.X) : ‖S.D.q S.V S.E z x‖ = 1 := (S.chartq z).1 x

theorem contDiff_q : ContDiff ℝ ∞ (S.D.q S.V S.E) := by
  have hc : ContDiff ℝ ∞ (cuts S.D : EuclidCoords g.X d → g.X → Amb d) :=
    (temperate_cuts S.D S.tau_pos).1
  refine contDiff_pi.mpr fun x => contDiff_iff_contDiffAt.mpr fun z => ?_
  have h1 : (fun u => S.D.q S.V S.E u x) = fun u => qc S.D S.p0 (cuts S.D u) x := by
    funext u
    rw [S.qc_p0]
  rw [h1]
  have hg := S.base_good0 z
  have h2 := S.at_qc hg.1 x (hg.2.1 x) (hg.2.2.1 x)
  have h3 : ContDiffAt ℝ ∞ (fun u => (S.p0, cuts S.D u)) z :=
    contDiffAt_const.prodMk hc.contDiffAt
  exact ContDiffAt.comp z (g := fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2 x)
    (f := fun u => (S.p0, cuts S.D u)) h2 h3

theorem contDiff_W : ContDiff ℝ ∞ (S.D.W S.V S.E) := by
  have hc : ContDiff ℝ ∞ (cuts S.D : EuclidCoords g.X d → g.X → Amb d) :=
    (temperate_cuts S.D S.tau_pos).1
  have e : S.D.W S.V S.E = fun z => coreA S.D S.p0 (cuts S.D z) +
      noiseP S.D S.p0 (cuts S.D z) + S.D.quad (fun x => S.p0.2 x) (sites z) := by
    funext z
    have h := S.W_eq S.V S.F0 z fun x => S.qc_ne (S.base_good0 z) x
    rw [S.coe_F0] at h
    exact h
  rw [e]
  have hpair (z : EuclidCoords g.X d) : ContDiffAt ℝ ∞ (fun u => (S.p0, cuts S.D u)) z :=
    contDiffAt_const.prodMk hc.contDiffAt
  refine ContDiff.add (ContDiff.add ?_ ?_) ?_
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact ContDiffAt.comp z (g := fun y : Param g d × (g.X → Amb d) => coreA S.D y.1 y.2)
      (f := fun u => (S.p0, cuts S.D u)) (S.at_coreA (S.base_good0 z)) (hpair z)
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact ContDiffAt.comp z (g := fun y : Param g d × (g.X → Amb d) => noiseP S.D y.1 y.2)
      (f := fun u => (S.p0, cuts S.D u)) (S.at_noise (S.base_good z)) (hpair z)
  · have hs (x : g.X) : ContDiff ℝ ∞ fun z : EuclidCoords g.X d => S.p0.2 x (sites z x) :=
      ((S.p0.2 x).comp (siteL x)).contDiff
    unfold ConditionalData.quad
    refine ContDiff.div_const (ContDiff.sum fun x _ => ContDiff.sum fun y _ => ?_) _
    exact contDiff_const.mul ((hs x).inner ℝ (hs y))

theorem dist_q_le {K : ℝ≥0} (hK : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord S.D.trunc τ z - cutCoord S.D.trunc τ z'‖ ≤ K * ‖z - z'‖)
    (z z' : EuclidCoords g.X d) (x : g.X) :
    ‖S.D.q S.V S.E z x - S.D.q S.V S.E z' x‖ ≤
      2 * K * ‖euclidSite z x - euclidSite z' x‖ := by
  have hτ := S.tau_pos
  have hτ1 := S.tau_lt
  set c := cuts S.D z x with hc
  set c' := cuts S.D z' x with hc'
  have h1 : ‖c - c'‖ ≤ K * ‖euclidSite z x - euclidSite z' x‖ := hK _ hτ _ _
  have h2 : ‖c‖ ≤ 1 / 2 := (S.norm_cuts z x).trans (by linarith)
  have h3 : ‖c'‖ ≤ 1 / 2 := (S.norm_cuts z' x).trans (by linarith)
  have e : S.D.q S.V S.E z x - S.D.q S.V S.E z' x =
      (Real.sqrt (1 - ‖c‖ ^ 2) - Real.sqrt (1 - ‖c'‖ ^ 2)) • S.T0 x +
        S.F0 x (c - c') := by
    rw [S.q_eq, S.q_eq, ← hc, ← hc', map_sub]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, S.norm_T0, mul_one, S.norm_F0]
  have h4 := abs_sqrt_sub_le (norm_nonneg c) (norm_nonneg c') h2 h3
  have h5 := h4.trans (abs_norm_sub_norm_le c c')
  linarith

/-! ### The velocity -/

/-- The velocity of the response `r`. -/
@[expose] noncomputable def vel (r : EuclidCoords g.X d → EuclidTensor g.X d 1)
    (z : EuclidCoords g.X d) (x : g.X) : Amb (d + 1) :=
  frameVelocity S.D S.V w x (S.D.q S.V S.E z x) -
    fderiv ℝ (fun u => S.D.q S.V S.E u x) z (fun c => r z (fun _ => c))

theorem inner_frameVelocity (x : g.X) (y : Amb (d + 1)) :
    inner ℝ y (frameVelocity S.D S.V w x y) = 0 := by
  have hM := meanGenerator_skew S.D S.V w x y y
  rw [real_inner_comm (meanGenerator S.D S.V w x y) y] at hM
  rw [S.frameVelocity_apply, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (S.T0 x) y,
    real_inner_comm (dotT S.D S.V w x - meanGenerator S.D S.V w x (S.T0 x)) y]
  have h0 : inner ℝ y (meanGenerator S.D S.V w x y) = 0 := by
    rw [real_inner_comm]
    linarith
  rw [h0]
  ring

theorem inner_vel (r : EuclidCoords g.X d → EuclidTensor g.X d 1) (z : EuclidCoords g.X d)
    (x : g.X) : inner ℝ (S.D.q S.V S.E z x) (S.vel w r z x) = 0 := by
  have h1 : DifferentiableAt ℝ (fun u => S.D.q S.V S.E u x) z := S.differentiableAt_q z x
  have h2 := h1.hasFDerivAt.norm_sq
  have h3 : (fun u => ‖S.D.q S.V S.E u x‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext u
    rw [S.norm_q, one_pow]
  rw [h3] at h2
  have h4 := h2.unique (hasFDerivAt_const (1 : ℝ) z)
  have h5 := congrArg (fun A : EuclidCoords g.X d →L[ℝ] ℝ => A (fun c => r z (fun _ => c))) h4
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
    nsmul_eq_mul] at h5
  have h6 : inner ℝ (S.D.q S.V S.E z x)
      (fderiv ℝ (fun u => S.D.q S.V S.E u x) z (fun c => r z (fun _ => c))) = 0 := by
    norm_num at h5
    exact h5
  unfold vel
  rw [inner_sub_right, S.inner_frameVelocity, h6, sub_zero]

theorem continuous_q_site (x : g.X) : Continuous fun z => S.D.q S.V S.E z x :=
  (continuous_apply x).comp S.contDiff_q.continuous

theorem aemeasurable_vel {μ : Measure (EuclidCoords g.X d)}
    {r : EuclidCoords g.X d → EuclidTensor g.X d 1}
    (hr : ∀ A, AEStronglyMeasurable (fun z => r z A) μ) (x : g.X) :
    AEStronglyMeasurable (fun z => S.vel w r z x) μ := by
  have h1 : AEStronglyMeasurable
      (fun z => fun c : EuclidCoord g.X d => r z (fun _ => c)) μ :=
    (AEMeasurable.of_eval fun c => (hr _).aemeasurable).aestronglyMeasurable
  have h2 : Continuous fun z => fderiv ℝ (fun u => S.D.q S.V S.E u x) z :=
    ((contDiff_pi.mp S.contDiff_q x).continuous_fderiv (by simp))
  have h3 : AEStronglyMeasurable (fun z => fderiv ℝ (fun u => S.D.q S.V S.E u x) z
      (fun c => r z (fun _ => c))) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (h2.aestronglyMeasurable.prodMk h1)
  exact ((frameVelocity S.D S.V w x).continuous.comp
    (S.continuous_q_site x)).aestronglyMeasurable.sub h3

/-! ### The data at one wall -/

/-- The estimates of the conditional coupling at the wall index `m`, for the given lift. -/
structure WallData (u : EuclidCoords g.X d → EuclidCoords g.X d) (a : ℝ)
    (Cp cp : ℝ≥0 → ℝ) (m : ℕ) where
  ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d)
  prob : IsProbabilityMeasure ν
  fst : ν.map Prod.fst = euclidLaw S.D.b (S.D.W S.V S.E)
  snd : ν.map Prod.snd = euclidLaw S.D.b (S.D.WM S.V S.E m)
  rm : EuclidCoords g.X d → EuclidTensor g.X d 1
  drm : EuclidCoords g.X d → EuclidIndex g.X d 1 → EuclidCoord g.X d → ℝ
  solves : EuclidSolves (j := 1) S.D.b (S.D.WM S.V S.E m)
    (fun z A => euclidGrad (S.D.variationW S.V S.E (some m)
      (gradVariation S.D S.V S.E w)) z (A 0)) rm drm
  site : ∀ x, MemLp (fun z => euclidSite (z.2 - z.1) x) 2 ν ∧
    eLpNorm (fun z => euclidSite (z.2 - z.1) x) 2 ν ≤
      ENNReal.ofReal (Cp 2 * Real.exp (-cp 2 * S.D.b))
  diff : ∀ x, MemLp (fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x) 2 ν ∧
    eLpNorm (fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x) 2 ν ≤
      ENNReal.ofReal (Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b))
  lift2 : ∀ x, MemLp (fun z => liftVelocity S.D S.V S.E w u z x) 2
      (euclidLaw S.D.b (S.D.W S.V S.E)) ∧
    eLpNorm (fun z => liftVelocity S.D S.V S.E w u z x) 2
      (euclidLaw S.D.b (S.D.W S.V S.E)) ≤ ENNReal.ofReal (Cp 2 * S.D.H a w x)
  lift4 : ∀ x, MemLp (fun z => liftVelocity S.D S.V S.E w u z x) 4
      (euclidLaw S.D.b (S.D.W S.V S.E)) ∧
    eLpNorm (fun z => liftVelocity S.D S.V S.E w u z x) 4
      (euclidLaw S.D.b (S.D.W S.V S.E)) ≤ ENNReal.ofReal (Cp 4 * S.D.H a w x)

theorem nonempty_wallData (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0)
    {u : EuclidCoords g.X d → EuclidCoords g.X d} (hu : IsResponse S.D S.V S.E w u)
    {a CE : ℝ} {Cp cp : ℝ≥0 → ℝ} {m : ℕ}
    (hvalid : (gradVariation S.D S.V S.E w).Valid S.D S.V S.E CE a)
    (hρ : Integrable (weight S.D.b (S.D.W S.V S.E)))
    (hc : ConditionalCoupling S.D S.V S.E m a CE Cp cp) : Nonempty (S.WallData w u a Cp cp m) := by
  obtain ⟨ν, hν, hcpl, h⟩ := hc
  have hb := S.b_pos
  have hfst : ν.map Prod.fst = euclidLaw S.D.b (S.D.W S.V S.E) := hcpl.1
  have hsnd : ν.map Prod.snd = euclidLaw S.D.b (S.D.WM S.V S.E m) := hcpl.2
  have hH (x : g.X) : 0 ≤ S.D.H a w x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  set μ := euclidLaw S.D.b (S.D.W S.V S.E) with hμ
  have hac : μ ≪ volume := by
    rw [hμ]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  -- the data at one exponent
  have key (p : ℝ≥0) (hp : 2 ≤ p) :
      (∀ x, MemLp (fun z => euclidSite (z.2 - z.1) x) (p : ℝ≥0∞) ν ∧
        euclidLp ν p (fun z => euclidSite (z.2 - z.1) x) ≤
          Cp p * Real.exp (-cp p * S.D.b)) ∧
      ∃ rm drm, EuclidSolves (j := 1) S.D.b (S.D.WM S.V S.E m)
          (fun z A => euclidGrad (S.D.variationW S.V S.E (some m)
            (gradVariation S.D S.V S.E w)) z (A 0)) rm drm ∧
        ∀ x, MemLp (fun z => liftVelocity S.D S.V S.E w u z x) (p : ℝ≥0∞) μ ∧
          eLpNorm (fun z => liftVelocity S.D S.V S.E w u z x) (p : ℝ≥0∞) μ ≤
            ENNReal.ofReal (Cp p * S.D.H a w x) ∧
          MemLp (fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x)
            (p : ℝ≥0∞) ν ∧
          eLpNorm (fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x)
              (p : ℝ≥0∞) ν ≤
            ENNReal.ofReal (Cp p * S.D.H a w x * Real.exp (-cp p * S.D.b)) := by
    obtain ⟨hsite, hv⟩ := h p hp
    refine ⟨hsite, ?_⟩
    obtain ⟨r, dr, rm, drm, hr, hrm, hx⟩ := hv _ hvalid
    refine ⟨rm, drm, hrm, fun x => ?_⟩
    obtain ⟨hY, hD, hle⟩ := hx x
    -- the given response is the opposite of `r`
    obtain ⟨du, hdu⟩ := hu
    have hneg := euclidSolves_neg_unique hb S.contDiff_W hρ hr
      (u' := fun z A => u z (A 0)) (du' := du) hdu
    have hlift : (fun z => S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z x)
        =ᵐ[μ] fun z => liftVelocity S.D S.V S.E w u z x := by
      filter_upwards [hac.ae_le hneg] with z hz
      rw [S.velocity_eq w hw]
      have h1 : u z = -fun c => r z (fun _ => c) := funext fun c => hz (fun _ => c)
      unfold liftVelocity
      rw [h1, map_neg, ← sub_eq_add_neg]
    have hY' := hY.ae_eq hlift
    have hfstae : (fun z : EuclidCoords g.X d × EuclidCoords g.X d =>
        S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z.1 x)
        =ᵐ[ν] fun z => liftVelocity S.D S.V S.E w u z.1 x := by
      refine ae_of_ae_map (μ := ν) (f := Prod.fst) measurable_fst.aemeasurable
        (p := fun z => S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z x =
          liftVelocity S.D S.V S.E w u z x) ?_
      rw [hfst]
      exact hlift
    have hDae : (fun z : EuclidCoords g.X d × EuclidCoords g.X d =>
        S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) rm z.2 x -
          S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z.1 x)
        =ᵐ[ν] fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x := by
      filter_upwards [hfstae] with z hz
      rw [hz, S.velocity_eq w hw]
      rfl
    have hD' := hD.ae_eq hDae
    have e1 : euclidLp μ p (fun z => S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z x) =
        (eLpNorm (fun z => liftVelocity S.D S.V S.E w u z x) (p : ℝ≥0∞) μ).toReal :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hlift)
    have e2 : euclidLp ν p (fun z =>
        S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) rm z.2 x -
          S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z.1 x) =
        (eLpNorm (fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x)
          (p : ℝ≥0∞) ν).toReal :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hDae)
    change euclidLp μ p (fun z => S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z x) +
      Real.exp (cp p * S.D.b) * euclidLp ν p (fun z =>
        S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) rm z.2 x -
          S.D.velocity S.V S.E (gradVariation S.D S.V S.E w) r z.1 x) ≤
      Cp p * S.D.H a w x at hle
    rw [e1, e2] at hle
    set A := (eLpNorm (fun z => liftVelocity S.D S.V S.E w u z x) (p : ℝ≥0∞) μ).toReal with hA
    set B := (eLpNorm (fun z => S.vel w rm z.2 x - liftVelocity S.D S.V S.E w u z.1 x)
      (p : ℝ≥0∞) ν).toReal with hB
    have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
    have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
    have he := Real.exp_pos (cp p * S.D.b)
    have h1 : A ≤ Cp p * S.D.H a w x := by
      have := mul_nonneg he.le hB0
      linarith
    have h2 : B ≤ Cp p * S.D.H a w x * Real.exp (-cp p * S.D.b) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he, mul_comm]
      linarith
    refine ⟨hY', ?_, hD', ?_⟩
    · rw [← ENNReal.ofReal_toReal hY'.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [← ENNReal.ofReal_toReal hD'.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal h2
  obtain ⟨hsite, rm, drm, hsol, hx⟩ := key 2 le_rfl
  have h24 : (2 : ℝ≥0) ≤ 4 := by norm_num
  obtain ⟨-, rm4, drm4, -, hx4⟩ := key 4 h24
  refine ⟨{ ν := ν, prob := hν, fst := hfst, snd := hsnd, rm := rm, drm := drm,
            solves := hsol, site := fun x => ?_, diff := fun x => ?_, lift2 := fun x => ?_,
            lift4 := fun x => ?_ }⟩
  · obtain ⟨h1, h2⟩ := hsite x
    simp only [ENNReal.coe_ofNat] at h1
    refine ⟨h1, ?_⟩
    rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h2
  · obtain ⟨-, -, h1, h2⟩ := hx x
    simp only [ENNReal.coe_ofNat] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hx x
    simp only [ENNReal.coe_ofNat] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hx4 x
    simp only [ENNReal.coe_ofNat] at h1 h2
    exact ⟨h1, h2⟩

end Setup

end SigmaModel.GradCompactLift
