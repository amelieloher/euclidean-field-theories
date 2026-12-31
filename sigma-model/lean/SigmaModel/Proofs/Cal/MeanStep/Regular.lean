module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Stiff.Taylor.Setting
public import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame
public import SigmaModel.Proofs.Cal.MeanStep.Paths
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The regular mean of one spin, for CalMeanStep, P2:L5000–5009
The compact mean of one residual spin differs from its mean under the regular coordinate law by
the wall coupling, and the regular mean differs from the predicted spin by the mean and the second
moment of the coordinate and by the defect of the radius.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace SigmaModel.CalMeanStep

open Compact Stiff Grad

variable {d : ℕ}

/-- The square root factor of the spin chart is nonexpansive on small coordinates. -/
theorem abs_sqrt_sub_le {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    |Real.sqrt (1-s^2) - Real.sqrt (1-t^2)| ≤ |s-t| := by
  have hs2 : (1/2 : ℝ) ≤ Real.sqrt (1-s^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have ht2 : (1/2 : ℝ) ≤ Real.sqrt (1-t^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h1 : Real.sqrt (1-s^2) ^ 2 = 1-s^2 := Real.sq_sqrt (by nlinarith)
  have h2 : Real.sqrt (1-t^2) ^ 2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  have h : |Real.sqrt (1-s^2) - Real.sqrt (1-t^2)| *
      (Real.sqrt (1-s^2) + Real.sqrt (1-t^2)) = |s-t| * (s+t) := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (1-s^2) + Real.sqrt (1-t^2) by positivity),
      ← abs_of_nonneg (show 0 ≤ s+t by positivity), ← abs_mul, ← abs_mul]
    rw [show (Real.sqrt (1-s^2) - Real.sqrt (1-t^2)) *
        (Real.sqrt (1-s^2) + Real.sqrt (1-t^2)) = -((s-t)*(s+t)) by
      linear_combination h1 - h2, abs_neg]
  have h3 := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) ≤ Real.sqrt (1-s^2) + Real.sqrt (1-t^2) by linarith)
    (abs_nonneg (Real.sqrt (1-s^2) - Real.sqrt (1-t^2)))
  have h4 := mul_le_mul_of_nonneg_left (show s+t ≤ 1 by linarith) (abs_nonneg (s-t))
  linarith

/-- The truncated coordinate is Lipschitz uniformly in the cutoff. -/
theorem exists_lipschitz_cutCoord (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord χ τ z - cutCoord χ τ z'‖ ≤ Λ * ‖z - z'‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (ConditionalTaylor.cutMap_support (d := d) χ)
    (ConditionalTaylor.cutMap_smooth (d := d) χ) (by simp)
  refine ⟨K, K.coe_nonneg, fun τ hτ z z' => ?_⟩
  have h (w : Amb d) : cutCoord χ τ w = τ • ConditionalTaylor.cutMap χ (τ⁻¹ • w) := by
    unfold cutCoord ConditionalTaylor.cutMap
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm,
      smul_smul τ, mul_inv_cancel₀ hτ.ne', one_smul]
  have h1 := hK.norm_sub_le (τ⁻¹ • z) (τ⁻¹ • z')
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le] at h1
  rw [h, h, ← smul_sub, norm_smul, Real.norm_of_nonneg hτ.le]
  refine (mul_le_mul_of_nonneg_left h1 hτ.le).trans_eq ?_
  field_simp

theorem spinAt_sub_le {T : Amb (d+1)} (hT : ‖T‖ = 1) (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {u v : Amb d} (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2) :
    ‖spinAt T E u - spinAt T E v‖ ≤ 2 * ‖u-v‖ := by
  have h : spinAt T E u - spinAt T E v =
      (Real.sqrt (1-‖u‖^2) - Real.sqrt (1-‖v‖^2)) • T + E (u-v) := by
    unfold spinAt
    rw [map_sub, sub_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, Real.norm_eq_abs, E.norm_map, two_mul]
  refine add_le_add ?_ le_rfl
  exact (abs_sqrt_sub_le (norm_nonneg _) hu (norm_nonneg _) hv).trans
    (abs_norm_sub_norm_le u v)

/-- The mean of the truncated spin about a centre on the ray of `T`. -/
theorem radial_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Amb (d+1)} (hT : ‖T‖ = 1) (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {z : Ω → Amb d} (hz : MemLp z 2 μ) (ρ : ℝ) :
    ‖(∫ a, spinAt T E (cutCoord χ τ (z a)) ∂μ) - ρ • T‖ ≤
      |1-ρ| + ‖∫ a, z a ∂μ‖ + (1 + 32/τ) * ∫ a, ‖z a‖^2 ∂μ := by
  let u : Ω → Amb d := fun a => cutCoord χ τ (z a)
  have hcut : Continuous (cutCoord (d := d) χ τ) := by
    unfold cutCoord
    exact (χ.smooth.continuous.comp (continuous_norm.div_const _)).smul continuous_id
  have hum : AEStronglyMeasurable u μ := hcut.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have huτ (a : Ω) : ‖u a‖ ≤ τ/16 := RegularSizeEstimate.norm_cutCoord_le_upper χ hτ (z a)
  have huz (a : Ω) : ‖u a‖ ≤ ‖z a‖ := by
    dsimp only [u, cutCoord]
    rw [norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2
  have hdiff (a : Ω) : ‖u a - z a‖ ≤ 32/τ * ‖z a‖^2 := by
    by_cases h : ‖z a‖/τ ≤ 1/32
    · have h0 : u a = z a := by
        dsimp only [u, cutCoord]
        rw [χ.one _ h, one_smul]
      rw [h0, sub_self, norm_zero]
      positivity
    · have h1 : ‖u a - z a‖ ≤ ‖z a‖ := by
        have he : u a - z a = (χ.f (‖z a‖/τ) - 1) • z a := by
          dsimp only [u, cutCoord]
          rw [sub_smul, one_smul]
        rw [he, norm_smul, Real.norm_eq_abs]
        refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ?_)
        have := χ.bounds (‖z a‖/τ)
        constructor <;> linarith
      refine h1.trans ?_
      rw [not_le, lt_div_iff₀ hτ] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      nlinarith [norm_nonneg (z a)]
  have hsq : Integrable (fun a => ‖z a‖^2) μ := hz.integrable_norm_pow two_ne_zero
  have hzi : Integrable z μ := hz.integrable one_le_two
  have hui : Integrable u μ := Integrable.of_bound hum (τ/16) (ae_of_all _ huτ)
  let s : Ω → ℝ := fun a => Real.sqrt (1-‖u a‖^2)
  have hsm : AEStronglyMeasurable s μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hum.norm.pow 2))
  have hs1 (a : Ω) : s a ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    nlinarith [sq_nonneg ‖u a‖]
  have hs2 (a : Ω) : 1 - s a ≤ ‖z a‖^2 := by
    have h1 : ‖u a‖ ≤ 1 := (huτ a).trans (by linarith)
    have h2 : 1-‖u a‖^2 ≤ s a := by
      refine Real.le_sqrt_of_sq_le ?_
      have h3 : 0 ≤ 1-‖u a‖^2 := by nlinarith [norm_nonneg (u a)]
      nlinarith [sq_nonneg ‖u a‖]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (huz a) 2
    linarith
  have hsi : Integrable s μ := by
    refine Integrable.of_bound hsm 1 (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ s a from Real.sqrt_nonneg _)]
    exact hs1 a
  have hEu : Integrable (fun a => E (u a)) μ := E.toContinuousLinearMap.integrable_comp hui
  have hint : (∫ a, spinAt T E (u a) ∂μ) - ρ • T =
      ((∫ a, s a ∂μ) - ρ) • T + E (∫ a, u a ∂μ) := by
    change (∫ a, (s a • T + E (u a)) ∂μ) - ρ • T = _
    have h1 : (∫ a, E (u a) ∂μ) = E (∫ a, u a ∂μ) :=
      E.toContinuousLinearMap.integral_comp_comm hui
    rw [integral_add (hsi.smul_const T) hEu, integral_smul_const, h1, sub_smul]
    abel
  have hA : |(∫ a, s a ∂μ) - ρ| ≤ |1-ρ| + ∫ a, ‖z a‖^2 ∂μ := by
    have h1 : (∫ a, s a ∂μ) - ρ = (1-ρ) - ∫ a, (1 - s a) ∂μ := by
      rw [integral_sub (integrable_const _) hsi, integral_const, probReal_univ, one_smul]
      ring
    have h2 : 0 ≤ ∫ a, (1 - s a) ∂μ :=
      integral_nonneg fun a => sub_nonneg.mpr (hs1 a)
    have h3 : (∫ a, (1 - s a) ∂μ) ≤ ∫ a, ‖z a‖^2 ∂μ :=
      integral_mono ((integrable_const _).sub hsi) hsq hs2
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h2]
    linarith
  have hB : ‖∫ a, u a ∂μ‖ ≤ ‖∫ a, z a ∂μ‖ + 32/τ * ∫ a, ‖z a‖^2 ∂μ := by
    have h1 : (∫ a, u a ∂μ) = (∫ a, z a ∂μ) + ∫ a, (u a - z a) ∂μ := by
      rw [integral_sub hui hzi]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hsq.const_mul _) (ae_of_all _ hdiff)
  change ‖(∫ a, spinAt T E (u a) ∂μ) - ρ • T‖ ≤ _
  rw [hint]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, Real.norm_eq_abs, E.norm_map]
  refine (add_le_add hA hB).trans_eq ?_
  ring

/-- The mean of a chart field moves by at most `Λ ε` along a coupling of coordinates. -/
theorem coupling_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ μ' : Measure Ω}
    {ν : Measure (Ω × Ω)} [IsProbabilityMeasure ν] (hc : Bg.IsCoupling μ μ' ν)
    {Y : Type*} [NormedAddCommGroup Y] (z : Ω → Y)
    (hz : MemLp (fun p : Ω × Ω => z p.2 - z p.1) 2 ν) {f : Ω → ℝ} (hf : Measurable f)
    {M Λ : ℝ} (hM : ∀ a, |f a| ≤ M) (hΛ : 0 ≤ Λ)
    (hlip : ∀ a a', |f a - f a'| ≤ Λ * ‖z a - z a'‖) :
    |(∫ a, f a ∂μ') - ∫ a, f a ∂μ| ≤
      Λ * euclidLp ν 2 (fun p => z p.2 - z p.1) := by
  have h1 : (∫ a, f a ∂μ) = ∫ p, f p.1 ∂ν := by
    rw [← hc.1, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have h2 : (∫ a, f a ∂μ') = ∫ p, f p.2 ∂ν := by
    rw [← hc.2, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have hi1 : Integrable (fun p : Ω × Ω => f p.1) ν :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable M
      (ae_of_all _ fun p => hM p.1)
  have hi2 : Integrable (fun p : Ω × Ω => f p.2) ν :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
      (ae_of_all _ fun p => hM p.2)
  have hn : Integrable (fun p : Ω × Ω => ‖z p.2 - z p.1‖) ν := (hz.integrable one_le_two).norm
  rw [h1, h2, ← integral_sub hi2 hi1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hn.const_mul Λ)
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hlip _ _)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hΛ
  rw [integral_norm_eq_lintegral_enorm hz.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hz.aestronglyMeasurable]
  exact ENNReal.toReal_mono hz.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- The inner product with one spin, read on normalized ambient fields, is smooth. -/
private theorem smooth_spin {X : Type*} [Fintype X] (u : Amb (d+1)) (x : X) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun q : Config X (d+1) => ⟪u, (q x : Amb (d+1))⟫))
      (ambientChart Set.univ) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : X → Amb (d+1) => ⟪u, ‖w x‖⁻¹ • w x⟫)
      (ambientChart Set.univ) := by
    rintro w ⟨hw, -⟩
    have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : X → Amb (d+1) => v x) w :=
      contDiffAt_apply ℝ _ x w
    exact (contDiffAt_const.inner ℝ
      (((hx.norm ℝ (hw x)).inv (norm_ne_zero_iff.mpr (hw x))).smul hx)).contDiffWithinAt
  refine h.congr fun w hw => ?_
  obtain ⟨hw, -⟩ := hw
  rw [normalizedExtension, dite_eq_left hw]
  rfl

private theorem normalizedExtension_coe {X E : Type*} [Zero E] (F : Config X (d+1) → E)
    (q : Config X (d+1)) : normalizedExtension F (fun x => (q x : Amb (d+1))) = F q := by
  have hq (x : X) : ‖(q x : Amb (d+1))‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).2
  have h (x : X) : (q x : Amb (d+1)) ≠ 0 := by
    intro h
    have := hq x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [normalizedExtension, dite_eq_left h]
  congr 1
  funext x
  apply Subtype.ext
  change ‖(q x : Amb (d+1))‖⁻¹ • (q x : Amb (d+1)) = _
  rw [hq x, inv_one, one_smul]

/-- The compact mean of one spin agrees with the regular mean up to the wall coupling. -/
theorem compact_mean_sub_le (hN : GradNormalizedWallLimit.Stmt) (hd : 2 ≤ d)
    {g : Grid} (D : ConditionalData g d)
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hI : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hchart : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
      D.q V E z ∈ ambientChart (chart (D.tests.τ/2)))
    (hconv : ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ)
    (hpos : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    [IsFiniteMeasure (compactResidual D V)]
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord D.trunc τ z - cutCoord D.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    {ε : ℝ} {N₁ : ℕ} (hcoup : ∀ N ≥ N₁, ∃ ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d),
      IsProbabilityMeasure ν ∧
      Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν ∧
      ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) 2 ν ∧
        euclidLp ν 2 (fun z => euclidSite (z.2-z.1) x) ≤ ε)
    (x : g.X) :
    ‖(∫ q, (q x : Amb (d+1)) ∂compactResidual D V) -
      ∫ z, D.q V E z x ∂euclidLaw D.b (D.W V E)‖ ≤ 2*Λ*ε := by
  have hTx : ‖D.pred V x‖ = 1 := (hE x).1
  obtain ⟨e, he⟩ := (hE x).2.1
  have hself : D.localFrame V E V = E := by
    funext y v
    have h0 : ⟪D.pred V y, E y v⟫ = 0 := (hE y).2.2 v
    change transport (D.pred V y) (D.pred V y) (E y v) = E y v
    rw [transport, h0, zero_div, zero_smul, sub_zero]
  have hfam (m : ℕ) : D.family V E (some m) V = D.WM V E m := by
    change D.WM V (D.localFrame V E V) m = _
    rw [hself]
  have hcutu (y : Amb d) : ‖cutCoord D.trunc D.tests.τ y‖ ≤ 1/2 :=
    (RegularSizeEstimate.norm_cutCoord_le_upper D.trunc hτ y).trans (by linarith)
  let Q : EuclidCoords g.X d → Amb (d+1) := fun z => D.q V E z x
  have hQlip (z z' : EuclidCoords g.X d) :
      ‖Q z - Q z'‖ ≤ 2*Λ*‖euclidSite z x - euclidSite z' x‖ := by
    change ‖spinAt (D.pred V x) (E x) _ - spinAt (D.pred V x) (E x) _‖ ≤ _
    rw [he]
    refine (spinAt_sub_le hTx e (hcutu _) (hcutu _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip _ hτ _ _) two_pos.le
  have hsite : Continuous fun z : EuclidCoords g.X d => euclidSite z x := by
    unfold euclidSite
    fun_prop
  have hQc : Continuous Q := by
    have hcut : Continuous (cutCoord (d := d) D.trunc D.tests.τ) := by
      unfold cutCoord
      exact (D.trunc.smooth.continuous.comp (continuous_norm.div_const _)).smul continuous_id
    change Continuous fun z => spinAt (D.pred V x) (E x) _
    rw [he]
    unfold spinAt
    have hc := hcut.comp hsite
    exact ((Real.continuous_sqrt.comp (continuous_const.sub (hc.norm.pow 2))).smul
      continuous_const).add (e.continuous.comp hc)
  have hQ1 (z : EuclidCoords g.X d) : ‖Q z‖ = 1 := (hchart z).1 x
  have hcompact : Integrable (fun q : Config g.X (d+1) => (q x : Amb (d+1)))
      (compactResidual D V) := by
    refine Integrable.of_bound
      (continuous_subtype_val.comp (continuous_apply x)).aestronglyMeasurable 1
      (ae_of_all _ fun q => ?_)
    exact (mem_sphere_zero_iff_norm.mp (q x).2).le
  have key (u : Amb (d+1)) (hu : ‖u‖ ≤ 1) :
      |⟪u, (∫ q, (q x : Amb (d+1)) ∂compactResidual D V) -
        ∫ z, Q z ∂euclidLaw D.b (D.W V E)⟫| ≤ 2*Λ*ε := by
    let F : Config g.X (d+1) → ℝ := fun q => ⟪u, (q x : Amb (d+1))⟫
    have hlim := hN d hd g D c B a csp M' p Cc ac Ch ch vh M Ader j hI V hV E hE hcen hchart
      hconv hpos F (smooth_spin u x) 0 zero_le_one Fin.elim0 Fin.elim0
    have hjet (G : Config g.Y (d+1) → ℝ) : jet G V Fin.elim0 Fin.elim0 = G V := by
      unfold jet
      rw [iteratedFDeriv_zero_apply, normalizedExtension_coe]
    simp only [hjet] at hlim
    have hf (z : EuclidCoords g.X d) :
        normalizedExtension F (D.q V (D.localFrame V E V) z) = ⟪u, Q z⟫ := by
      rw [hself]
      have h0 (y : g.X) : D.q V E z y ≠ 0 := by
        intro h
        have := (hchart z).1 y
        rw [h, norm_zero] at this
        exact zero_ne_one this
      rw [normalizedExtension, dite_eq_left h0]
      change ⟪u, ‖D.q V E z x‖⁻¹ • D.q V E z x⟫ = _
      rw [(hchart z).1 x, inv_one, one_smul]
    simp only [hf, hfam] at hlim
    have hbound : ∀ᶠ m in atTop,
        |(∫ z, ⟪u, Q z⟫ ∂euclidLaw D.b (D.WM V E m)) -
          ∫ z, ⟪u, Q z⟫ ∂euclidLaw D.b (D.W V E)| ≤ 2*Λ*ε := by
      filter_upwards [eventually_ge_atTop N₁] with m hm
      obtain ⟨ν, hν, hc, hz⟩ := hcoup m hm
      have hsub : (fun p : EuclidCoords g.X d × EuclidCoords g.X d =>
          euclidSite p.2 x - euclidSite p.1 x) = fun p => euclidSite (p.2-p.1) x := by
        funext p
        rfl
      have h := coupling_integral_le hc (fun z => euclidSite z x) (hsub ▸ (hz x).1)
        (f := fun z => ⟪u, Q z⟫) (continuous_const.inner hQc).measurable
        (M := 1) (Λ := 2*Λ)
        (fun z => (abs_real_inner_le_norm _ _).trans
          (by rw [hQ1, mul_one]; exact hu))
        (by positivity) (fun z z' => by
          rw [← inner_sub_right]
          refine (abs_real_inner_le_norm _ _).trans ?_
          exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hQlip z z'))
      rw [hsub] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hz x).2 (by positivity))
    have h := le_of_tendsto ((hlim.sub_const _).abs) hbound
    have hQi : Integrable Q (euclidLaw D.b (D.W V E)) := by
      obtain ⟨m, hm⟩ := hbound.exists_forall_of_atTop
      obtain ⟨ν, hν, hc, -⟩ := hcoup (max m N₁) (le_max_right _ _)
      have : IsProbabilityMeasure (euclidLaw D.b (D.W V E)) := by
        rw [← hc.1]
        exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hν
      exact Integrable.of_bound hQc.aestronglyMeasurable 1 (ae_of_all _ fun z => (hQ1 z).le)
    rw [inner_sub_right, ← integral_inner hcompact, ← integral_inner hQi]
    exact h
  set v := (∫ q, (q x : Amb (d+1)) ∂compactResidual D V) -
    ∫ z, Q z ∂euclidLaw D.b (D.W V E) with hv
  change ‖v‖ ≤ _
  have h0 := key 0 (by simp)
  rw [inner_zero_left, abs_zero] at h0
  rcases eq_or_ne v 0 with h | h
  · rw [h, norm_zero]
    exact h0
  · have h1 := key (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul, abs_norm] at h1
    exact h1

end SigmaModel.CalMeanStep
