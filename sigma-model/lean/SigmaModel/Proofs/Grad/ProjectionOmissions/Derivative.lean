module

public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral
public import SigmaModel.Defs.Grad.Metric

/-!
# The derivative of a projected test (P2:L3553–3556)

The test `G (q, V)` is averaged in `q` against the conditional law of the regular integral,
which itself depends on `V`. Given a joint law of the compact spin and its velocity which
differentiates every smooth test of `q` alone, the derivative of the average is the expectation
of the full derivative of `G` along the pair of velocities.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open SigmaModel.HistoryRegularIntegral SigmaModel.CompactMinimumTools
open scoped Topology

namespace SigmaModel.GradProjectionOmissions

variable {g : Grid} {n : ℕ}

/-- The extension of a test of the pair, evaluated at a compact fine spin. -/
theorem lift_elim (G : State g.X g.Y n → ℂ) (q : Config g.X n) (v : g.Y → Amb n)
    (hv : ∀ y, v y ≠ 0) :
    normalizedExtension (G ∘ splitState) (Sum.elim (Bg.ambientConfig q) v) =
      G (q, fun y => unitSpin (v y) (hv y)) := by
  have h : ∀ z, (Sum.elim (Bg.ambientConfig q) v : g.X ⊕ g.Y → Amb n) z ≠ 0 := by
    rintro (x | y)
    · exact CompactLocalCentres.spin_ne_zero (q x)
    · exact hv y
  rw [normalizedExtension_apply _ _ h]
  refine congrArg G (Prod.ext (funext fun x => ?_) rfl)
  exact CompactLocalCentres.unitSpin_coe (q x) (h (.inl x))

variable (A : RegularData g n)

/-- The conditional law lives on the residual support. -/
theorem ae_residual (V : Config g.Y n) :
    ∀ᵐ q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V,
      q ∈ chart A.t.τ ∧ ∀ x, residualChord q (A.S V) x ≤ 2 * A.t.σ := by
  have hc : MeasurableSet (chart A.t.τ : Set (Config g.X n)) :=
    (CompactMinimumTools.isOpen_chart A.t.τ).measurableSet
  have hcl : IsClosed {q : Config g.X n | ∀ x, residualChord q (A.S V) x ≤ 2 * A.t.σ} := by
    have he : {q : Config g.X n | ∀ x, residualChord q (A.S V) x ≤ 2 * A.t.σ} =
        ⋂ x, {q : Config g.X n | residualChord q (A.S V) x ≤ 2 * A.t.σ} := by
      ext q
      simp
    rw [he]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    unfold residualChord
    exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
  refine Filter.Eventually.and
    ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hc)) ?_
  rw [ae_iff]
  change g.conditionalFine A.φ A.t A.b A.U A.S A.Z V
    {q : Config g.X n | ∀ x, residualChord q (A.S V) x ≤ 2 * A.t.σ}ᶜ = 0
  rw [Grid.conditionalFine, withDensity_apply _ hcl.measurableSet.compl]
  refine setLIntegral_eq_zero hcl.measurableSet.compl fun q hq => ?_
  have hq' : ∃ x, 2 * A.t.σ < residualChord q (A.S V) x := by
    by_contra h
    push Not at h
    exact hq h
  obtain ⟨x, hx⟩ := hq'
  have hσ : 0 < A.t.σ := A.valid.2.2.2.2.2.2.2.2.2.2.1
  have hxi : A.t.ξ (residualChord q (A.S V) x) = 0 := by
    have hs := pow_lt_pow_left₀ hx (show 0 ≤ 2 * A.t.σ by positivity) two_ne_zero
    have h : ¬ residualChord q (A.S V) x ^ 2 / 2 < 2 * A.t.σ ^ 2 := by nlinarith
    exact ite_eq_right h
  have h0 : g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V = 0 := by
    unfold Grid.regularIntegrand
    rw [Finset.prod_eq_zero (Finset.mem_univ x) hxi, mul_zero]
  simp [h0]

/-- A test which is continuous on the fine chart is bounded on the residual support. -/
theorem ae_norm_le {E : Type*} [NormedAddCommGroup E] {V : Config g.Y n} (hV : V ∈ chart A.ρ)
    {f : Config g.X n → E} (hf : ContinuousOn f (chart A.t.τ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V,
      q ∈ chart A.t.τ ∧ ‖f q‖ ≤ M := by
  set K := {q : Config g.X n | ∀ x, residualChord q (A.S V) x ≤ 2 * A.t.σ} with hK
  have hcl : IsClosed K := by
    have he : K = ⋂ x, {q : Config g.X n | residualChord q (A.S V) x ≤ 2 * A.t.σ} := by
      ext q
      simp [hK]
    rw [he]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    unfold residualChord
    exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
  have hsub : K ⊆ chart A.t.τ := fun q hq e =>
    ((A.residual V hV q hq).1 e).trans A.margin
  obtain ⟨M, hM⟩ := hcl.isCompact.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨max M 0, le_max_right _ _, (ae_residual A V).mono fun q hq => ?_⟩
  exact ⟨hq.1, (hM q hq.2).trans (le_max_left _ _)⟩

/-- The positivity facts used to read the conditional law. -/
structure Guards : Prop where
  dim : 0 < n
  partition : ∀ r : State g.X g.Y n, r.1 ∈ chart A.t.τ → 0 ≤ A.Z r
  integrable : ∀ V ∈ chart A.ρ,
    IntegrableOn (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V)
      (chart A.t.τ) (productUnif g.X n)
  positive : ∀ V ∈ chart A.ρ, 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V

variable {A}

/-- The regular integral at an ambient coarse point. -/
@[expose] noncomputable def mass (A : RegularData g n) (v : g.Y → Amb n) : ℝ :=
  ∫ q, A.kernel (v, Bg.ambientConfig q) ∂productUnif g.X n

private theorem productUnif_finite (h : 0 < n) : IsFiniteMeasure (productUnif g.X n) := by
  have := isProbabilityMeasure_sphUnif h
  unfold productUnif
  infer_instance

/-- The conditional expectation as an integral against the ambient kernel. -/
theorem integral_law (hA : Guards A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : g.Y → Amb n) (hv : v ∈ ambientChart (chart A.ρ)) (H : Config g.X n → E) :
    ∫ q, H q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z (fun y => unitSpin (v y) (hv.choose y)) =
      (mass A v)⁻¹ • ∫ q, A.kernel (v, Bg.ambientConfig q) • H q ∂productUnif g.X n ∧
    mass A v = g.regularFactor A.φ A.t A.b A.U A.S A.Z
      (fun y => unitSpin (v y) (hv.choose y)) := by
  set V : Config g.Y n := fun y => unitSpin (v y) (hv.choose y) with hVdef
  have hV : V ∈ chart A.ρ := hv.choose_spec
  have hc : MeasurableSet (chart A.t.τ : Set (Config g.X n)) :=
    (CompactMinimumTools.isOpen_chart A.t.τ).measurableSet
  have hk : ∀ q : Config g.X n, A.kernel (v, Bg.ambientConfig q) =
      (chart A.t.τ).indicator (fun p => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z p V) q :=
    fun q => A.kernel_spin v hv.choose q
  have hm : mass A v = g.regularFactor A.φ A.t A.b A.U A.S A.Z V := by
    unfold mass
    simp_rw [hk]
    rw [integral_indicator hc]
    rfl
  refine ⟨?_, hm⟩
  have hpos := hA.positive V hV
  have hmeas : AEMeasurable (fun q => ENNReal.ofReal
      (g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V /
        g.regularFactor A.φ A.t A.b A.U A.S A.Z V))
      ((productUnif g.X n).restrict (chart A.t.τ)) :=
    ((hA.integrable V hV).aemeasurable.div_const _).ennreal_ofReal
  rw [Grid.conditionalFine, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top), ← integral_smul,
    ← integral_indicator hc, hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ chart A.t.τ
  · have h0 : 0 ≤ g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V := by
      unfold Grid.regularIntegrand
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (hA.partition (q, V) hq))
        (Finset.prod_nonneg fun x _ => ?_)
      unfold Tests.ξ
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    simp only [indicator_of_mem hq]
    rw [ENNReal.toReal_ofReal (div_nonneg h0 hpos.le), hk, indicator_of_mem hq,
      smul_smul, inv_mul_eq_div]
  · simp only [indicator_of_notMem hq]
    rw [hk, indicator_of_notMem hq, zero_smul, smul_zero]

variable (A) in
/-- The fine chart inside the pair. -/
@[expose] def pairChart : Set (g.X ⊕ g.Y → Amb n) :=
  ambientChart (splitState ⁻¹' {r : State g.X g.Y n | r.1 ∈ chart A.t.τ})

theorem isOpen_pairChart : IsOpen (pairChart A) := by
  refine isOpen_ambientChart ?_
  change IsOpen ((fun q : Config (g.X ⊕ g.Y) n => fun x => q (.inl x)) ⁻¹' chart A.t.τ)
  exact (CompactMinimumTools.isOpen_chart A.t.τ).preimage
    (continuous_pi fun x => continuous_apply (Sum.inl x : g.X ⊕ g.Y))

theorem elim_mem_pairChart {x : g.X → Amb n} {v : g.Y → Amb n}
    (hx : x ∈ ambientChart (chart A.t.τ)) (hv : ∀ y, v y ≠ 0) :
    Sum.elim x v ∈ pairChart A := by
  obtain ⟨hx0, hx⟩ := hx
  exact ⟨fun z => Sum.rec hx0 hv z, hx⟩

variable {G : State g.X g.Y n → ℂ}

/-- The joint kernel is smooth, with the fine variable on the whole sphere product. -/
private theorem contDiffOn_joint
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ((g.Y → Amb n) × (g.Y → Amb n)) × (g.X → Amb n) =>
        A.kernel (p.1.1, p.2) • normalizedExtension (G ∘ splitState) (Sum.elim p.2 p.1.2))
      ((ambientChart (chart A.ρ) ×ˢ ambientChart (chart A.ρ)) ×ˢ
        ambientChart (univ : Set (Config g.X n))) := by
  rintro p ⟨⟨h1, h2⟩, h3⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hmap : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ((g.Y → Amb n) × (g.Y → Amb n)) × (g.X → Amb n) => (p.1.1, p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  by_cases hq : p.2 ∈ ambientChart (chart A.t.τ)
  · have hk : ContDiffAt ℝ (⊤ : ℕ∞) A.kernel (p.1.1, p.2) :=
      A.kernel_smooth.contDiffAt
        (((isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)).prod
          (isOpen_ambientChart isOpen_univ)).mem_nhds ⟨h1, h3⟩)
    have he : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ((g.Y → Amb n) × (g.Y → Amb n)) × (g.X → Amb n) =>
          (Sum.elim p.2 p.1.2 : g.X ⊕ g.Y → Amb n)) :=
      (RegularData.packed_smooth (g := g) (n := n)).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hGp := hG.contDiffAt (isOpen_pairChart.mem_nhds (elim_mem_pairChart hq h2.choose))
    exact (hk.comp p hmap.contDiffAt).smul (hGp.comp p he.contDiffAt)
  · have h0 := A.kernel_eventually_zero (p := (p.1.1, p.2)) h1 h3.choose hq
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hmap.continuous.continuousAt.eventually h0] with z hz
    have h : A.kernel (z.1.1, z.2) = 0 := hz A.Z A.smoothZ
    rw [h, zero_smul]

private theorem ambient_mem_univ (q : Config g.X n) :
    Bg.ambientConfig q ∈ ambientChart (univ : Set (Config g.X n)) :=
  chart_ambient_coe _ (mem_univ q)

private theorem continuous_ambient :
    Continuous (Bg.ambientConfig : Config g.X n → g.X → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

/-- The average at two independent coarse points: one for the law, one for the test. -/
@[expose] noncomputable def two (A : RegularData g n) (G : State g.X g.Y n → ℂ)
    (p : (g.Y → Amb n) × (g.Y → Amb n)) : ℂ :=
  (mass A p.1)⁻¹ • ∫ q, A.kernel (p.1, Bg.ambientConfig q) •
    normalizedExtension (G ∘ splitState) (Sum.elim (Bg.ambientConfig q) p.2) ∂productUnif g.X n

private theorem contDiffOn_two (hA : Guards A)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (two A G)
      (ambientChart (chart A.ρ) ×ˢ ambientChart (chart A.ρ)) := by
  have := productUnif_finite (g := g) hA.dim
  have hU : IsOpen (ambientChart (chart (R := g.coarse) (n := n) A.ρ)) :=
    isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
  have hN := (compact_integral_on (productUnif g.X n) (hU.prod hU)
    (isOpen_ambientChart isOpen_univ) (contDiffOn_joint hG)
    (continuous_ambient (g := g) (n := n)) ambient_mem_univ).1
  have hM := (compact_integral_on (productUnif g.X n) hU
    (isOpen_ambientChart isOpen_univ) A.kernel_smooth
    (continuous_ambient (g := g) (n := n)) ambient_mem_univ).1
  refine ((hM.comp contDiff_fst.contDiffOn fun p hp => hp.1).inv fun p hp => ?_).smul hN
  obtain ⟨hv, -⟩ := hp
  change mass A p.1 ≠ 0
  rw [(integral_law hA p.1 hv (fun _ => (0 : ℝ))).2]
  exact (hA.positive _ hv.choose_spec).ne'

/-- The integrand of `two` is integrable. -/
private theorem integrable_joint (hA : Guards A)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    {v v' : g.Y → Amb n} (hv : v ∈ ambientChart (chart A.ρ))
    (hv' : v' ∈ ambientChart (chart A.ρ)) :
    Integrable (fun q : Config g.X n => A.kernel (v, Bg.ambientConfig q) •
      normalizedExtension (G ∘ splitState) (Sum.elim (Bg.ambientConfig q) v'))
      (productUnif g.X n) := by
  have := productUnif_finite (g := g) hA.dim
  have hc : Continuous (fun q : Config g.X n => A.kernel (v, Bg.ambientConfig q) •
      normalizedExtension (G ∘ splitState) (Sum.elim (Bg.ambientConfig q) v')) := by
    refine (contDiffOn_joint hG).continuousOn.comp_continuous
      (f := fun q : Config g.X n => ((v, v'), Bg.ambientConfig q))
      (continuous_const.prodMk continuous_ambient) fun q => ?_
    exact ⟨⟨hv, hv'⟩, ambient_mem_univ q⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The derivative in the test variable alone, with the law fixed. -/
private theorem fderiv_two_test (hA : Guards A)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    {v : g.Y → Amb n} (hv : v ∈ ambientChart (chart A.ρ)) (w : g.Y → Amb n) :
    fderiv ℝ (fun y => two A G (v, y)) v w =
      ∫ q, fderiv ℝ (normalizedExtension (G ∘ splitState)) (Sum.elim (Bg.ambientConfig q) v)
        (Sum.elim 0 w)
        ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z (fun y => unitSpin (v y) (hv.choose y)) := by
  have := productUnif_finite (g := g) hA.dim
  have hU : IsOpen (ambientChart (chart (R := g.coarse) (n := n) A.ρ)) :=
    isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
  set K : (g.Y → Amb n) × (g.X → Amb n) → ℂ := fun p =>
    A.kernel (v, p.2) • normalizedExtension (G ∘ splitState) (Sum.elim p.2 p.1) with hKdef
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K
      (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n))) :=
    (contDiffOn_joint hG).comp
      (((contDiff_const (c := v)).prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp => ⟨⟨hv, hp.1⟩, hp.2⟩)
  have hI := compact_integral_on (productUnif g.X n) hU (isOpen_ambientChart isOpen_univ) hK
    (continuous_ambient (g := g) (n := n)) ambient_mem_univ
  have h1 := hI.2 1 v hv
  have hint : Integrable (fun q : Config g.X n =>
      iteratedFDeriv ℝ 1 (fun y => K (y, Bg.ambientConfig q)) v) (productUnif g.X n) := by
    have hc : Continuous (fun q : Config g.X n =>
        iteratedFDeriv ℝ 1 (fun y => K (y, Bg.ambientConfig q)) v) :=
      (continuousOn_section_jet (hU.prod (isOpen_ambientChart isOpen_univ)) hK 1).comp_continuous
        (f := fun q : Config g.X n => (v, Bg.ambientConfig q))
        (continuous_const.prodMk continuous_ambient) fun q => ⟨hv, ambient_mem_univ q⟩
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : fderiv ℝ (fun y => ∫ q, K (y, Bg.ambientConfig q) ∂productUnif g.X n) v w =
      ∫ q, fderiv ℝ (fun y => K (y, Bg.ambientConfig q)) v w ∂productUnif g.X n := by
    have h := congrArg (fun L => L (fun _ : Fin 1 => w)) h1
    rw [ContinuousMultilinearMap.integral_apply hint] at h
    simpa only [iteratedFDeriv_one_apply] using h
  have h3 : ∀ q : Config g.X n, fderiv ℝ (fun y => K (y, Bg.ambientConfig q)) v w =
      A.kernel (v, Bg.ambientConfig q) •
        fderiv ℝ (normalizedExtension (G ∘ splitState)) (Sum.elim (Bg.ambientConfig q) v)
          (Sum.elim 0 w) := by
    intro q
    by_cases h0 : A.kernel (v, Bg.ambientConfig q) = 0
    · have hz : (fun y => K (y, Bg.ambientConfig q)) = fun _ => (0 : ℂ) := by
        funext y
        simp only [hKdef, h0, zero_smul]
      rw [hz, h0, zero_smul, fderiv_fun_const, Pi.zero_apply, zero_apply]
    have hq : Bg.ambientConfig q ∈ ambientChart (chart A.t.τ) := by
      refine chart_ambient_coe _ (by_contra fun h => h0 ?_)
      exact (A.kernel_spin v hv.choose q).trans (indicator_of_notMem h _)
    have hGd := (hG.contDiffAt (isOpen_pairChart.mem_nhds
      (elim_mem_pairChart hq hv.choose))).differentiableAt (by simp)
    have he : HasFDerivAt (fun y : g.Y → Amb n =>
        (Sum.elim (Bg.ambientConfig q) y : g.X ⊕ g.Y → Amb n))
        (ContinuousLinearMap.pi fun z => Sum.elim (fun _ => (0 : (g.Y → Amb n) →L[ℝ] Amb n))
          (fun y => ContinuousLinearMap.proj y) z) v := by
      refine hasFDerivAt_pi.mpr fun z => ?_
      cases z with
      | inl x => exact hasFDerivAt_const _ _
      | inr y => exact hasFDerivAt_apply y v
    have hd : HasFDerivAt (fun y => K (y, Bg.ambientConfig q)) _ v :=
      (hGd.hasFDerivAt.comp v he).const_smul (A.kernel (v, Bg.ambientConfig q))
    rw [hd.fderiv]
    refine congrArg (A.kernel (v, Bg.ambientConfig q) • ·)
      (congrArg (fderiv ℝ (normalizedExtension (G ∘ splitState))
        (Sum.elim (Bg.ambientConfig q) v)) (funext fun z => ?_))
    cases z <;> rfl
  simp_rw [h3] at h2
  have hfun : (fun y => two A G (v, y)) =
      fun y => (mass A v)⁻¹ • ∫ q, K (y, Bg.ambientConfig q) ∂productUnif g.X n := rfl
  have hd : DifferentiableAt ℝ
      (fun y => ∫ q, K (y, Bg.ambientConfig q) ∂productUnif g.X n) v :=
    (hI.1.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
  rw [hfun, fderiv_fun_const_smul hd, smul_apply, h2]
  exact (integral_law hA v hv _).1.symm

/-- The projected test as a function of the coarse spin. -/
@[expose] noncomputable def average (A : RegularData g n) (G : State g.X g.Y n → ℂ)
    (V : Config g.Y n) : ℂ :=
  ∫ q, G (q, V) ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V

private theorem average_eq (hA : Guards A) (v : g.Y → Amb n)
    (hv : v ∈ ambientChart (chart A.ρ)) :
    normalizedExtension (average A G) v = two A G (v, v) := by
  rw [normalizedExtension_apply _ _ hv.choose]
  unfold average two
  rw [(integral_law hA v hv _).1]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [lift_elim G q v hv.choose]

/-- The projected test is smooth on the coarse chart. -/
theorem contDiffOn_average (hA : Guards A)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (average A G))
      (ambientChart (chart A.ρ)) := by
  refine ((contDiffOn_two hA hG).comp (contDiff_id.prodMk contDiff_id).contDiffOn
    (fun v hv => ⟨hv, hv⟩)).congr fun v hv => ?_
  exact average_eq hA v hv

/-- A real smooth test of the pair, at a frozen coarse spin, is smooth on the fine chart, and
its derivative is the partial derivative of the extension. -/
private theorem real_test
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    (L : ℂ →L[ℝ] ℝ) (V : Config g.Y n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => L (G (q, V))))
      (ambientChart (chart A.t.τ)) ∧
    ∀ q ∈ chart A.t.τ, ∀ u : g.X → Amb n,
      derivative (fun q => L (G (q, V))) q u =
        L (fderiv ℝ (normalizedExtension (G ∘ splitState))
          (Sum.elim (Bg.ambientConfig q) (Bg.ambientConfig V)) (Sum.elim u 0)) := by
  have hV : ∀ y, Bg.ambientConfig V y ≠ 0 := fun y => CompactLocalCentres.spin_ne_zero (V y)
  have heq : ∀ x : g.X → Amb n, (∀ a, x a ≠ 0) →
      normalizedExtension (fun q => L (G (q, V))) x =
        L (normalizedExtension (G ∘ splitState) (Sum.elim x (Bg.ambientConfig V))) := by
    intro x hx
    have h : ∀ z, (Sum.elim x (Bg.ambientConfig V) : g.X ⊕ g.Y → Amb n) z ≠ 0 :=
      fun z => Sum.rec hx hV z
    rw [normalizedExtension_apply _ _ hx, normalizedExtension_apply _ _ h]
    refine congrArg (fun r => L (G r)) (Prod.ext rfl (funext fun y => ?_))
    exact (CompactLocalCentres.unitSpin_coe (V y) (hV y)).symm
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun x : g.X → Amb n =>
      (Sum.elim x (Bg.ambientConfig V) : g.X ⊕ g.Y → Amb n)) :=
    (RegularData.packed_smooth (g := g) (n := n)).comp
      ((contDiff_const (c := Bg.ambientConfig V)).prodMk contDiff_id)
  constructor
  · refine (L.contDiff.comp_contDiffOn (hG.comp he.contDiffOn
      fun x hx => elim_mem_pairChart hx hV)).congr fun x hx => ?_
    exact heq x hx.choose
  intro q hq u
  have hqa : Bg.ambientConfig q ∈ ambientChart (chart A.t.τ) := chart_ambient_coe _ hq
  have hev : normalizedExtension (fun q => L (G (q, V))) =ᶠ[𝓝 (Bg.ambientConfig q)]
      fun x => L (normalizedExtension (G ∘ splitState)
        (Sum.elim x (Bg.ambientConfig V))) := by
    filter_upwards [(isOpen_ambientChart (CompactMinimumTools.isOpen_chart A.t.τ)).mem_nhds hqa]
      with x hx
    exact heq x hx.choose
  have hGd := (hG.contDiffAt (isOpen_pairChart.mem_nhds
    (elim_mem_pairChart hqa hV))).differentiableAt (by simp)
  have hed : HasFDerivAt (fun x : g.X → Amb n =>
      (Sum.elim x (Bg.ambientConfig V) : g.X ⊕ g.Y → Amb n))
      (ContinuousLinearMap.pi fun z => Sum.elim (fun x => ContinuousLinearMap.proj x)
        (fun _ => (0 : (g.X → Amb n) →L[ℝ] Amb n)) z) (Bg.ambientConfig q) := by
    refine hasFDerivAt_pi.mpr fun z => ?_
    cases z with
    | inl x => exact hasFDerivAt_apply x _
    | inr y => exact hasFDerivAt_const _ _
  have hd := L.hasFDerivAt.comp (Bg.ambientConfig q)
    (HasFDerivAt.comp (f := fun x : g.X → Amb n =>
      (Sum.elim x (Bg.ambientConfig V) : g.X ⊕ g.Y → Amb n))
      (Bg.ambientConfig q) hGd.hasFDerivAt hed)
  unfold derivative
  rw [hev.fderiv_eq, show (fun x => L (normalizedExtension (G ∘ splitState)
    (Sum.elim x (Bg.ambientConfig V)))) = L ∘ (normalizedExtension (G ∘ splitState) ∘
      fun x => Sum.elim x (Bg.ambientConfig V)) from rfl, hd.fderiv]
  change L ((fderiv ℝ (normalizedExtension (G ∘ splitState)) _) _) = _
  congr 2
  funext z
  cases z <;> rfl

/-- **The derivative of the projected test** (P2:L3553–3556). `ν` is any joint law whose
compact spin has the conditional law and which differentiates the smooth tests of the fine
spins. -/
theorem fderiv_average (hA : Guards A)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    {V : Config g.Y n} (hV : V ∈ chart A.ρ) (w : g.Y → Amb n)
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (Ω × Config g.X n × (g.X → Amb n))) [IsFiniteMeasure ν]
    (hmarg : ν.map (fun z => z.2.1) = g.conditionalFine A.φ A.t A.b A.U A.S A.Z V)
    (hder : ∀ F : Config g.X n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart A.t.τ)) →
      Integrable (fun z => derivative F z.2.1 z.2.2) ν ∧
      derivative (fun V' => ∫ q, F q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V') V w =
        ∫ z, derivative F z.2.1 z.2.2 ∂ν) :
    Integrable (fun z => fderiv ℝ (normalizedExtension (G ∘ splitState))
      (Sum.elim (Bg.ambientConfig z.2.1) (Bg.ambientConfig V)) (Sum.elim z.2.2 w)) ν ∧
    fderiv ℝ (normalizedExtension (average A G)) (Bg.ambientConfig V) w =
      ∫ z, fderiv ℝ (normalizedExtension (G ∘ splitState))
        (Sum.elim (Bg.ambientConfig z.2.1) (Bg.ambientConfig V)) (Sum.elim z.2.2 w) ∂ν := by
  set v := Bg.ambientConfig V with hvdef
  have hv : v ∈ ambientChart (chart A.ρ) := chart_ambient_coe _ hV
  have hunit : (fun y => unitSpin (v y) (hv.choose y)) = V :=
    funext fun y => CompactLocalCentres.unitSpin_coe (V y) _
  set D := fderiv ℝ (normalizedExtension (G ∘ splitState)) with hD
  have hU : IsOpen (ambientChart (chart (R := g.coarse) (n := n) A.ρ)) :=
    isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
  have hX : Measurable (fun z : Ω × Config g.X n × (g.X → Amb n) => z.2.1) :=
    measurable_fst.comp measurable_snd
  have haeq : ∀ᵐ z ∂ν, z.2.1 ∈ chart A.t.τ := by
    refine ae_of_ae_map hX.aemeasurable ?_
    rw [hmarg]
    exact (ae_residual A V).mono fun q hq => hq.1
  -- the joint derivative
  have htwo : DifferentiableAt ℝ (two A G) (v, v) :=
    ((contDiffOn_two hA hG).contDiffAt ((hU.prod hU).mem_nhds ⟨hv, hv⟩)).differentiableAt
      (by simp)
  have hleft : HasFDerivAt (fun y => two A G (y, v))
      ((fderiv ℝ (two A G) (v, v)).comp (ContinuousLinearMap.inl ℝ _ _)) v :=
    HasFDerivAt.comp (f := fun y : g.Y → Amb n => (y, v)) v htwo.hasFDerivAt
      (hasFDerivAt_prodMk_left v v)
  have hright : HasFDerivAt (fun y => two A G (v, y))
      ((fderiv ℝ (two A G) (v, v)).comp (ContinuousLinearMap.inr ℝ _ _)) v :=
    HasFDerivAt.comp (f := fun y : g.Y → Amb n => (v, y)) v htwo.hasFDerivAt
      (hasFDerivAt_prodMk_right v v)
  have hsum : fderiv ℝ (normalizedExtension (average A G)) v w =
      fderiv ℝ (fun y => two A G (y, v)) v w + fderiv ℝ (fun y => two A G (v, y)) v w := by
    have hev : normalizedExtension (average A G) =ᶠ[𝓝 v] fun y => two A G (y, y) := by
      filter_upwards [hU.mem_nhds hv] with y hy
      exact average_eq hA y hy
    have hdiag : HasFDerivAt (fun y => two A G (y, y))
        ((fderiv ℝ (two A G) (v, v)).comp ((ContinuousLinearMap.id ℝ _).prod
          (ContinuousLinearMap.id ℝ _))) v :=
      HasFDerivAt.comp (f := fun y : g.Y → Amb n => (y, y)) v htwo.hasFDerivAt
        ((hasFDerivAt_id v).prodMk (hasFDerivAt_id v))
    rw [hev.fderiv_eq, hdiag.fderiv, hleft.fderiv, hright.fderiv]
    change fderiv ℝ (two A G) (v, v) (w, w) =
      fderiv ℝ (two A G) (v, v) (w, 0) + fderiv ℝ (two A G) (v, v) (0, w)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  -- the derivative through the law
  have hpart : ∀ L : ℂ →L[ℝ] ℝ,
      Integrable (fun z => L (D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 0))) ν ∧
      L (fderiv ℝ (fun y => two A G (y, v)) v w) =
        ∫ z, L (D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 0)) ∂ν := by
    intro L
    obtain ⟨hs, hdL⟩ := real_test hG L V
    obtain ⟨hi, he⟩ := hder _ hs
    have hae : (fun z => derivative (fun q => L (G (q, V))) z.2.1 z.2.2) =ᵐ[ν]
        fun z => L (D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 0)) :=
      haeq.mono fun z hz => hdL _ hz _
    refine ⟨hi.congr hae, ?_⟩
    rw [← integral_congr_ae hae, ← he]
    have hev : normalizedExtension
        (fun V' => ∫ q, L (G (q, V)) ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V') =ᶠ[𝓝 v]
        fun y => L (two A G (y, v)) := by
      filter_upwards [hU.mem_nhds hv] with y hy
      rw [normalizedExtension_apply _ _ hy.choose, (integral_law hA y hy _).1]
      unfold two
      rw [map_smul, ← L.integral_comp_comm (integrable_joint hA hG hy hv)]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [map_smul, lift_elim G q v hv.choose, hunit]
    have hLd : HasFDerivAt (fun y => L (two A G (y, v)))
        (L.comp ((fderiv ℝ (two A G) (v, v)).comp (ContinuousLinearMap.inl ℝ _ _))) v :=
      L.hasFDerivAt.comp v hleft
    unfold derivative
    rw [← hvdef, hev.fderiv_eq, hLd.fderiv, hleft.fderiv]
    rfl
  have hint1 : Integrable
      (fun z => D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 0)) ν := by
    have h := ((hpart Complex.reCLM).1.ofReal (𝕜 := ℂ)).add
      (((hpart Complex.imCLM).1.ofReal (𝕜 := ℂ)).mul_const Complex.I)
    exact h.congr (Filter.Eventually.of_forall fun z => Complex.re_add_im _)
  have h1 : fderiv ℝ (fun y => two A G (y, v)) v w =
      ∫ z, D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 0) ∂ν := by
    apply Complex.ext
    · exact (hpart Complex.reCLM).2.trans (Complex.reCLM.integral_comp_comm hint1)
    · exact (hpart Complex.imCLM).2.trans (Complex.imCLM.integral_comp_comm hint1)
  -- the derivative through the test
  have hm : Measurable (fun q : Config g.X n =>
      D (Sum.elim (Bg.ambientConfig q) v) (Sum.elim 0 w)) := by
    have he : Continuous (fun q : Config g.X n =>
        (Sum.elim (Bg.ambientConfig q) v : g.X ⊕ g.Y → Amb n)) :=
      (RegularData.packed_smooth (g := g) (n := n)).continuous.comp
        ((continuous_const (y := v)).prodMk continuous_ambient)
    exact (measurable_fderiv_apply_const ℝ (normalizedExtension (G ∘ splitState))
      (Sum.elim 0 w)).comp he.measurable
  have hcont : ContinuousOn (fun q : Config g.X n =>
      D (Sum.elim (Bg.ambientConfig q) v) (Sum.elim 0 w)) (chart A.t.τ) := by
    have he : Continuous (fun q : Config g.X n =>
        (Sum.elim (Bg.ambientConfig q) v : g.X ⊕ g.Y → Amb n)) :=
      (RegularData.packed_smooth (g := g) (n := n)).continuous.comp
        ((continuous_const (y := v)).prodMk continuous_ambient)
    have hc : ContinuousOn D (pairChart A) :=
      hG.continuousOn_fderiv_of_isOpen isOpen_pairChart (by simp)
    exact (hc.comp he.continuousOn fun q hq =>
      elim_mem_pairChart (chart_ambient_coe _ hq) hv.choose).clm_apply continuousOn_const
  obtain ⟨M, -, hM⟩ := ae_norm_le A hV hcont
  have hint2 : Integrable
      (fun z => D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim 0 w)) ν := by
    refine Integrable.of_bound (hm.comp hX).aestronglyMeasurable M ?_
    refine ae_of_ae_map (p := fun q => ‖D (Sum.elim (Bg.ambientConfig q) v)
      (Sum.elim 0 w)‖ ≤ M) hX.aemeasurable ?_
    rw [hmarg]
    exact hM.mono fun q hq => hq.2
  have h2 : fderiv ℝ (fun y => two A G (v, y)) v w =
      ∫ z, D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim 0 w) ∂ν := by
    rw [fderiv_two_test hA hG hv w, hunit, ← hmarg,
      integral_map hX.aemeasurable hm.aestronglyMeasurable]
  have hsplit : ∀ z : Ω × Config g.X n × (g.X → Amb n),
      D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 w) =
        D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim z.2.2 0) +
          D (Sum.elim (Bg.ambientConfig z.2.1) v) (Sum.elim 0 w) := by
    intro z
    rw [← map_add]
    congr 1
    funext a
    cases a <;> simp
  refine ⟨(hint1.add hint2).congr (Filter.Eventually.of_forall fun z => (hsplit z).symm), ?_⟩
  rw [hsum, h1, h2, ← integral_add hint1 hint2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hsplit z).symm)

end SigmaModel.GradProjectionOmissions
