module

public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Proofs.Hist.RegularFactor.Kernel
public import SigmaModel.Proofs.Hist.RegularFactor.CompactIntegral

/-!
# GradProjectionDirect: the derivative of the projected average
P2:L3553–3556. For a test `G` on the joint configurations which is smooth near the
residual support, the derivative of `V ↦ π_V[G(·,V)]` in a tangent direction `w` is
the expectation of the joint derivative `DG(q,V)(v,w)` in the compact coupling.
The fine part comes from the coupling, the coarse part from differentiating under the
integral against the regular density.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory Set Filter Compact Hist Grad CompactMinimumTools
open SigmaModel.HistoryRegularIntegral
open scoped Topology

noncomputable section

variable {g : Grid} {n : ℕ}

/-! ### A compact fibre integral -/

private theorem fibre_fderiv {E D Ω F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {U : Set E} {V : Set D} {K : E × D → F}
    (hU : IsOpen U) (hV : IsOpen V) (hK : ContDiffOn ℝ (⊤ : ℕ∞) K (U ×ˢ V))
    {g : Ω → D} (hg : Continuous g) (hgV : ∀ z, g z ∈ V) {x : E} (hx : x ∈ U) (w : E) :
    Integrable (fun z => fderiv ℝ (fun y => K (y, g z)) x w) μ ∧
    fderiv ℝ (fun y => ∫ z, K (y, g z) ∂μ) x w =
      ∫ z, fderiv ℝ (fun y => K (y, g z)) x w ∂μ := by
  have hW := hU.prod hV
  have hc : Continuous (fun z => iteratedFDeriv ℝ 1 (fun y => K (y, g z)) x) :=
    (continuousOn_section_jet hW hK 1).comp_continuous
      (continuous_const.prodMk hg) (fun z => ⟨hx, hgV z⟩)
  have hi : Integrable (fun z => iteratedFDeriv ℝ 1 (fun y => K (y, g z)) x) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (compact_integral_on μ hU hV hK hg hgV).2 1 x hx
  have he := congrArg (fun T => T (fun _ : Fin 1 => w)) h
  simp only [iteratedFDeriv_one_apply] at he
  refine ⟨?_, ?_⟩
  · have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) F
      (fun _ => w)).integrable_comp hi
    exact this.congr (.of_forall fun z => by simp [iteratedFDeriv_one_apply])
  · rw [he, ContinuousMultilinearMap.integral_apply hi]
    simp only [iteratedFDeriv_one_apply]

/-! ### The regular density -/

section Kernel

variable (A : RegularData g n)

/-- The open set of ambient coarse variables. -/
private def coarseSet : Set (Coarse g n) := ambientChart (chart A.t.τ)

private def fineSet : Set (Fine g n) := ambientChart (univ : Set (Config g.X n))

private def coeFine (q : Config g.X n) : Fine g n := fun x => (q x : Amb n)

private def coeCoarse (V : Config g.Y n) : Coarse g n := fun Y => (V Y : Amb n)

private theorem coe_fine_continuous : Continuous (coeFine (g := g) (n := n)) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem coe_fine_mem (q : Config g.X n) : coeFine q ∈ fineSet (g := g) (n := n) :=
  chart_ambient_coe _ (mem_univ q)

private theorem coarse_open : IsOpen (coarseSet A) := by
  have := g.coarse_pos
  exact isOpen_ambientChart (isOpen_chart _)

private theorem fine_open : IsOpen (fineSet (g := g) (n := n)) :=
  isOpen_ambientChart isOpen_univ

private theorem coe_coarse_mem {V : Config g.Y n} (hV : V ∈ chart A.t.τ) :
    coeCoarse V ∈ coarseSet A :=
  chart_ambient_coe _ hV

private theorem kernel_smooth' (hρ : A.ρ = A.t.τ) :
    ContDiffOn ℝ (⊤ : ℕ∞) A.kernel (coarseSet A ×ˢ fineSet) := by
  have h := A.kernel_smooth
  rw [hρ] at h
  exact h

/-- The partition function of the regular density, in ambient coarse variables. -/
private def mass (v : Coarse g n) : ℝ :=
  ∫ q, A.kernel (v, coeFine q) ∂productUnif g.X n

private theorem finite_product (hn : 0 < n) :
    IsProbabilityMeasure (productUnif g.X n) := by
  have := isProbabilityMeasure_sphUnif hn
  unfold productUnif
  infer_instance

private theorem kernel_fibre_continuous (hρ : A.ρ = A.t.τ) {v : Coarse g n}
    (hv : v ∈ coarseSet A) : Continuous (fun q => A.kernel (v, coeFine q)) :=
  (kernel_smooth' A hρ).continuousOn.comp_continuous
    (continuous_const.prodMk coe_fine_continuous) (fun q => ⟨hv, coe_fine_mem q⟩)

private theorem kernel_outside {q : Config g.X n} (hq : q ∉ chart A.t.τ) {v : Coarse g n}
    (hv : ∀ Y, v Y ≠ 0) : A.kernel (v, coeFine q) = 0 := by
  unfold coeFine
  rw [A.kernel_spin v hv, indicator_of_notMem hq]

/-- Integrals against the regular law are integrals of the ambient kernel. -/
private theorem integral_fine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : A.ρ = A.t.τ) (hZ0 : ∀ q ∈ chart A.t.τ, ∀ V, 0 ≤ A.Z (q, V))
    {v : Coarse g n} (hv : v ∈ coarseSet A)
    (hpos : 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z
      (fun Y => unitSpin (v Y) (hv.choose Y)))
    (Ψ : Config g.X n → E) :
    mass A v = g.regularFactor A.φ A.t A.b A.U A.S A.Z
      (fun Y => unitSpin (v Y) (hv.choose Y)) ∧
    (∫ q, Ψ q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z
      (fun Y => unitSpin (v Y) (hv.choose Y))) =
      (mass A v)⁻¹ • ∫ q, A.kernel (v, coeFine q) • Ψ q ∂productUnif g.X n := by
  have := g.fine_pos
  set V' : Config g.Y n := fun Y => unitSpin (v Y) (hv.choose Y) with hV'
  have hm : MeasurableSet (chart A.t.τ : Set (Config g.X n)) :=
    (isOpen_chart _).measurableSet
  have hk (q : Config g.X n) : A.kernel (v, coeFine q) = (chart A.t.τ).indicator
      (fun p => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z p V') q :=
    A.kernel_spin v hv.choose q
  have hI : mass A v = g.regularFactor A.φ A.t A.b A.U A.S A.Z V' := by
    unfold mass
    simp_rw [hk]
    rw [integral_indicator hm]
    rfl
  refine ⟨hI, ?_⟩
  have h0 : ∀ q ∈ chart A.t.τ, 0 ≤ A.kernel (v, coeFine q) := by
    intro q hq
    rw [hk, indicator_of_mem hq]
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (hZ0 q hq _)) ?_
    refine Finset.prod_nonneg fun x _ => ?_
    unfold Tests.ξ
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hd : (fun q => ENNReal.ofReal (g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V' /
        g.regularFactor A.φ A.t A.b A.U A.S A.Z V'))
      =ᵐ[(productUnif g.X n).restrict (chart A.t.τ)]
      fun q => ENNReal.ofReal (A.kernel (v, coeFine q) / mass A v) := by
    filter_upwards [ae_restrict_mem hm] with q hq
    rw [hk, indicator_of_mem hq, hI]
  have hmeas : Measurable (fun q => ENNReal.ofReal (A.kernel (v, coeFine q) / mass A v)) :=
    ((kernel_fibre_continuous A hρ hv).div_const _).measurable.ennreal_ofReal
  unfold Grid.conditionalFine
  rw [withDensity_congr_ae hd,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := productUnif g.X n) (s := chart A.t.τ)
    (f := fun q => (mass A v)⁻¹ • A.kernel (v, coeFine q) • Ψ q)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hm] with q hq
    rw [ENNReal.toReal_ofReal (div_nonneg (h0 q hq) (hI ▸ hpos.le)), smul_smul,
      div_eq_inv_mul]
  · intro q hq
    rw [kernel_outside A hq hv.choose, zero_smul, smul_zero]

end Kernel

/-! ### The joint test -/

section Test

variable (A : RegularData g n) (G : State g.X g.Y n → ℂ)

private def jointSet : Set ((g.X ⊕ g.Y) → Amb n) :=
  ambientChart (splitState ⁻¹' {r : State g.X g.Y n | r.1 ∈ chart A.t.τ})

private def ext : ((g.X ⊕ g.Y) → Amb n) → ℂ := normalizedExtension (G ∘ splitState)

private def lift (p : Coarse g n × Fine g n) : ℂ := ext G (RegularData.packed p)

private theorem joint_open : IsOpen (jointSet A) := by
  have := g.fine_pos
  refine isOpen_ambientChart ?_
  change IsOpen ((fun q : Config (g.X ⊕ g.Y) n => fun x => q (.inl x)) ⁻¹' chart A.t.τ)
  exact (isOpen_chart A.t.τ).preimage
    (continuous_pi fun x => continuous_apply (Sum.inl x : g.X ⊕ g.Y))

private theorem packed_mem {p : Coarse g n × Fine g n} (hv : ∀ Y, p.1 Y ≠ 0)
    (hq : p.2 ∈ ambientChart (chart A.t.τ)) : RegularData.packed p ∈ jointSet A := by
  obtain ⟨hq0, hq⟩ := hq
  exact ⟨Sum.rec hq0 hv, hq⟩

private theorem lift_smooth (hG : ContDiffOn ℝ (⊤ : ℕ∞) (ext G) (jointSet A))
    {p : Coarse g n × Fine g n} (hv : ∀ Y, p.1 Y ≠ 0)
    (hq : p.2 ∈ ambientChart (chart A.t.τ)) : ContDiffAt ℝ (⊤ : ℕ∞) (lift G) p :=
  (hG.contDiffAt ((joint_open A).mem_nhds (packed_mem A hv hq))).comp p
    RegularData.packed_smooth.contDiffAt

/-- The regular kernel times any factor which is smooth on the fine chart is smooth. -/
private theorem product_smooth (hρ : A.ρ = A.t.τ) (Φ : Coarse g n × Fine g n → ℂ)
    (hΦ : ∀ p : Coarse g n × Fine g n, p.1 ∈ coarseSet A →
      p.2 ∈ ambientChart (chart A.t.τ) → ContDiffAt ℝ (⊤ : ℕ∞) Φ p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A.kernel p • Φ p) (coarseSet A ×ˢ fineSet) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hq : p.2 ∈ ambientChart (chart A.t.τ)
  · exact ((kernel_smooth' A hρ).contDiffAt
      (((coarse_open A).prod fine_open).mem_nhds hp)).smul (hΦ p hp.1 hq)
  · have hv : p.1 ∈ ambientChart (chart A.ρ) := by
      rw [hρ]
      exact hp.1
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [A.kernel_eventually_zero hv hp.2.choose hq] with z hz
    have h : A.kernel z = 0 := hz A.Z A.smoothZ
    rw [h, zero_smul]

private theorem packed_coe (V : Config g.Y n) (q : Config g.X n) :
    RegularData.packed (coeCoarse V, coeFine q) =
      Bg.ambientConfig (joinState ((q, V) : State g.X g.Y n)) := by
  funext k
  cases k <;> rfl

private theorem lift_coe {v : Coarse g n} (hv : ∀ Y, v Y ≠ 0) (q : Config g.X n) :
    lift G (v, coeFine q) = G (q, fun Y => unitSpin (v Y) (hv Y)) := by
  have hp : ∀ z, RegularData.packed (v, coeFine q) z ≠ 0 := by
    intro z
    cases z with
    | inl x => exact spin_ne_zero (q x)
    | inr Y => exact hv Y
  unfold lift ext
  rw [normalizedExtension, dite_eq_left hp]
  refine congrArg G (Prod.ext (funext fun x => Subtype.ext ?_) rfl)
  exact hat_coe (q x)

private theorem unit_coe (V : Config g.Y n) (h : ∀ Y, coeCoarse V Y ≠ 0) :
    (fun Y => unitSpin (coeCoarse V Y) (h Y)) = V :=
  funext fun Y => Subtype.ext (hat_coe (V Y))

/-- The fine derivative of the slice of the test. -/
private theorem derivative_slice (hG : ContDiffOn ℝ (⊤ : ℕ∞) (ext G) (jointSet A))
    (L : ℂ →L[ℝ] ℝ) (V : Config g.Y n) {q : Config g.X n} (hq : q ∈ chart A.t.τ)
    (u : g.X → Amb n) :
    derivative (fun q => L (G (q, V))) q u =
      L (fderiv ℝ (ext G) (RegularData.packed (coeCoarse V, coeFine q)) (Sum.elim u 0)) := by
  have hv : ∀ Y, coeCoarse V Y ≠ 0 := fun Y => spin_ne_zero (V Y)
  have hqa : coeFine q ∈ ambientChart (chart A.t.τ) := chart_ambient_coe _ hq
  have he : normalizedExtension (fun q => L (G (q, V))) =ᶠ[𝓝 (coeFine q)]
      fun x => L (lift G (coeCoarse V, x)) := by
    have := g.fine_pos
    filter_upwards [(isOpen_ambientChart (isOpen_chart A.t.τ)).mem_nhds hqa] with x hx
    obtain ⟨hx0, -⟩ := hx
    have hp : ∀ z, RegularData.packed (coeCoarse V, x) z ≠ 0 := Sum.rec hx0 hv
    rw [normalizedExtension, dite_eq_left hx0]
    unfold lift ext
    rw [normalizedExtension, dite_eq_left hp]
    exact congrArg (fun r => L (G r)) (Prod.ext rfl (unit_coe V hv).symm)
  have hd : DifferentiableAt ℝ (ext G) (RegularData.packed (coeCoarse V, coeFine q)) :=
    (hG.contDiffAt ((joint_open A).mem_nhds (packed_mem A hv hqa))).differentiableAt (by simp)
  have hp : HasFDerivAt (fun x : Fine g n => RegularData.packed (coeCoarse V, x))
      (ContinuousLinearMap.pi (Sum.elim
        (fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X => Amb n) x)
        (fun _ => 0))) (coeFine q) := by
    refine hasFDerivAt_pi.2 fun k => ?_
    cases k with
    | inl x => exact (hasFDerivAt_apply (𝕜 := ℝ) x (coeFine q))
    | inr Y => exact hasFDerivAt_const (coeCoarse V Y) (coeFine q)
  have h := L.hasFDerivAt.comp (coeFine q) (hd.hasFDerivAt.comp (coeFine q) hp)
  have h' : fderiv ℝ (normalizedExtension (fun q => L (G (q, V)))) (coeFine q) = _ :=
    he.fderiv_eq.trans h.fderiv
  unfold derivative
  change fderiv ℝ (normalizedExtension (fun q => L (G (q, V)))) (coeFine q) u = _
  rw [h']
  change L (fderiv ℝ (ext G) _ _) = _
  congr 2
  funext k
  cases k <;> rfl

/-- The coarse derivative of the lift of the test. -/
private theorem fderiv_lift (hG : ContDiffOn ℝ (⊤ : ℕ∞) (ext G) (jointSet A))
    {v : Coarse g n} (hv : ∀ Y, v Y ≠ 0) {x : Fine g n}
    (hx : x ∈ ambientChart (chart A.t.τ)) (w : Coarse g n) :
    HasFDerivAt (fun y => lift G (y, x)) (fderiv ℝ (fun y => lift G (y, x)) v) v ∧
    fderiv ℝ (fun y => lift G (y, x)) v w =
      fderiv ℝ (ext G) (RegularData.packed (v, x)) (Sum.elim 0 w) := by
  have hd : DifferentiableAt ℝ (ext G) (RegularData.packed (v, x)) :=
    (hG.contDiffAt ((joint_open A).mem_nhds
      (packed_mem A (p := (v, x)) hv hx))).differentiableAt (by simp)
  have hp : HasFDerivAt (fun y : Coarse g n => RegularData.packed (y, x))
      (ContinuousLinearMap.pi (Sum.elim (fun _ => 0)
        (fun Y => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb n) Y))) v := by
    refine hasFDerivAt_pi.2 fun k => ?_
    cases k with
    | inl z => exact hasFDerivAt_const (x z) v
    | inr Y => exact (hasFDerivAt_apply (𝕜 := ℝ) Y v)
  have h : HasFDerivAt (fun y => lift G (y, x)) _ v := hd.hasFDerivAt.comp v hp
  refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
  rw [h.fderiv]
  change fderiv ℝ (ext G) _ _ = _
  congr 1
  funext k
  cases k <;> rfl

/-- The derivative of the projected average is the expectation of the joint derivative
in the compact coupling, P2:L3555. -/
theorem derivative_projected {Ω : Type*} [MeasurableSpace Ω]
    (hn : 0 < n) (hρ : A.ρ = A.t.τ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState))
      (ambientChart (splitState ⁻¹' {r : State g.X g.Y n | r.1 ∈ chart A.t.τ})))
    (hZ0 : ∀ q ∈ chart A.t.τ, ∀ V, 0 ≤ A.Z (q, V))
    (hpos : ∀ V ∈ chart A.t.τ, 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V)
    {V : Config g.Y n} (hV : V ∈ chart A.t.τ) (w : g.Y → Amb n)
    (ν : Measure (Ω × (Config g.X n × (g.X → Amb n))))
    (hmarg : ν.map (fun z => z.2.1) = g.conditionalFine A.φ A.t A.b A.U A.S A.Z V)
    (hν : ∀ F : Config g.X n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart A.t.τ)) →
      Integrable (fun z => derivative F z.2.1 z.2.2) ν ∧
      derivative (fun V' => ∫ q, F q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V') V w =
        ∫ z, derivative F z.2.1 z.2.2 ∂ν)
    (L : ℂ →L[ℝ] ℝ) :
    Integrable (fun z => L (fderiv ℝ (normalizedExtension (G ∘ splitState))
      (Bg.ambientConfig (joinState ((z.2.1, V) : State g.X g.Y n)))
      (Sum.elim z.2.2 w))) ν ∧
    derivative (fun V' => L (∫ q, G (q, V')
      ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V')) V w =
      ∫ z, L (fderiv ℝ (normalizedExtension (G ∘ splitState))
        (Bg.ambientConfig (joinState ((z.2.1, V) : State g.X g.Y n)))
        (Sum.elim z.2.2 w)) ∂ν := by
  have := finite_product (g := g) hn
  have := g.fine_pos
  have := g.coarse_pos
  set F : Config g.Y n → ℂ := fun V' => ∫ q, G (q, V')
    ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V' with hF
  change ContDiffOn ℝ (⊤ : ℕ∞) (ext G) (jointSet A) at hG
  set v₀ := coeCoarse V with hv₀
  have hv₀m : v₀ ∈ coarseSet A := coe_coarse_mem A hV
  have hv₀0 : ∀ Y, v₀ Y ≠ 0 := fun Y => spin_ne_zero (V Y)
  -- the two smooth kernels
  let K₁ : Coarse g n × Fine g n → ℂ := fun p => A.kernel p • lift G p
  let K₂ : Coarse g n × Fine g n → ℂ := fun p => A.kernel p • lift G (v₀, p.2)
  have hK₁ : ContDiffOn ℝ (⊤ : ℕ∞) K₁ (coarseSet A ×ˢ fineSet) :=
    product_smooth A hρ _ fun p hp hq => lift_smooth A G hG hp.choose hq
  have hK₂ : ContDiffOn ℝ (⊤ : ℕ∞) K₂ (coarseSet A ×ˢ fineSet) := by
    refine product_smooth A hρ _ fun p _ hq => ?_
    have h₁ : ContDiffAt ℝ (⊤ : ℕ∞) (lift G) (v₀, p.2) :=
      lift_smooth A G hG (p := (v₀, p.2)) hv₀0 hq
    have h₂ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Coarse g n × Fine g n => (v₀, p.2)) p :=
      contDiffAt_const.prodMk contDiffAt_snd
    exact ContDiffAt.comp (g := lift G) (f := fun p : Coarse g n × Fine g n => (v₀, p.2)) p h₁ h₂
  let N₁ : Coarse g n → ℂ := fun v => ∫ q, K₁ (v, coeFine q) ∂productUnif g.X n
  let N₂ : Coarse g n → ℂ := fun v => ∫ q, K₂ (v, coeFine q) ∂productUnif g.X n
  have hN₁ : ContDiffOn ℝ (⊤ : ℕ∞) N₁ (coarseSet A) :=
    (compact_integral_on (productUnif g.X n) (coarse_open A) fine_open hK₁
      coe_fine_continuous coe_fine_mem).1
  have hN₂ : ContDiffOn ℝ (⊤ : ℕ∞) N₂ (coarseSet A) :=
    (compact_integral_on (productUnif g.X n) (coarse_open A) fine_open hK₂
      coe_fine_continuous coe_fine_mem).1
  have hmass : ContDiffOn ℝ (⊤ : ℕ∞) (mass A) (coarseSet A) :=
    (compact_integral_on (productUnif g.X n) (coarse_open A) fine_open
      (kernel_smooth' A hρ) coe_fine_continuous coe_fine_mem).1
  have hunit (v : Coarse g n) (hv : v ∈ coarseSet A) :
      (fun Y => unitSpin (v Y) (hv.choose Y)) ∈ chart A.t.τ := hv.choose_spec
  have hmass0 (v : Coarse g n) (hv : v ∈ coarseSet A) : 0 < mass A v := by
    rw [(integral_fine A hρ hZ0 hv (hpos _ (hunit v hv)) (fun _ => (0 : ℝ))).1]
    exact hpos _ (hunit v hv)
  have hIv := (hmass.contDiffAt ((coarse_open A).mem_nhds hv₀m)).differentiableAt (by simp)
  have hI := hIv.inv (hmass0 v₀ hv₀m).ne'
  have hd₁ := (hN₁.contDiffAt ((coarse_open A).mem_nhds hv₀m)).differentiableAt (by simp)
  have hd₂ := (hN₂.contDiffAt ((coarse_open A).mem_nhds hv₀m)).differentiableAt (by simp)
  -- the projected average in ambient variables
  have hFe : normalizedExtension F =ᶠ[𝓝 v₀] fun v => (mass A v)⁻¹ • N₁ v := by
    filter_upwards [(coarse_open A).mem_nhds hv₀m] with v hv
    rw [normalizedExtension, dite_eq_left hv.choose]
    simp only [hF]
    rw [(integral_fine A hρ hZ0 hv (hpos _ (hunit v hv)) _).2]
    congr 1
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [K₁, lift_coe G hv.choose]
  have hGV (q : Config g.X n) : lift G (v₀, coeFine q) = G (q, V) := by
    rw [lift_coe G hv₀0]
    exact congrArg (fun V' => G (q, V')) (unit_coe V hv₀0)
  have hK₂i (v : Coarse g n) (hv : v ∈ coarseSet A) :
      Integrable (fun q => K₂ (v, coeFine q)) (productUnif g.X n) :=
    (hK₂.continuousOn.comp_continuous (continuous_const.prodMk coe_fine_continuous)
      (fun q => ⟨hv, coe_fine_mem q⟩)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSe : normalizedExtension (fun V' => ∫ q, L (G (q, V))
        ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V') =ᶠ[𝓝 v₀]
      fun v => L ((mass A v)⁻¹ • N₂ v) := by
    filter_upwards [(coarse_open A).mem_nhds hv₀m] with v hv
    rw [normalizedExtension, dite_eq_left hv.choose,
      (integral_fine A hρ hZ0 hv (hpos _ (hunit v hv)) _).2, map_smul]
    congr 1
    simp only [N₂]
    rw [← L.integral_comp_comm (hK₂i v hv)]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [K₂, map_smul, hGV]
  -- the slice derivative, given by the coupling
  have hsl : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => L (G (q, V))))
      (ambientChart (chart A.t.τ)) := by
    have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L (lift G (v₀, x)))
        (ambientChart (chart A.t.τ : Set (Config g.X n))) := fun x hx =>
      (L.contDiff.contDiffAt.comp x
        ((lift_smooth A G hG (p := (v₀, x)) hv₀0 hx).comp x
          (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt
    refine h.congr fun x hx => ?_
    obtain ⟨hx0, -⟩ := hx
    have hp : ∀ z, RegularData.packed (v₀, x) z ≠ 0 := Sum.rec hx0 hv₀0
    rw [normalizedExtension, dite_eq_left hx0]
    unfold lift ext
    rw [normalizedExtension, dite_eq_left hp]
    exact congrArg (fun r => L (G r)) (Prod.ext rfl (unit_coe V hv₀0).symm)
  obtain ⟨hint₁, hder⟩ := hν _ hsl
  -- the coarse derivative
  let Ψ : Config g.X n → ℝ := fun q =>
    L (fderiv ℝ (ext G) (RegularData.packed (v₀, coeFine q)) (Sum.elim 0 w))
  have hΨm : Measurable Ψ := by
    have hc : Continuous (fun q : Config g.X n => RegularData.packed (v₀, coeFine q)) :=
      RegularData.packed_smooth.continuous.comp
        (continuous_const.prodMk coe_fine_continuous)
    exact L.continuous.measurable.comp
      ((ContinuousLinearMap.apply ℝ ℂ (Sum.elim (0 : g.X → Amb n) w)).continuous.measurable.comp
        ((measurable_fderiv ℝ (ext G)).comp hc.measurable))
  have hf₁ := fibre_fderiv (productUnif g.X n) (coarse_open A) fine_open hK₁
    coe_fine_continuous coe_fine_mem hv₀m w
  have hf₂ := fibre_fderiv (productUnif g.X n) (coarse_open A) fine_open hK₂
    coe_fine_continuous coe_fine_mem hv₀m w
  have hpt (q : Config g.X n) :
      fderiv ℝ (fun y => K₁ (y, coeFine q)) v₀ w -
        fderiv ℝ (fun y => K₂ (y, coeFine q)) v₀ w =
      A.kernel (v₀, coeFine q) •
        fderiv ℝ (ext G) (RegularData.packed (v₀, coeFine q)) (Sum.elim 0 w) := by
    by_cases hq : q ∈ chart A.t.τ
    · have hqa : coeFine q ∈ ambientChart (chart A.t.τ) := chart_ambient_coe _ hq
      have hk : DifferentiableAt ℝ (fun y => A.kernel (y, coeFine q)) v₀ :=
        (((kernel_smooth' A hρ).contDiffAt (((coarse_open A).prod fine_open).mem_nhds
          (show (v₀, coeFine q) ∈ coarseSet A ×ˢ fineSet from
            ⟨hv₀m, coe_fine_mem q⟩))).differentiableAt (by simp)).comp v₀
          (differentiableAt_id.prodMk (differentiableAt_const _))
      obtain ⟨hl, he⟩ := fderiv_lift A G hG hv₀0 hqa w
      have h₁ := hk.hasFDerivAt.smul hl
      have h₂ := hk.hasFDerivAt.smul_const (lift G (v₀, coeFine q))
      have e₁ : fderiv ℝ (fun y => K₁ (y, coeFine q)) v₀ = _ := h₁.fderiv
      have e₂ : fderiv ℝ (fun y => K₂ (y, coeFine q)) v₀ = _ := h₂.fderiv
      rw [e₁, e₂, ← he]
      simp
    · have h0 : ∀ᶠ y in 𝓝 v₀, A.kernel (y, coeFine q) = 0 := by
        filter_upwards [(coarse_open A).mem_nhds hv₀m] with y hy
        exact kernel_outside A hq hy.choose
      have e₁ : (fun y => K₁ (y, coeFine q)) =ᶠ[𝓝 v₀] fun _ => 0 := by
        filter_upwards [h0] with y hy
        simp only [K₁, hy, zero_smul]
      have e₂ : (fun y => K₂ (y, coeFine q)) =ᶠ[𝓝 v₀] fun _ => 0 := by
        filter_upwards [h0] with y hy
        simp only [K₂, hy, zero_smul]
      rw [e₁.fderiv_eq, e₂.fderiv_eq, kernel_outside A hq hv₀0, zero_smul, sub_self]
  have hki : Integrable (fun q => A.kernel (v₀, coeFine q) •
      fderiv ℝ (ext G) (RegularData.packed (v₀, coeFine q)) (Sum.elim 0 w))
      (productUnif g.X n) := (hf₁.1.sub hf₂.1).congr (.of_forall hpt)
  have hdiff : fderiv ℝ N₁ v₀ w - fderiv ℝ N₂ v₀ w =
      ∫ q, A.kernel (v₀, coeFine q) •
        fderiv ℝ (ext G) (RegularData.packed (v₀, coeFine q)) (Sum.elim 0 w)
        ∂productUnif g.X n := by
    simp only [N₁, N₂]
    rw [hf₁.2, hf₂.2, ← integral_sub hf₁.1 hf₂.1]
    exact integral_congr_ae (.of_forall hpt)
  have hN₀ : N₁ v₀ = N₂ v₀ := rfl
  have hsplit : fderiv ℝ (fun v => (mass A v)⁻¹ • N₁ v) v₀ w =
      fderiv ℝ (fun v => (mass A v)⁻¹ • N₂ v) v₀ w +
        (mass A v₀)⁻¹ • (fderiv ℝ N₁ v₀ w - fderiv ℝ N₂ v₀ w) := by
    have h₁ : fderiv ℝ (fun v => (mass A v)⁻¹ • N₁ v) v₀ = _ :=
      (hI.hasFDerivAt.smul hd₁.hasFDerivAt).fderiv
    have h₂ : fderiv ℝ (fun v => (mass A v)⁻¹ • N₂ v) v₀ = _ :=
      (hI.hasFDerivAt.smul hd₂.hasFDerivAt).fderiv
    rw [h₁, h₂]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hN₀, smul_sub, Pi.inv_apply]
    abel
  -- the coarse part as an integral against the residual law
  have hVu : (fun Y => unitSpin (v₀ Y) (hv₀m.choose Y)) = V := unit_coe V hv₀0
  have hfine := (integral_fine (E := ℝ) A hρ hZ0 hv₀m (hpos _ (hunit v₀ hv₀m)) Ψ).2
  rw [hVu] at hfine
  have hΨK : (fun q => A.kernel (v₀, coeFine q) • Ψ q) = fun q =>
      L (A.kernel (v₀, coeFine q) •
        fderiv ℝ (ext G) (RegularData.packed (v₀, coeFine q)) (Sum.elim 0 w)) := by
    funext q
    rw [map_smul]
  rw [hΨK, L.integral_comp_comm hki, ← hdiff, ← map_smul] at hfine
  have hΨi : Integrable Ψ (g.conditionalFine A.φ A.t A.b A.U A.S A.Z V) := by
    have hm : MeasurableSet (chart A.t.τ : Set (Config g.X n)) :=
      (isOpen_chart _).measurableSet
    have hc := kernel_fibre_continuous A hρ hv₀m
    have hI0 := (integral_fine A hρ hZ0 hv₀m (hpos _ (hunit v₀ hv₀m)) Ψ).1
    rw [hVu] at hI0
    have hd : (fun q => ENNReal.ofReal (g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V /
          g.regularFactor A.φ A.t A.b A.U A.S A.Z V))
        =ᵐ[(productUnif g.X n).restrict (chart A.t.τ)]
        fun q => ENNReal.ofReal (A.kernel (v₀, coeFine q) / mass A v₀) := by
      filter_upwards [ae_restrict_mem hm] with q hq
      have h := A.kernel_spin v₀ hv₀0 q
      rw [indicator_of_mem hq] at h
      change A.kernel (v₀, coeFine q) = _ at h
      rw [h, hVu, hI0]
    unfold Grid.conditionalFine
    rw [withDensity_congr_ae hd, integrable_withDensity_iff_integrable_smul'
      (hc.div_const _).measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hbase : Integrable (fun q => (mass A v₀)⁻¹ *
        ‖L (A.kernel (v₀, coeFine q) •
          fderiv ℝ (ext G) (RegularData.packed (v₀, coeFine q)) (Sum.elim 0 w))‖)
        (productUnif g.X n) := ((L.integrable_comp hki).norm.const_mul _)
    refine (hbase.mono_measure Measure.restrict_le_self).mono'
      (((hc.div_const _).measurable.ennreal_ofReal.ennreal_toReal.smul
        hΨm).aestronglyMeasurable) (.of_forall fun q => ?_)
    have h0 : 0 ≤ (mass A v₀)⁻¹ := (inv_pos.mpr (hmass0 v₀ hv₀m)).le
    rw [norm_smul, map_smul, norm_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal', div_eq_inv_mul]
    refine max_le ?_ (mul_nonneg h0 (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) h0
  have hmap : AEMeasurable (fun z : Ω × (Config g.X n × (g.X → Amb n)) => z.2.1) ν :=
    (measurable_fst.comp measurable_snd).aemeasurable
  have hΨν : Integrable (fun z => Ψ z.2.1) ν := by
    rw [← hmarg] at hΨi
    exact hΨi.comp_aemeasurable hmap
  have hΨint : (∫ z, Ψ z.2.1 ∂ν) =
      ∫ q, Ψ q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V := by
    rw [← hmarg, integral_map hmap hΨm.aestronglyMeasurable]
  -- assembly
  have haq : ∀ᵐ z ∂ν, z.2.1 ∈ chart A.t.τ := by
    refine ae_of_ae_map hmap ?_
    rw [hmarg]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isOpen_chart _).measurableSet)
  have hsum : (fun z => derivative (fun q => L (G (q, V))) z.2.1 z.2.2 + Ψ z.2.1) =ᵐ[ν]
      fun z => L (fderiv ℝ (ext G)
        (Bg.ambientConfig (joinState ((z.2.1, V) : State g.X g.Y n))) (Sum.elim z.2.2 w)) := by
    filter_upwards [haq] with z hz
    rw [derivative_slice A G hG L V hz, ← packed_coe]
    simp only [Ψ]
    rw [← hv₀, ← map_add, ← map_add]
    congr 2
    funext k
    cases k <;> simp
  refine ⟨(hint₁.add hΨν).congr hsum, ?_⟩
  have hFd : DifferentiableAt ℝ (normalizedExtension F) v₀ :=
    (hI.smul hd₁).congr_of_eventuallyEq hFe
  have hLF : normalizedExtension (fun V' => L (F V')) =
      fun v => L (normalizedExtension F v) := by
    funext v
    unfold normalizedExtension
    split
    · rfl
    · rw [map_zero]
  have hlhs : derivative (fun V' => L (F V')) V w =
      L (fderiv ℝ (normalizedExtension F) v₀ w) := by
    unfold derivative
    change fderiv ℝ (normalizedExtension (fun V' => L (F V'))) v₀ w = _
    have h : HasFDerivAt (fun v => L (normalizedExtension F v)) _ v₀ :=
      L.hasFDerivAt.comp v₀ hFd.hasFDerivAt
    rw [hLF, h.fderiv]
    rfl
  have hS : derivative (fun V' => ∫ q, L (G (q, V))
        ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V') V w =
      L (fderiv ℝ (fun v => (mass A v)⁻¹ • N₂ v) v₀ w) := by
    unfold derivative
    change fderiv ℝ (normalizedExtension _) v₀ w = _
    have h : HasFDerivAt (fun v => L ((mass A v)⁻¹ • N₂ v)) _ v₀ :=
      L.hasFDerivAt.comp v₀ (hI.smul hd₂).hasFDerivAt
    rw [hSe.fderiv_eq, h.fderiv]
    rfl
  rw [hlhs, hFe.fderiv_eq, hsplit, map_add, ← hS, hder, ← hfine, ← hΨint,
    ← integral_add hint₁ hΨν]
  exact integral_congr_ae hsum

end Test

end

end SigmaModel.GradProjectionDirect
