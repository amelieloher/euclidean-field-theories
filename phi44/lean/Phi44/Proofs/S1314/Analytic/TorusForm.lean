module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Proofs.S1314.Analytic.Tube
import Phi44.Proofs.S1314.Analytic.Variational
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unitary shifts in the form of the torus operator

The translation invariance of the finite Gibbs measure gives the unitary
shifts used in the real-part estimate at lines 4718–4720.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem energy_shift (mass g : ℝ) (y : TorusSite L) (φ : TorusField L) :
    gibbsEnergy L mass g (fun x => φ (x + y)) = gibbsEnergy L mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  simpa only [add_right_comm] using
    Fintype.sum_equiv (Equiv.addRight y) _ (fun x =>
      1 / 2 * ∑ k, (φ (x + unitSite k) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)
      (fun x => by dsimp)

/-- Field translation preserves the torus Gibbs measure. -/
theorem measurePreserving_torusGibbs_shift (mass g : ℝ) (y : TorusSite L) :
    MeasurePreserving (fun (φ : TorusField L) x => φ (x + y))
      (torusGibbs L mass g) (torusGibbs L mass g) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) (Equiv.addRight y).symm
  have he (φ : TorusField L) : e φ = fun x => φ (x + y) := by
    ext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  rw [← funext he]
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨e.measurable, Measure.ext_of_lintegral _ fun F _ => ?_⟩
  rw [e.measurableEmbedding.lintegral_map]
  simp only [torusGibbs, lintegral_tilted]
  simpa only [he, energy_shift] using
    hpres.lintegral_comp_emb e.measurableEmbedding
      (fun φ => ENNReal.ofReal (Real.exp (-gibbsEnergy L mass g φ) /
        ∫ ψ, Real.exp (-gibbsEnergy L mass g ψ)) * F φ)

/-- The bounded linear shift in the Gibbs Hilbert space. -/
noncomputable def torusGibbsShiftL (mass g : ℝ) (y : TorusSite L) :
    Lp ℂ 2 (torusGibbs L mass g) →L[ℂ] Lp ℂ 2 (torusGibbs L mass g) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_torusGibbs_shift mass g y)).toContinuousLinearMap

theorem norm_torusGibbsShiftL_apply (mass g : ℝ) (y : TorusSite L)
    (u : Lp ℂ 2 (torusGibbs L mass g)) : ‖torusGibbsShiftL mass g y u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving _ _

private theorem torusGibbsShiftL_cancel (mass g : ℝ) (y : TorusSite L)
    (u : Lp ℂ 2 (torusGibbs L mass g)) :
    torusGibbsShiftL mass g y (torusGibbsShiftL mass g (-y) u) = u := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = u
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hid : (fun (φ : TorusField L) x => φ (x + -y)) ∘ (fun (φ : TorusField L) x => φ (x + y)) = id := by
    funext φ x
    simp [add_assoc]
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  rw [hid, Function.comp_id]

/-- The inverse translation contributes the conjugate matrix element in the
quadratic form at a complex momentum. -/
theorem inner_torusGibbsShiftL_neg (mass g : ℝ) (y : TorusSite L)
    (u : Lp ℂ 2 (torusGibbs L mass g)) :
    ⟪u, torusGibbsShiftL mass g (-y) u⟫_ℂ = star ⟪u, torusGibbsShiftL mass g y u⟫_ℂ := by
  let S := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
    (measurePreserving_torusGibbs_shift mass g y)
  have he := S.inner_map_map u (torusGibbsShiftL mass g (-y) u)
  change ⟪torusGibbsShiftL mass g y u,
    torusGibbsShiftL mass g y (torusGibbsShiftL mass g (-y) u)⟫_ℂ = _ at he
  rw [torusGibbsShiftL_cancel] at he
  exact he.symm.trans (inner_conj_symm _ _).symm

private theorem hpFormDomain_zero (μ : Measure (TorusField L)) :
    HpFormDomain L μ 0 0 := by
  refine ⟨⟨MemLp.zero, fun _ => ?_, ?_⟩, ?_⟩
  · exact MemLp.zero
  · intro ψ _ _ k
    simp
  · simp only [Pi.zero_apply, mul_zero]
    exact MemLp.zero

private theorem hpFormDomain_add {μ : Measure (TorusField L)} {F F' : TorusField L → ℂ}
    {G G' : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L μ F G) (h' : HpFormDomain L μ F' G') :
    HpFormDomain L μ (F + F') (G + G') := by
  refine ⟨⟨h.1.1.add h'.1.1, fun k => (h.1.2.1 k).add (h'.1.2.1 k), ?_⟩, ?_⟩
  · intro ψ hs hc k
    obtain ⟨hF, hG, he⟩ := h.1.2.2 ψ hs hc k
    obtain ⟨hF', hG', he'⟩ := h'.1.2.2 ψ hs hc k
    simp only [Pi.add_apply, add_mul]
    rw [integral_add hF hF', integral_add hG hG', he, he', neg_add]
    exact ⟨hF.add hF', hG.add hG', rfl⟩
  · simpa only [Pi.add_def, Pi.add_apply, mul_add] using h.2.add h'.2

private theorem hpFormDomain_smul {μ : Measure (TorusField L)} (a : ℂ) {F : TorusField L → ℂ}
    {G : TorusField L → TorusSite L → ℂ} (h : HpFormDomain L μ F G) :
    HpFormDomain L μ (a • F) (a • G) := by
  refine ⟨⟨h.1.1.const_smul a, fun k => (h.1.2.1 k).const_smul a, ?_⟩, ?_⟩
  · intro ψ hs hc k
    obtain ⟨hF, hG, he⟩ := h.1.2.2 ψ hs hc k
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, integral_const_mul, he, mul_neg]
    exact ⟨hF.const_mul a, hG.const_mul a, rfl⟩
  · simpa only [Pi.smul_def, Pi.smul_apply, smul_eq_mul, mul_left_comm] using h.2.const_smul a

/-- The ambient Hilbert space for the field, its weak gradient and its
product with the spin at zero. -/
abbrev HpEnergyAmbient (L : ℕ) (μ : Measure (TorusField L)) :=
  WithLp 2 (Lp ℂ 2 μ × WithLp 2 ((PiLp 2 fun _ : TorusSite L => Lp ℂ 2 μ) × Lp ℂ 2 μ))

/-- The graph of the weak gradient and weighted multiplication, in the
energy norm used to represent the form. -/
noncomputable def hpEnergyGraph (μ : Measure (TorusField L)) (g : ℝ) :
    Submodule ℂ (HpEnergyAmbient L μ) := by
  let w (F : TorusField L → ℂ) (φ : TorusField L) := (φ 0 : ℂ) * F φ
  let a : ℂ := Real.sqrt (3 * g)
  refine
    { carrier := {u | ∃ (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) (h : HpFormDomain L μ F G),
        u = WithLp.toLp 2 (h.1.1.toLp F, WithLp.toLp 2
          (WithLp.toLp 2 (fun k => (h.1.2.1 k).toLp (fun φ => G φ k)), a • h.2.toLp (w F)))}
      zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · rintro _ _ ⟨F, G, h, rfl⟩ ⟨F', G', h', rfl⟩
    refine ⟨F + F', G + G', hpFormDomain_add h h', ?_⟩
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, Prod.add_def, Prod.mk.injEq, w]
    constructor
    · exact (MemLp.toLp_add h.1.1 h'.1.1).symm
    · apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_add, Prod.add_def, Prod.mk.injEq, ← smul_add]
      constructor
      · apply WithLp.ofLp_injective 2
        funext k
        exact (MemLp.toLp_add (h.1.2.1 k) (h'.1.2.1 k)).symm
      · congr 1
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (h.2.toLp (w F)) (h'.2.toLp (w F')),
          h.2.coeFn_toLp, h'.2.coeFn_toLp, (hpFormDomain_add h h').2.coeFn_toLp]
          with φ hadd hF hF' hsum
        change ((h.2.toLp (w F) + h'.2.toLp (w F') : Lp ℂ 2 μ) : TorusField L → ℂ) φ =
          ((hpFormDomain_add h h').2.toLp (w (F + F')) : TorusField L → ℂ) φ
        rw [hadd, Pi.add_apply]
        change (_ : ℂ) + _ = _
        rw [hF, hF', hsum, Pi.add_apply, mul_add]
  · refine ⟨0, 0, hpFormDomain_zero μ, ?_⟩
    apply WithLp.ofLp_injective 2
    have hz : (fun _ : TorusField L => (0 : ℂ)) = 0 := rfl
    simp [w, hz, MemLp.toLp_zero]
    rfl
  · rintro b _ ⟨F, G, h, rfl⟩
    refine ⟨b • F, b • G, hpFormDomain_smul b h, ?_⟩
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, Prod.smul_mk, Prod.mk.injEq, w]
    constructor
    · exact (MemLp.toLp_const_smul b h.1.1).symm
    · apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_smul, Prod.smul_mk, Prod.mk.injEq, smul_comm b a]
      constructor
      · apply WithLp.ofLp_injective 2
        funext k
        exact (MemLp.toLp_const_smul b (h.1.2.1 k)).symm
      · congr 1
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul b (h.2.toLp (w F)), h.2.coeFn_toLp,
          (hpFormDomain_smul b h).2.coeFn_toLp] with φ hsm hF hsF
        change ((b • h.2.toLp (w F) : Lp ℂ 2 μ) : TorusField L → ℂ) φ =
          ((hpFormDomain_smul b h).2.toLp (w (b • F)) : TorusField L → ℂ) φ
        rw [hsm, Pi.smul_apply, hF, hsF, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The Hilbert completion of the form graph, realized as a closed subspace
of the product of the three Hilbert spaces. -/
noncomputable def hpEnergySpace (μ : Measure (TorusField L)) (g : ℝ) :
    Submodule ℂ (HpEnergyAmbient L μ) :=
  (hpEnergyGraph μ g).topologicalClosure

instance hpEnergySpace_complete (μ : Measure (TorusField L)) (g : ℝ) :
    CompleteSpace (hpEnergySpace μ g) :=
  isClosed_closure.completeSpace_coe

/-- The inclusion into the Gibbs Hilbert space obtained by forgetting the
gradient and weighted components. -/
noncomputable def hpEnergyInclusion (μ : Measure (TorusField L)) (g : ℝ) :
    hpEnergySpace μ g →L[ℂ] Lp ℂ 2 μ :=
  (WithLp.fstL 2 ℂ _ _).comp (hpEnergySpace μ g).subtypeL

/-- The energy vector associated with an admissible test function and its
weak gradient. -/
noncomputable def hpEnergyVector {μ : Measure (TorusField L)} (g : ℝ)
    {F : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L μ F G) : hpEnergySpace μ g :=
  ⟨WithLp.toLp 2 (h.1.1.toLp F, WithLp.toLp 2
      (WithLp.toLp 2 (fun k => (h.1.2.1 k).toLp (fun φ => G φ k)),
        (Real.sqrt (3 * g) : ℂ) • h.2.toLp (fun φ => (φ 0 : ℂ) * F φ))),
    (hpEnergyGraph μ g).le_topologicalClosure ⟨F, G, h, rfl⟩⟩

@[simp] theorem hpEnergyInclusion_vector {μ : Measure (TorusField L)} (g : ℝ)
    {F : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L μ F G) :
    hpEnergyInclusion μ g (hpEnergyVector g h) = h.1.1.toLp F := by
  unfold hpEnergyInclusion hpEnergyVector
  rfl

omit [NeZero L] in
private theorem norm_toLp_sq_eq {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (h : MemLp F 2 μ) : ‖h.toLp F‖ ^ 2 = (sqNorm μ F).toReal := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, L2.integral_inner_eq_sq_eLpNorm,
    RCLike.ofReal_re, sqNorm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h.coeFn_toLp] with φ hφ
  rw [hφ, ENNReal.rpow_two, enorm_eq_nnnorm]

omit [NeZero L] in
private theorem sqNorm_eq_integral {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (h : MemLp F 2 μ) : (sqNorm μ F).toReal = ∫ φ, ‖F φ‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (h.aestronglyMeasurable.norm.pow 2), sqNorm]
  congr 1
  apply lintegral_congr
  intro φ
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem sum_sqNorm_eq {μ : Measure (TorusField L)} {G : TorusField L → TorusSite L → ℂ}
    (h : ∀ k, MemLp (fun φ => G φ k) 2 μ) :
    ∑ k, (sqNorm μ (fun φ => G φ k)).toReal = (sqNormField μ G).toReal := by
  classical
  rw [sqNormField, lintegral_finsetSum' _ (fun k _ => (h k).aemeasurable.enorm.pow_const 2)]
  rw [ENNReal.toReal_sum]
  · rfl
  · intro k _
    have hh : ∫⁻ φ, ‖G φ k‖ₑ ^ 2 ∂μ < ∞ := by
      simpa only [ENNReal.rpow_two, ENNReal.toReal_ofNat] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top (h k).eLpNorm_lt_top)
    exact hh.ne

/-- The graph norm records the (L^2) norm, gradient norm and potential
term with nonnegative coefficient (3g). -/
theorem norm_hpEnergyVector_sq {μ : Measure (TorusField L)} {g : ℝ} (hg : 0 ≤ g)
    {F : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L μ F G) :
    ‖hpEnergyVector g h‖ ^ 2 = (sqNorm μ F).toReal + (sqNormField μ G).toReal +
      (3 * g) * ∫ φ, ‖(φ 0 : ℂ) * F φ‖ ^ 2 ∂μ := by
  change ‖WithLp.toLp 2 (h.1.1.toLp F, WithLp.toLp 2
      (WithLp.toLp 2 (fun k => (h.1.2.1 k).toLp (fun φ => G φ k)),
        (Real.sqrt (3 * g) : ℂ) • h.2.toLp (fun φ => (φ 0 : ℂ) * F φ)))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [norm_toLp_sq_eq, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hg)]
  rw [sum_sqNorm_eq h.1.2.1, sqNorm_eq_integral h.2, add_assoc]

/-- The adjoint of the inclusion of the form graph into (L^2). -/
noncomputable def hpEnergyAdjoint (μ : Measure (TorusField L)) (g : ℝ) :
    Lp ℂ 2 μ →L[ℂ] hpEnergySpace μ g :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := hpEnergySpace μ g) (F := Lp ℂ 2 μ) (hpEnergyInclusion μ g)

private theorem inner_hpEnergyAdjoint (μ : Measure (TorusField L)) (g : ℝ)
    (f : Lp ℂ 2 μ) (x : hpEnergySpace μ g) :
    ⟪x, hpEnergyAdjoint μ g f⟫_ℂ = ⟪hpEnergyInclusion μ g x, f⟫_ℂ := by
  simp only [hpEnergyAdjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem hpEnergyAdjoint_inner (μ : Measure (TorusField L)) (g : ℝ)
    (f : Lp ℂ 2 μ) (x : hpEnergySpace μ g) :
    ⟪hpEnergyAdjoint μ g f, x⟫_ℂ = ⟪f, hpEnergyInclusion μ g x⟫_ℂ := by
  simp only [hpEnergyAdjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The bounded part of the shifted torus form after moving one copy of
the identity into the energy norm. -/
noncomputable def hpEnergyPerturbation (L : ℕ) [NeZero L] (mass g s : ℝ) (z : Fin 4 → ℂ) :
    Lp ℂ 2 (torusGibbs L mass g) →L[ℂ] Lp ℂ 2 (torusGibbs L mass g) :=
  ((mass + s - 1 : ℝ) : ℂ) • 1 + ∑ k : Fin 4,
    ((2 : ℂ) • 1 - Complex.exp (Complex.I * z k) • torusGibbsShiftL mass g (unitSite k) -
      Complex.exp (-(Complex.I * z k)) • torusGibbsShiftL mass g (-unitSite k))

/-- The shifted complex torus form represented by a bounded operator on
the energy space. -/
noncomputable def hpEnergyOperator (L : ℕ) [NeZero L] (mass g s : ℝ) (z : Fin 4 → ℂ) :
    hpEnergySpace (torusGibbs L mass g) g →L[ℂ] hpEnergySpace (torusGibbs L mass g) g :=
  let J := hpEnergyInclusion (torusGibbs L mass g) g
  (1 : hpEnergySpace (torusGibbs L mass g) g →L[ℂ] hpEnergySpace (torusGibbs L mass g) g) +
    (ContinuousLinearMap.adjoint (E := hpEnergySpace (torusGibbs L mass g) g) J).comp ((hpEnergyPerturbation L mass g s z).comp J)

theorem analyticAt_hpEnergyOperator (L : ℕ) [NeZero L] (mass g s : ℝ) (z : Fin 4 → ℂ) :
    AnalyticAt ℂ (hpEnergyOperator L mass g s) z := by
  let J := hpEnergyInclusion (torusGibbs L mass g) g
  let V := hpEnergySpace (torusGibbs L mass g) g
  let H := Lp ℂ 2 (torusGibbs L mass g)
  let C : (H →L[ℂ] H) →L[ℂ] (V →L[ℂ] H) :=
    (ContinuousLinearMap.apply ℂ (V →L[ℂ] H) J).comp (ContinuousLinearMap.compL ℂ V H H)
  let Jstar : H →L[ℂ] V := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := V) (F := H) J
  let C' := ContinuousLinearMap.compL ℂ V H V Jstar
  have ha : AnalyticAt ℂ (hpEnergyPerturbation L mass g s) z := by
    unfold hpEnergyPerturbation
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro k _
    have hk : AnalyticAt ℂ (fun w : Fin 4 → ℂ => w k) z :=
      (ContinuousLinearMap.proj k : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt z
    have hz : AnalyticAt ℂ (fun w : Fin 4 → ℂ => Complex.I * w k) z := analyticAt_const.mul hk
    exact (analyticAt_const.sub (hz.cexp'.smul analyticAt_const)).sub
      (hz.neg.cexp'.smul analyticAt_const)
  have hC : AnalyticAt ℂ (fun A : H →L[ℂ] H => C' (C A)) (hpEnergyPerturbation L mass g s z) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := H →L[ℂ] H) (F := V →L[ℂ] V)
      (C'.comp C) (hpEnergyPerturbation L mass g s z)
  have hc := hC.comp (f := hpEnergyPerturbation L mass g s) ha
  exact analyticAt_const.add hc

theorem re_inner_hpEnergyOperator (L : ℕ) [NeZero L] (mass g s : ℝ) (z : Fin 4 → ℂ)
    (u : hpEnergySpace (torusGibbs L mass g) g) :
    let J := hpEnergyInclusion (torusGibbs L mass g) g
    let x := J u
    (⟪u, hpEnergyOperator L mass g s z u⟫_ℂ).re =
      ‖u‖ ^ 2 + (mass + s - 1) * ‖x‖ ^ 2 +
        ∑ k : Fin 4, (2 * ‖x‖ ^ 2 -
          (Complex.exp (Complex.I * z k) * ⟪x, torusGibbsShiftL mass g (unitSite k) x⟫_ℂ +
            Complex.exp (-(Complex.I * z k)) *
              star ⟪x, torusGibbsShiftL mass g (unitSite k) x⟫_ℂ).re) := by
  let J := hpEnergyInclusion (torusGibbs L mass g) g
  let x := J u
  change _ = ‖u‖ ^ 2 + (mass + s - 1) * ‖x‖ ^ 2 + _
  simp only [hpEnergyOperator, add_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    Complex.add_re]
  have hre : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [hre]
  change ‖u‖ ^ 2 + (⟪x, hpEnergyPerturbation L mass g s z x⟫_ℂ).re = _
  unfold hpEnergyPerturbation
  have hxre : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  simp only [add_apply, smul_apply, one_apply_eq_self, sum_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_sum, inner_sum, sub_apply, inner_sub_right,
    inner_torusGibbsShiftL_neg, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hxre]
  rw [← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [x, J]
  norm_num
  ring

private theorem re_real_phase_pair (q : ℝ) (a : ℂ) :
    (Complex.exp (Complex.I * (q : ℂ)) * a +
        Complex.exp (-(Complex.I * (q : ℂ))) * star a).re =
      2 * (Complex.exp (Complex.I * (q : ℂ)) * a).re := by
  have hc : star (Complex.I * (q : ℂ)) = -(Complex.I * (q : ℂ)) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hs : Complex.exp (-(Complex.I * (q : ℂ))) = star (Complex.exp (Complex.I * (q : ℂ))) := by
    rw [← hc]
    exact Complex.exp_conj _
  rw [hs, ← star_mul' (Complex.exp (Complex.I * (q : ℂ))) a, Complex.add_re,
    Complex.star_def, Complex.conj_re, two_mul]

private theorem norm_phase_sub_sq (mass g : ℝ) (y : TorusSite L) (q : ℝ)
    (x : Lp ℂ 2 (torusGibbs L mass g)) :
    ‖x - Complex.exp (Complex.I * (q : ℂ)) • torusGibbsShiftL mass g y x‖ ^ 2 =
      2 * ‖x‖ ^ 2 - 2 * (Complex.exp (Complex.I * (q : ℂ)) *
        ⟪x, torusGibbsShiftL mass g y x⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_exp_I_mul_ofReal,
    one_mul, norm_torusGibbsShiftL_apply]
  change ‖x‖ ^ 2 - 2 * (Complex.exp (Complex.I * (q : ℂ)) *
        ⟪x, torusGibbsShiftL mass g y x⟫_ℂ).re + ‖x‖ ^ 2 = _
  ring

private theorem phase_term_sqNorm (mass g : ℝ) (y : TorusSite L) (q : ℝ)
    {F : TorusField L → ℂ} (h : MemLp F 2 (torusGibbs L mass g)) :
    ‖h.toLp F - Complex.exp (Complex.I * (q : ℂ)) • torusGibbsShiftL mass g y (h.toLp F)‖ ^ 2 =
      (sqNorm (torusGibbs L mass g) (fun φ => F φ -
        Complex.exp (Complex.I * (q : ℂ)) * torusShift L y F φ)).toReal := by
  let c := Complex.exp (Complex.I * (q : ℂ))
  have hs := h.comp_measurePreserving (measurePreserving_torusGibbs_shift mass g y)
  have ht := h.sub (hs.const_smul c)
  change ‖h.toLp F - c • torusGibbsShiftL mass g y (h.toLp F)‖ ^ 2 =
    (sqNorm (torusGibbs L mass g) (F - c • (F ∘ fun (φ : TorusField L) z => φ (z + y)))).toReal
  rw [← norm_toLp_sq_eq ht, MemLp.toLp_sub h (hs.const_smul c), MemLp.toLp_const_smul c hs]
  rfl

/-- At real momenta the Hilbert-space representation agrees with the
torus quadratic form, including its spectral shift. -/
theorem re_inner_hpEnergyOperator_real (mass g s : ℝ) (hg : 0 ≤ g) (q : Fin 4 → ℝ)
    {F : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L (torusGibbs L mass g) F G) :
    (⟪hpEnergyVector g h,
      hpEnergyOperator L mass g s (fun k => (q k : ℂ)) (hpEnergyVector g h)⟫_ℂ).re =
      hpForm L (torusGibbs L mass g) mass g q F G +
        s * (sqNorm (torusGibbs L mass g) F).toReal := by
  let μ := torusGibbs L mass g
  have hpot :
      (∫ φ, (mass + 3 * g * φ 0 ^ 2) * ‖F φ‖ ^ 2 ∂μ) =
        mass * (sqNorm μ F).toReal + (3 * g) * ∫ φ, ‖(φ 0 : ℂ) * F φ‖ ^ 2 ∂μ := by
    have hF := (memLp_two_iff_integrable_sq_norm h.1.1.aestronglyMeasurable).mp h.1.1
    have hw := (memLp_two_iff_integrable_sq_norm h.2.aestronglyMeasurable).mp h.2
    rw [sqNorm_eq_integral h.1.1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hF.const_mul mass) (hw.const_mul (3 * g))]
    apply integral_congr_ae
    filter_upwards [] with φ
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hterms (k : Fin 4) :
      2 * ‖h.1.1.toLp F‖ ^ 2 - 2 * (Complex.exp (Complex.I * (q k : ℂ)) *
        ⟪h.1.1.toLp F, torusGibbsShiftL mass g (unitSite k) (h.1.1.toLp F)⟫_ℂ).re =
      (sqNorm μ (fun φ => F φ - Complex.exp (Complex.I * (q k : ℂ)) *
        torusShift L (unitSite k) F φ)).toReal :=
    (norm_phase_sub_sq mass g (unitSite k) (q k) (h.1.1.toLp F)).symm.trans
      (phase_term_sqNorm mass g (unitSite k) (q k) h.1.1)
  dsimp only [μ] at hpot hterms
  rw [re_inner_hpEnergyOperator]
  simp only [hpEnergyInclusion_vector, re_real_phase_pair, norm_hpEnergyVector_sq hg, hpForm, hpot]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => hterms k)
  rw [hs, norm_toLp_sq_eq]
  ring

private theorem dense_hpEnergyVector (μ : Measure (TorusField L)) (g : ℝ) :
    Dense {u : hpEnergySpace μ g | ∃ (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) (h : HpFormDomain L μ F G),
      u = hpEnergyVector g h} := by
  rw [Subtype.dense_iff]
  have hImage : Subtype.val ''
      {u : hpEnergySpace μ g | ∃ (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) (h : HpFormDomain L μ F G),
      u = hpEnergyVector g h} =
      (hpEnergyGraph μ g : Set (HpEnergyAmbient L μ)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨F, G, h, rfl⟩, rfl⟩
      exact ⟨F, G, h, rfl⟩
    · rintro ⟨F, G, h, rfl⟩
      exact ⟨hpEnergyVector g h, ⟨F, G, h, rfl⟩, rfl⟩
  intro x hx
  exact (congrArg closure hImage).symm ▸ (show x ∈ closure (hpEnergyGraph μ g : Set _) from hx)

private theorem hpEnergyOperator_real_lower
    (mass g s : ℝ) (hg : 0 ≤ g) (p : Fin 4 → ℝ)
    (hform : ∀ F G, HpFormDomain L (torusGibbs L mass g) F G →
      0 ≤ hpForm L (torusGibbs L mass g) mass g p F G)
    (u : hpEnergySpace (torusGibbs L mass g) g) :
    s * ‖hpEnergyInclusion (torusGibbs L mass g) g u‖ ^ 2 ≤
      (⟪u, hpEnergyOperator L mass g s (fun k => (p k : ℂ)) u⟫_ℂ).re := by
  let μ := torusGibbs L mass g
  let A := hpEnergyOperator L mass g s (fun k => (p k : ℂ))
  let J := hpEnergyInclusion μ g
  have hc : IsClosed {u | s * ‖J u‖ ^ 2 ≤ (⟪u, A u⟫_ℂ).re} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsubset : {u : hpEnergySpace μ g | ∃ (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) (h : HpFormDomain L μ F G),
      u = hpEnergyVector g h} ⊆
      {u | s * ‖J u‖ ^ 2 ≤ (⟪u, A u⟫_ℂ).re} := by
    rintro u ⟨F, G, h, rfl⟩
    change s * ‖hpEnergyInclusion μ g (hpEnergyVector g h)‖ ^ 2 ≤
      (⟪hpEnergyVector g h, hpEnergyOperator L mass g s (fun k => (p k : ℂ)) (hpEnergyVector g h)⟫_ℂ).re
    rw [re_inner_hpEnergyOperator_real mass g s hg p h, hpEnergyInclusion_vector, norm_toLp_sq_eq]
    exact le_add_of_nonneg_left (hform F G h)
  exact closure_minimal hsubset hc ((dense_hpEnergyVector μ g) u)

/-- On the tube, the shifted form dominates half of the spectral shift
times the squared Gibbs (L^2) norm. -/
theorem hpEnergyOperator_tube_lower
    (mass g : ℝ) (hg : 0 ≤ g) {R : ℝ} (hR : 0 < R)
    {z : Fin 4 → ℂ} (hz : z ∈ imTube ((1 / 4 : ℝ) / max R 1))
    (hform : ∀ p F G, HpFormDomain L (torusGibbs L mass g) F G →
      0 ≤ hpForm L (torusGibbs L mass g) mass g p F G)
    (u : hpEnergySpace (torusGibbs L mass g) g) :
    (1 / (2 * R ^ 2)) * ‖hpEnergyInclusion (torusGibbs L mass g) g u‖ ^ 2 ≤
      (⟪u, hpEnergyOperator L mass g (R ^ 2)⁻¹ z u⟫_ℂ).re := by
  let p := fun k : Fin 4 => (z k).re
  let x := hpEnergyInclusion (torusGibbs L mass g) g u
  let a := fun k : Fin 4 => ⟪x, torusGibbsShiftL mass g (unitSite k) x⟫_ℂ
  have ha (k : Fin 4) : ‖a k‖ ≤ ‖x‖ ^ 2 := by
    dsimp only [a]
    simpa only [norm_torusGibbsShiftL_apply, pow_two] using
      norm_inner_le_norm x (torusGibbsShiftL mass g (unitSite k) x)
  have hphase := tube_phase_pair_loss hR hz a (sq_nonneg ‖x‖) ha
  have hform' := hpEnergyOperator_real_lower mass g (R ^ 2)⁻¹ hg p (hform p) u
  rw [re_inner_hpEnergyOperator] at hform' ⊢
  simp only [re_real_phase_pair] at hform'
  have heq : (R ^ 2)⁻¹ = 2 * (1 / (2 * R ^ 2)) := by field_simp
  rw [heq] at hform' ⊢
  simp only [Finset.sum_sub_distrib] at hphase hform' ⊢
  dsimp only [p, a, x] at hphase hform'
  linarith

private theorem hpEnergyOperator_coercive (mass g s : ℝ) (z : Fin 4 → ℂ) {b : ℝ}
    (hb : 0 < b)
    (hB : ∀ u : hpEnergySpace (torusGibbs L mass g) g,
      b * ‖hpEnergyInclusion (torusGibbs L mass g) g u‖ ^ 2 ≤
        (⟪u, hpEnergyOperator L mass g s z u⟫_ℂ).re) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : hpEnergySpace (torusGibbs L mass g) g,
      a * ‖u‖ ^ 2 ≤ (⟪u, hpEnergyOperator L mass g s z u⟫_ℂ).re := by
  let J := hpEnergyInclusion (torusGibbs L mass g) g
  let B := hpEnergyPerturbation L mass g s z
  let C := ‖B‖ / b
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hb.le
  refine ⟨(1 + C)⁻¹, inv_pos.mpr (by linarith), fun u => ?_⟩
  let x := J u
  let E := (⟪u, hpEnergyOperator L mass g s z u⟫_ℂ).re
  have he : E = ‖u‖ ^ 2 + (⟪x, B x⟫_ℂ).re := by
    simp only [E, hpEnergyOperator, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      inner_add_right, ContinuousLinearMap.adjoint_inner_right, Complex.add_re]
    rw [show (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm]
  have hnorm : -(⟪x, B x⟫_ℂ).re ≤ ‖B‖ * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖⟪x, B x⟫_ℂ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖x‖ * ‖B x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hE : b * ‖x‖ ^ 2 ≤ E := hB u
  have hCE := mul_le_mul_of_nonneg_left hE hC
  have hCb : C * b = ‖B‖ := div_mul_cancel₀ _ hb.ne'
  rw [← mul_assoc, hCb] at hCE
  change (1 + C)⁻¹ * ‖u‖ ^ 2 ≤ E
  rw [← div_eq_inv_mul, div_le_iff₀ (by linarith : 0 < 1 + C)]
  nlinarith only [he, hnorm, hCE]

/-- The constant vector used to evaluate the scalar resolvent. -/
noncomputable def hpEnergyConstant (μ : Measure (TorusField L)) [IsProbabilityMeasure μ] :
    Lp ℂ 2 μ :=
  (memLp_const (1 : ℂ)).toLp (fun _ => 1)

omit [NeZero L] in
private theorem norm_hpEnergyConstant (μ : Measure (TorusField L)) [IsProbabilityMeasure μ] :
    ‖hpEnergyConstant μ‖ = 1 := by
  have h : ‖hpEnergyConstant μ‖ ^ 2 = 1 := by
    unfold hpEnergyConstant
    rw [norm_toLp_sq_eq (memLp_const (1 : ℂ)), sqNorm_eq_integral (memLp_const (1 : ℂ))]
    simp
  nlinarith [norm_nonneg (hpEnergyConstant μ)]

/-- The finite-torus holomorphic scalar resolvent from line 4722. -/
noncomputable def hpEnergyScalar (L : ℕ) [NeZero L] (mass g R : ℝ)
    [IsProbabilityMeasure (torusGibbs L mass g)] (z : Fin 4 → ℂ) : ℂ :=
  let μ := torusGibbs L mass g
  let J := hpEnergyInclusion μ g
  let e := hpEnergyConstant μ
  let Jstar := hpEnergyAdjoint μ g
  ((R : ℂ) ^ 2)⁻¹ * ⟪e, J (Ring.inverse (hpEnergyOperator L mass g (R ^ 2)⁻¹ z) (Jstar e))⟫_ℂ

theorem hpEnergyScalar_analyticOnNhd
    (mass g : ℝ) [IsProbabilityMeasure (torusGibbs L mass g)] (hg : 0 ≤ g)
    {R : ℝ} (hR : 0 < R)
    (hform : ∀ p F G, HpFormDomain L (torusGibbs L mass g) F G →
      0 ≤ hpForm L (torusGibbs L mass g) mass g p F G) :
    AnalyticOnNhd ℂ (hpEnergyScalar L mass g R) (imTube ((1 / 4 : ℝ) / max R 1)) := by
  let μ := torusGibbs L mass g
  let J := hpEnergyInclusion μ g
  let e := hpEnergyConstant μ
  let A := hpEnergyOperator L mass g (R ^ 2)⁻¹
  let b := 1 / (2 * R ^ 2)
  have hb : 0 < b := by positivity
  let Jstar := hpEnergyAdjoint μ g
  have hbound (z : Fin 4 → ℂ) (hz : z ∈ imTube ((1 / 4 : ℝ) / max R 1)) := hpEnergyOperator_tube_lower mass g hg hR hz hform
  intro z hz
  obtain ⟨a, ha, hA⟩ := hpEnergyOperator_coercive mass g (R ^ 2)⁻¹ z hb (hbound z hz)
  have h := analyticAt_weak_resolvent_pairing A J e (Jstar e)
    (analyticAt_hpEnergyOperator L mass g (R ^ 2)⁻¹ z) ha hA
  unfold hpEnergyScalar
  exact analyticAt_const.mul h

theorem norm_hpEnergyScalar_le
    (mass g : ℝ) [IsProbabilityMeasure (torusGibbs L mass g)] (hg : 0 ≤ g)
    {R : ℝ} (hR : 0 < R)
    (hform : ∀ p F G, HpFormDomain L (torusGibbs L mass g) F G →
      0 ≤ hpForm L (torusGibbs L mass g) mass g p F G) :
    ∀ z ∈ imTube ((1 / 4 : ℝ) / max R 1), ‖hpEnergyScalar L mass g R z‖ ≤ 2 := by
  let μ := torusGibbs L mass g
  let J := hpEnergyInclusion μ g
  let e := hpEnergyConstant μ
  let A := hpEnergyOperator L mass g (R ^ 2)⁻¹
  let b := 1 / (2 * R ^ 2)
  have hb : 0 < b := by positivity
  let Jstar := hpEnergyAdjoint μ g
  have hbound (z : Fin 4 → ℂ) (hz : z ∈ imTube ((1 / 4 : ℝ) / max R 1)) := hpEnergyOperator_tube_lower mass g hg hR hz hform
  intro z hz
  obtain ⟨a, ha, hA⟩ := hpEnergyOperator_coercive mass g (R ^ 2)⁻¹ z hb (hbound z hz)
  have hAdj (f : Lp ℂ 2 μ) (x : hpEnergySpace μ g) :
      ⟪x, Jstar f⟫_ℂ = ⟪J x, f⟫_ℂ :=
    inner_hpEnergyAdjoint μ g f x
  have hBL (x : hpEnergySpace μ g) : b * ‖J x‖ ^ 2 ≤ (⟪x, A z x⟫_ℂ).re := hbound z hz x
  have he : ‖e‖ = 1 := norm_hpEnergyConstant μ
  have hc : ‖⟪e, J (Ring.inverse (A z) (Jstar e))⟫_ℂ‖ ≤ b⁻¹ :=
    @norm_weak_resolvent_pairing_le (hpEnergySpace μ g) inferInstance inferInstance
      (hpEnergySpace_complete μ g) (Lp ℂ 2 μ) inferInstance inferInstance
      (A z) J Jstar hAdj a b ha hb hA hBL e he
  unfold hpEnergyScalar
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  calc
    _ ≤ (R ^ 2)⁻¹ * b⁻¹ := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 := by dsimp [b]; field_simp


private theorem hpEnergyOperator_real_symmetric (mass g s : ℝ) (q : Fin 4 → ℝ) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := hpEnergySpace (torusGibbs L mass g) g)
      (hpEnergyOperator L mass g s (fun k => (q k : ℂ))).toLinearMap := by
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro u
  let J := hpEnergyInclusion (torusGibbs L mass g) g
  let x := J u
  have hc k : star (Complex.exp (Complex.I * (q k : ℂ))) =
      Complex.exp (-(Complex.I * (q k : ℂ))) := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (q k : ℂ))) = _
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hs : star ⟪u, hpEnergyOperator L mass g s (fun k => (q k : ℂ)) u⟫_ℂ =
      ⟪u, hpEnergyOperator L mass g s (fun k => (q k : ℂ)) u⟫_ℂ := by
    simp only [hpEnergyOperator, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      inner_add_right, ContinuousLinearMap.adjoint_inner_right]
    change star (⟪u, u⟫_ℂ + ⟪x, hpEnergyPerturbation L mass g s (fun k => (q k : ℂ)) x⟫_ℂ) = _
    unfold hpEnergyPerturbation
    simp only [add_apply, sum_apply, smul_apply, one_apply_eq_self, sub_apply,
      inner_add_right, inner_sub_right, inner_smul_right, inner_sum, inner_torusGibbsShiftL_neg,
      star_add, star_sub, star_mul, star_sum, star_star]
    have hxu : star ⟪u,u⟫_ℂ = ⟪u,u⟫_ℂ := inner_conj_symm u u
    have hxx : star ⟪x,x⟫_ℂ = ⟪x,x⟫_ℂ := inner_conj_symm x x
    have castStar (r : ℝ) : star ((r : ℝ) : ℂ) = r := Complex.conj_ofReal r
    simp only [hxu, hxx, castStar, show star (2 : ℂ) = 2 from Complex.conj_ofNat 2]
    congr 1
    congr 1
    · exact mul_comm _ _
    apply Finset.sum_congr rfl
    intro k _
    rw [← hc, star_star, hc]
    ring
  change star ⟪hpEnergyOperator L mass g s (fun k => (q k : ℂ)) u, u⟫_ℂ =
    ⟪hpEnergyOperator L mass g s (fun k => (q k : ℂ)) u, u⟫_ℂ
  have hh : star ⟪hpEnergyOperator L mass g s (fun k => (q k : ℂ)) u, u⟫_ℂ =
      ⟪u, hpEnergyOperator L mass g s (fun k => (q k : ℂ)) u⟫_ℂ := inner_conj_symm _ _
  exact hh.trans (hs.symm.trans (inner_conj_symm _ _))

private theorem meanC_hpEnergyVector (μ : Measure (TorusField L)) [IsProbabilityMeasure μ]
    (g : ℝ) {F : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L μ F G) :
    ⟪hpEnergyConstant μ, hpEnergyInclusion μ g (hpEnergyVector g h)⟫_ℂ = meanC μ F := by
  rw [hpEnergyInclusion_vector, L2.inner_def, meanC]
  apply integral_congr_ae
  filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp, h.1.1.coeFn_toLp] with φ he hF
  change ⟪(hpEnergyConstant μ : TorusField L → ℂ) φ, _⟫_ℂ = _
  rw [show (hpEnergyConstant μ : TorusField L → ℂ) φ = 1 from he, hF]
  simp

/-- At real momenta with the minimum in (e.varA), the analytic torus
resolvent has the prescribed value. -/
theorem hpEnergyScalar_eq_inv_of_isLeast (mass g : ℝ) [IsProbabilityMeasure (torusGibbs L mass g)]
    (hg : 0 ≤ g) {R : ℝ} (hR : 0 < R) (q : Fin 4 → ℝ)
    (hform : ∀ p F G, HpFormDomain L (torusGibbs L mass g) F G →
      0 ≤ hpForm L (torusGibbs L mass g) mass g p F G)
    {m : ℝ}
    (hm : IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L mass g) F G ∧
        meanC (torusGibbs L mass g) F = 1 ∧ v = hpForm L (torusGibbs L mass g) mass g q F G +
          (R ^ 2)⁻¹ * (sqNorm (torusGibbs L mass g) F).toReal} m) :
    hpEnergyScalar L mass g R (fun k => (q k : ℂ)) = ((R : ℂ) ^ 2 * (m : ℂ))⁻¹ := by
  let μ := torusGibbs L mass g
  let V := hpEnergySpace μ g
  let J := hpEnergyInclusion μ g
  let e := hpEnergyConstant μ
  let v : V := hpEnergyAdjoint μ g e
  let z : Fin 4 → ℂ := fun k => q k
  let A := hpEnergyOperator L mass g (R ^ 2)⁻¹ z
  let D := (hpEnergyGraph μ g).comap V.subtype
  have hd (u : V) : u ∈ D ↔ ∃ (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ)
      (h : HpFormDomain L μ F G), u = hpEnergyVector g h := by
    constructor
    · rintro ⟨F, G, h, heq⟩
      exact ⟨F, G, h, Subtype.ext heq⟩
    · rintro ⟨F, G, h, rfl⟩
      exact ⟨F, G, h, rfl⟩
  have hD : Dense (D : Set V) := by
    convert dense_hpEnergyVector μ g using 1
    ext u
    exact hd u
  have hmean F G (h : HpFormDomain L μ F G) : ⟪v, hpEnergyVector g h⟫_ℂ = meanC μ F :=
    (hpEnergyAdjoint_inner μ g e _).trans (meanC_hpEnergyVector μ g h)
  have heq : {b : ℝ | ∃ u ∈ D, ⟪v, u⟫_ℂ = 1 ∧ b = (⟪u, A u⟫_ℂ).re} =
      {b : ℝ | ∃ F G, HpFormDomain L μ F G ∧ meanC μ F = 1 ∧
        b = hpForm L μ mass g q F G + (R ^ 2)⁻¹ * (sqNorm μ F).toReal} := by
    ext b
    constructor
    · rintro ⟨u, hu, hm', rfl⟩
      obtain ⟨F, G, h, rfl⟩ := (hd _).mp hu
      exact ⟨F, G, h, (hmean F G h).symm.trans hm',
        re_inner_hpEnergyOperator_real mass g (R ^ 2)⁻¹ hg q h⟩
    · rintro ⟨F, G, h, hm', rfl⟩
      exact ⟨hpEnergyVector g h, (hd _).mpr ⟨F, G, h, rfl⟩, (hmean F G h).trans hm',
        (re_inner_hpEnergyOperator_real mass g (R ^ 2)⁻¹ hg q h).symm⟩
  have hz : z ∈ imTube ((1 / 4 : ℝ) / max R 1) := by
    simp only [imTube, Set.mem_ofPred_eq, z, Complex.ofReal_im, euclidNorm, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, Real.sqrt_zero]
    positivity
  obtain ⟨a, ha, hA⟩ := hpEnergyOperator_coercive mass g (R ^ 2)⁻¹ z
    (show 0 < 1 / (2 * R ^ 2) by positivity) (hpEnergyOperator_tube_lower mass g hg hR hz hform)
  have hmin : IsLeast {b : ℝ | ∃ u ∈ D, ⟪v, u⟫_ℂ = 1 ∧ b = (⟪u, A u⟫_ℂ).re} m :=
    heq.symm ▸ hm
  have hsym : LinearMap.IsSymmetric (𝕜 := ℂ) (E := V) A.toLinearMap :=
    hpEnergyOperator_real_symmetric mass g (R ^ 2)⁻¹ q
  have hv : ⟪v, Ring.inverse A v⟫_ℂ = (m : ℂ)⁻¹ :=
    @inverse_variational_value_eq_pairing V inferInstance inferInstance
      (hpEnergySpace_complete μ g) A hsym a ha hA v D hD m hmin
  unfold hpEnergyScalar
  change ((R : ℂ) ^ 2)⁻¹ * ⟪e, J (Ring.inverse A v)⟫_ℂ = _
  rw [← hpEnergyAdjoint_inner μ g, ← show hpEnergyAdjoint μ g e = v from rfl, hv, mul_inv_rev, mul_comm]

/-- The torus resolvent depends on momentum through its four phases. -/
theorem hpEnergyScalar_eq_of_phase_eq (mass g R : ℝ)
    [IsProbabilityMeasure (torusGibbs L mass g)] (z w : Fin 4 → ℂ)
    (h : ∀ k, Complex.exp (Complex.I * z k) = Complex.exp (Complex.I * w k)) :
    hpEnergyScalar L mass g R z = hpEnergyScalar L mass g R w := by
  have hn (k : Fin 4) : Complex.exp (-(Complex.I * z k)) = Complex.exp (-(Complex.I * w k)) := by
    rw [Complex.exp_neg, Complex.exp_neg, h k]
  simp only [hpEnergyScalar, hpEnergyOperator, hpEnergyPerturbation, h, hn]

end Phi44.Proofs
