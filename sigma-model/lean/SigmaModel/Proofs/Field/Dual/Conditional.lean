module

public import SigmaModel.Statements.Field.Dual
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # PointDual

The common countable test family and the conditional dual bound at L7503–L7508.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointDual

variable {ι I : Type*} {n : ℕ}

/-- Local test values are continuous on spin configurations. -/
theorem continuous_val (f : LocalFun ι n) : Continuous f.val := by
  exact f.smooth.continuous.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply (x : ι)))

/-- The gradient at each site is continuous on spin configurations. -/
theorem continuous_grad (f : LocalFun ι n) (x : ι) : Continuous (fun q => f.grad q x) := by
  classical
  have ha (i : Fin n) : Continuous (fun q => f.ambGrad q x i) := by
    by_cases hx : x ∈ f.sites
    · simp only [LocalFun.ambGrad, hx, dite_true]
      exact ((f.smooth.continuous_fderiv (by simp)).comp (continuous_pi fun y =>
        continuous_subtype_val.comp (continuous_apply (y : ι)))).clm_apply continuous_const
    · simpa only [LocalFun.ambGrad, hx, dite_false] using
        (continuous_const : Continuous (fun _ : Config ι n => (0 : ℂ)))
  have hq (i : Fin n) : Continuous fun q : Config ι n => (((q x : Amb n) i : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_apply x))))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (ha i).sub
    ((hq i).mul (continuous_finsetSum _ fun j _ => (hq j).mul (ha j))))

/-- Scalar multiplication of local tests, keeping the same sites. -/
noncomputable def scale (c : ℂ) (f : LocalFun ι n) : LocalFun ι n where
  sites := f.sites
  toFun u := c • f.toFun u
  smooth := f.smooth.const_smul c

@[simp] theorem scale_val (c : ℂ) (f : LocalFun ι n) (q : Config ι n) :
    (scale c f).val q = c * f.val q := by
  unfold LocalFun.val scale
  rfl

private theorem scale_ambGrad (c : ℂ) (f : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    (scale c f).ambGrad q x i = c * f.ambGrad q x i := by
  classical
  by_cases hx : x ∈ f.sites
  · have hx' : x ∈ (scale c f).sites := hx
    simp only [LocalFun.ambGrad, hx, hx', dite_true]
    change fderiv ℝ (c • f.toFun) (fun y : f.sites => (q y : Amb n))
      (Pi.single ⟨x, hx⟩ (EuclideanSpace.single i (1 : ℝ))) = _
    rw [fderiv_const_smul (f.smooth.differentiable (by simp) _),
      smul_apply]
    rfl
  · have hx' : x ∉ (scale c f).sites := hx
    simp [LocalFun.ambGrad, hx, hx']

@[simp] theorem scale_grad (c : ℂ) (f : LocalFun ι n) (q : Config ι n) (x : ι) :
    (scale c f).grad q x = c • f.grad q x := by
  ext i
  simp only [LocalFun.grad, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, scale_ambGrad]
  have hsum :
      (∑ j, ((q x : Amb n) j : ℂ) * (c * f.ambGrad q x j)) =
        c * ∑ j, ((q x : Amb n) j : ℂ) * f.ambGrad q x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

section Finite

variable [Fintype I] [Fintype ι]

private abbrev Values (I : Type*) := EuclideanSpace ℂ I
private abbrev Derivatives (I ι : Type*) (n : ℕ) :=
  PiLp 2 (fun _ : I => PiLp 2 (fun _ : ι => EuclideanSpace ℂ (Fin n)))
private abbrev TestGraph (ι I : Type*) (n : ℕ) :=
  C(Config ι n, Values I) × C(Config ι n, Derivatives I ι n)

private noncomputable def graph (f : I → LocalFun ι n) : TestGraph ι I n :=
  (⟨fun q => WithLp.toLp 2 fun i => (f i).val q,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_val (f i))⟩,
   ⟨fun q => WithLp.toLp 2 fun i => WithLp.toLp 2 fun x => (f i).grad q x,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_grad (f i))))⟩)

section Measure

variable (ν : Measure (Config ι n)) [IsFiniteMeasure ν]

/-- A squared L² norm is the integral of the squared norm of its representative. -/
theorem lp_norm_sq_eq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure X}
    (p : Lp E 2 μ) {u : X → E} (h : (p : X → E) =ᵐ[μ] u) :
    ‖p‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  calc
    ‖p‖ ^ 2 = Complex.re (∫ x, ⟪p x, p x⟫_ℂ ∂μ) := by
      rw [← L2.inner_def]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    _ = ∫ x, Complex.re ⟪p x, p x⟫_ℂ ∂μ :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) p p)).symm
    _ = _ := integral_congr_ae (h.mono fun x hx => by
      simp [hx, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])

private noncomputable def graphEnergy (β s : ℝ) (a : TestGraph ι I n) : ℝ :=
  ‖ContinuousMap.toLp 2 ν ℂ a.1‖ ^ 2 + s ^ 2 / β * ‖ContinuousMap.toLp 2 ν ℂ a.2‖ ^ 2

private theorem graphEnergy_eq (β s : ℝ) (f : I → LocalFun ι n) :
    graphEnergy ν β s (graph f) = pointTestEnergy ν β s f := by
  unfold graphEnergy pointTestEnergy
  rw [lp_norm_sq_eq_integral _ (ContinuousMap.coeFn_toLp ν (graph f).1),
    lp_norm_sq_eq_integral _ (ContinuousMap.coeFn_toLp ν (graph f).2)]
  simp [graph, PiLp.norm_sq_eq_of_L2]

private noncomputable def graphPairing {v : Config ι n → EuclideanSpace ℂ I}
    (hv : MemLp v 2 ν) (a : TestGraph ι I n) : ℝ :=
  ‖⟪hv.toLp v, ContinuousMap.toLp 2 ν ℂ a.1⟫_ℂ‖

private theorem graphPairing_eq {v : Config ι n → EuclideanSpace ℂ I}
    (hv : MemLp v 2 ν) (f : I → LocalFun ι n) :
    ENNReal.ofReal (graphPairing ν hv (graph f)) = pointTestPairing ν v f := by
  simp only [graphPairing, pointTestPairing, L2.inner_def]
  congr 2
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (graph f).1]
    with q hq hf
  rw [hq, hf]
  simp only [PiLp.inner_apply, RCLike.inner_apply, graph,
    ContinuousMap.coe_mk]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem graphPairing_le (β s : ℝ) (hβ : 0 < β)
    {v : Config ι n → EuclideanSpace ℂ I} (hv : MemLp v 2 ν) (a : TestGraph ι I n) :
    graphPairing ν hv a ≤ ‖hv.toLp v‖ * (graphEnergy ν β s a).sqrt := by
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp 2 ν ℂ a.1))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- The energy is nonnegative at positive inverse temperature. -/
theorem energy_nonneg (β s : ℝ) (hβ : 0 < β) (f : I → LocalFun ι n) :
    0 ≤ pointTestEnergy ν β s f := by
  rw [← graphEnergy_eq ν β s f]
  unfold graphEnergy
  positivity

/-- Cauchy–Schwarz in the conditional fibre. -/
theorem pairing_le (β s : ℝ) (hβ : 0 < β)
    {v : Config ι n → EuclideanSpace ℂ I} (hv : MemLp v 2 ν) (f : I → LocalFun ι n) :
    pointTestPairing ν v f ≤ eLpNorm v 2 ν * ENNReal.ofReal (pointTestEnergy ν β s f).sqrt := by
  rw [← graphPairing_eq ν hv f, ← graphEnergy_eq ν β s f]
  have h := ENNReal.ofReal_le_ofReal (graphPairing_le ν β s hβ hv (graph f))
  rwa [ENNReal.ofReal_mul (norm_nonneg _), Lp.norm_toLp,
    ENNReal.ofReal_toReal hv.eLpNorm_ne_top] at h

omit [IsFiniteMeasure ν] in
private theorem energy_scale (β s : ℝ) (c : ℂ) (f : I → LocalFun ι n) :
    pointTestEnergy ν β s (fun i => scale c (f i)) = ‖c‖ ^ 2 * pointTestEnergy ν β s f := by
  unfold pointTestEnergy
  simp only [scale_val, scale_grad, norm_mul, norm_smul, mul_pow, ← Finset.mul_sum,
    integral_const_mul]
  ring

omit [Fintype ι] [IsFiniteMeasure ν] in
private theorem pairing_scale {v : Config ι n → EuclideanSpace ℂ I} (c : ℂ)
    (f : I → LocalFun ι n) :
    pointTestPairing ν v (fun i => scale c (f i)) =
      ENNReal.ofReal ‖c‖ * pointTestPairing ν v f := by
  unfold pointTestPairing
  have h (q : Config ι n) : (∑ i, star (v q i) * (scale c (f i)).val q) =
      c * ∑ i, star (v q i) * (f i).val q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [scale_val]; ring
  simp only [h, integral_const_mul, norm_mul, ENNReal.ofReal_mul (norm_nonneg c)]

end Measure
end Finite

open Classical in
private noncomputable def score (ν : Measure (Config ι n)) [Fintype ι] [Fintype I]
    (β s : ℝ) (v : Config ι n → EuclideanSpace ℂ I) (f : I → LocalFun ι n) : ℝ≥0∞ :=
  if 0 < pointTestEnergy ν β s f then
    pointTestPairing ν v f / ENNReal.ofReal (pointTestEnergy ν β s f).sqrt
  else 0

section Dense

variable [Fintype I] [Fintype ι] (ν : Measure (Config ι n)) [IsFiniteMeasure ν]

private noncomputable def graphScore (β s : ℝ) {v : Config ι n → EuclideanSpace ℂ I}
    (hv : MemLp v 2 ν) (a : TestGraph ι I n) : ℝ≥0∞ :=
  if 0 < graphEnergy ν β s a then
    ENNReal.ofReal (graphPairing ν hv a / (graphEnergy ν β s a).sqrt)
  else 0

private theorem graphScore_eq (β s : ℝ) {v : Config ι n → EuclideanSpace ℂ I}
    (hv : MemLp v 2 ν) (f : I → LocalFun ι n) :
    graphScore ν β s hv (graph f) = score ν β s v f := by
  unfold graphScore score
  rw [← graphEnergy_eq ν β s f, ← graphPairing_eq ν hv f]
  split
  · rw [ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 (by assumption))]
  · rfl

private theorem graphScore_continuousAt (β s : ℝ) {v : Config ι n → EuclideanSpace ℂ I}
    (hv : MemLp v 2 ν) (a : TestGraph ι I n) (ha : 0 < graphEnergy ν β s a) :
    ContinuousAt (graphScore ν β s hv) a := by
  have hE : Continuous (graphEnergy ν β s : TestGraph ι I n → ℝ) := by
    unfold graphEnergy
    fun_prop
  have hP : Continuous (graphPairing ν hv : TestGraph ι I n → ℝ) := by
    unfold graphPairing
    fun_prop
  refine (ENNReal.continuous_ofReal.continuousAt.comp
    (hP.continuousAt.div (hE.continuousAt.sqrt) (Real.sqrt_pos.2 ha).ne')).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt hE.continuousAt ha] with b hb
  simp only [graphScore, ite_eq_left hb, Function.comp_apply, Pi.div_apply]

private theorem score_le_countable (β s : ℝ) {v : Config ι n → EuclideanSpace ℂ I}
    (hv : MemLp v 2 ν) {A : Set (I → LocalFun ι n)}
    (hA : Set.range graph ⊆ closure (graph '' A)) (f : I → LocalFun ι n) :
    score ν β s v f ≤ ⨆ g ∈ A, score ν β s v g := by
  by_cases hf : 0 < pointTestEnergy ν β s f
  · rw [← graphScore_eq ν β s hv f]
    have hf' : 0 < graphEnergy ν β s (graph f) := by rwa [graphEnergy_eq]
    refine ContinuousWithinAt.closure_le (hA (Set.mem_range_self f))
      (graphScore_continuousAt ν β s hv _ hf').continuousWithinAt continuousWithinAt_const ?_
    rintro b ⟨g, hg, rfl⟩
    rw [graphScore_eq ν β s hv g]
    exact le_iSup₂ (f := fun a (_ : a ∈ A) => score ν β s v a) g hg
  · rw [score, ite_eq_right hf]
    exact bot_le

private theorem exists_countable_graph :
    ∃ A : Set (I → LocalFun ι n), A.Countable ∧ Set.range graph ⊆ closure (graph '' A) := by
  classical
  obtain ⟨D, hDc, hDr, hD⟩ := TopologicalSpace.exists_countable_dense_subset (Set.range
    (graph : (I → LocalFun ι n) → TestGraph ι I n))
  have hp (d : D) := (hDr d.property : d.val ∈ Set.range
    (graph : (I → LocalFun ι n) → TestGraph ι I n))
  let lift (d : D) := (hp d).choose
  let := hDc.to_subtype
  refine ⟨Set.range lift, Set.countable_range _, ?_⟩
  apply hD.trans (closure_mono ?_)
  intro d hd
  refine ⟨lift ⟨d, hd⟩, Set.mem_range_self _, ?_⟩
  exact (hp ⟨d, hd⟩).choose_spec

end Dense

section Conditional

variable {t w : ℕ} [Fintype I]

private theorem score_le_dual (β s : ℝ) (Q : Finset (Site t w))
    (V : Config (Site t w) n → EuclideanSpace ℂ I) (η : Config (Site t w) n)
    (hv : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)) (f : I → LocalFun Q n) :
    score (condLaw β Q η) β s (fun q => V (glue Q q η)) f ≤ pointDual β s Q V η := by
  classical
  let ν := condLaw β Q η
  let v := fun q => V (glue Q q η)
  let E := pointTestEnergy ν β s f
  by_cases hE : 0 < E
  · have hr : 0 < E.sqrt := Real.sqrt_pos.2 hE
    let c : ℂ := (E.sqrt⁻¹ : ℝ)
    have hc : ‖c‖ = E.sqrt⁻¹ := by simp [c, Complex.norm_real, abs_of_pos hr]
    have hg : pointTestEnergy ν β s (fun i => scale c (f i)) ≤ 1 := by
      rw [energy_scale, hc, inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne']
    have hp := pairing_scale ν (v := v) c f
    rw [hc, ENNReal.ofReal_inv_of_pos hr, mul_comm, ← div_eq_mul_inv] at hp
    unfold score pointDual
    rw [ite_eq_left hE, ite_eq_left hv, ← hp]
    exact le_iSup₂ (f := fun a (_ : pointTestEnergy ν β s a ≤ 1) => pointTestPairing ν v a)
      (fun i => scale c (f i)) hg
  · unfold score
    rw [ite_eq_right hE]
    exact bot_le

/-- Undo the energy normalization of an arbitrary fibre test. -/
theorem pairing_le_dual (hn : 0 < n) (β s : ℝ) (hβ : 0 < β) (Q : Finset (Site t w))
    (V : Config (Site t w) n → EuclideanSpace ℂ I) (η : Config (Site t w) n)
    (hv : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)) (f : I → LocalFun Q n) :
    pointTestPairing (condLaw β Q η) (fun q => V (glue Q q η)) f ≤
      pointDual β s Q V η * ENNReal.ofReal (pointTestEnergy (condLaw β Q η) β s f).sqrt := by
  have := isProbabilityMeasure_condLaw hn β Q η
  by_cases hE : 0 < pointTestEnergy (condLaw β Q η) β s f
  · have hr := Real.sqrt_pos.2 hE
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.2 hr)) ENNReal.ofReal_ne_top).1
    simpa only [score, ite_eq_left hE] using score_le_dual β s Q V η hv f
  · have hzero := le_antisymm (le_of_not_gt hE) (energy_nonneg _ β s hβ f)
    have hp := pairing_le _ β s hβ hv f
    simpa only [hzero, Real.sqrt_zero, ENNReal.ofReal_zero, mul_zero] using hp

private theorem dual_le_fibre_norm (hn : 0 < n) (β s : ℝ) (hβ : 0 < β) (Q : Finset (Site t w))
    (V : Config (Site t w) n → EuclideanSpace ℂ I) (η : Config (Site t w) n)
    (hv : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)) :
    pointDual β s Q V η ≤ eLpNorm (fun q => V (glue Q q η)) 2 (condLaw β Q η) := by
  have := isProbabilityMeasure_condLaw hn β Q η
  unfold pointDual
  rw [ite_eq_left hv]
  refine iSup₂_le fun f hf => (pairing_le _ β s hβ hv f).trans ?_
  have h : ENNReal.ofReal (pointTestEnergy (condLaw β Q η) β s f).sqrt ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr hf)
  exact mul_le_of_le_one_right' h

private theorem dual_eq_countable (hn : 0 < n) (β s : ℝ) (hβ : 0 < β)
    (Q : Finset (Site t w)) (V : Config (Site t w) n → EuclideanSpace ℂ I) (η : Config (Site t w) n)
    (hv : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η))
    {A : Set (I → LocalFun Q n)} (hA : Set.range graph ⊆ closure (graph '' A)) :
    pointDual β s Q V η = ⨆ f ∈ A, score (condLaw β Q η) β s (fun q => V (glue Q q η)) f := by
  have := isProbabilityMeasure_condLaw hn β Q η
  refine le_antisymm ?_ (iSup₂_le fun f _ => score_le_dual β s Q V η hv f)
  unfold pointDual
  rw [ite_eq_left hv]
  refine iSup₂_le fun f hf => le_trans ?_ (score_le_countable _ β s hv hA f)
  by_cases hp : 0 < pointTestEnergy (condLaw β Q η) β s f
  · rw [score, ite_eq_left hp]
    have h := Real.sqrt_pos.2 hp
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    apply mul_le_of_le_one_right'
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr hf)
  · have he := le_antisymm (le_of_not_gt hp) (energy_nonneg _ β s hβ f)
    have hpair := pairing_le _ β s hβ hv f
    rw [score, ite_eq_right hp]
    simpa only [he, Real.sqrt_zero, ENNReal.ofReal_zero, mul_zero] using hpair

private theorem measurable_fibre_norm (β : ℝ) (Q : Finset (Site t w))
    (κ : Kernel (Config (Site t w) n) (Config Q n)) [IsMarkovKernel κ]
    (hκ : ∀ η, κ η = condLaw β Q η) (V : Config (Site t w) n → EuclideanSpace ℂ I)
    (hV : Measurable V) :
    Measurable fun η => eLpNorm (fun q => V (glue Q q η)) 2 (condLaw β Q η) := by
  have hm := hV.comp (Bg.LawKernel.continuous_glue_joint Q).measurable
  have hsec (η : Config (Site t w) n) : Measurable (fun q => V (glue Q q η)) :=
    hV.comp (continuous_glue Q η).measurable
  simp_rw [← hκ, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hsec _).aestronglyMeasurable]
  exact ((hm.enorm.pow_const _).lintegral_kernel_prod_right' (κ := κ)).pow_const _

private theorem measurable_score (β s : ℝ) (Q : Finset (Site t w))
    (κ : Kernel (Config (Site t w) n) (Config Q n)) [IsMarkovKernel κ]
    (hκ : ∀ η, κ η = condLaw β Q η) (V : Config (Site t w) n → EuclideanSpace ℂ I)
    (hV : Measurable V) (f : I → LocalFun Q n) :
    Measurable fun η => score (condLaw β Q η) β s (fun q => V (glue Q q η)) f := by
  have hm := hV.comp (Bg.LawKernel.continuous_glue_joint Q).measurable
  have hp : Measurable fun p : Config (Site t w) n × Config Q n =>
      ∑ i, star (V (glue Q p.2 p.1) i) * (f i).val p.2 :=
    Finset.measurable_sum _ fun i _ =>
      (Complex.continuous_conj.measurable.comp ((PiLp.continuous_apply 2 _ i).measurable.comp
        hm)).mul ((continuous_val (f i)).measurable.comp measurable_snd)
  have h₁ : Measurable fun p : Config (Site t w) n × Config Q n =>
      ∑ i, ‖(f i).val p.2‖ ^ 2 :=
    Finset.measurable_sum _ fun i _ =>
      (((continuous_val (f i)).measurable.comp measurable_snd).norm.pow_const _)
  have h₂ : Measurable fun p : Config (Site t w) n × Config Q n =>
      ∑ i, ∑ x, ‖(f i).grad p.2 x‖ ^ 2 :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun x _ =>
      (((continuous_grad (f i) x).measurable.comp measurable_snd).norm.pow_const _)
  have he : Measurable fun η => pointTestEnergy (κ η) β s f :=
    (h₁.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.add
      (measurable_const.mul (h₂.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable)
  simp only [← hκ, score]
  exact (hp.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.norm.ennreal_ofReal
    |>.div (Real.continuous_sqrt.measurable.comp he).ennreal_ofReal
    |>.ite (measurableSet_lt measurable_const he) measurable_const

private theorem exists_fibre_kernel (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w)) :
    ∃ κ : Kernel (Config (Site t w) n) (Config Q n), IsMarkovKernel κ ∧
      ∀ η, κ η = condLaw β Q η := by
  obtain ⟨K, hK, hKe⟩ := Bg.CondLawKernel.proof n t w hn β Q
  have he : Measurable (Bg.exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  let κ : Kernel (Config (Site t w) n) (Config Q n) := ⟨K ∘ Bg.exterior Q, K.measurable.comp he⟩
  exact ⟨κ, ⟨fun η => hK.isProbabilityMeasure (Bg.exterior Q η)⟩, hKe⟩

private theorem measurable_dual (hn : 0 < n) (β s : ℝ) (hβ : 0 < β)
    (Q : Finset (Site t w)) (V : Config (Site t w) n → EuclideanSpace ℂ I) (hV : Measurable V)
    {A : Set (I → LocalFun Q n)} (hAc : A.Countable)
    (hA : Set.range graph ⊆ closure (graph '' A)) :
    Measurable (pointDual β s Q V) := by
  classical
  obtain ⟨κ, hκm, hκ⟩ := exists_fibre_kernel hn β Q
  have hm := measurable_fibre_norm β Q κ hκ V hV
  have hgood : MeasurableSet {η : Config (Site t w) n |
      MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)} := by
    simpa only [MemLp] using measurableSet_lt hm measurable_const
  have hS := Measurable.biSup A hAc (fun f _ => measurable_score β s Q κ hκ V hV f)
  let F := fun η => if MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η) then
    ⨆ f ∈ A, score (condLaw β Q η) β s (fun q => V (glue Q q η)) f else 0
  have hF : Measurable F := hS.ite hgood measurable_const
  have heq : pointDual β s Q V = F := by
    funext η
    by_cases hv : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)
    · simpa only [F, ite_eq_left hv] using dual_eq_countable hn β s hβ Q V η hv hA
    · simp [F, pointDual, hv]
  rwa [heq]

end Conditional

end SigmaModel.PointDual

namespace SigmaModel

theorem PointDual.proof : PointDual.Stmt := by
  intro n t w hn I _ β s hβ _ Q
  obtain ⟨A, hAc, hA⟩ := PointDual.exists_countable_graph (ι := Q) (I := I) (n := n)
  refine ⟨A, hAc, fun V hV => ⟨PointDual.measurable_dual hn β s hβ Q V hV hAc hA, ?_⟩⟩
  intro η
  dsimp only
  intro hv
  exact ⟨PointDual.dual_le_fibre_norm hn β s hβ Q V η hv,
    PointDual.dual_eq_countable hn β s hβ Q V η hv hA⟩

end SigmaModel
