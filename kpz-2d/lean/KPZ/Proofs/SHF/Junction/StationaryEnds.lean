module

public import KPZ.Proofs.SHF.Junction.MultiBochner
public import KPZ.Defs.Heights
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Measurability.Mass

/-!
# Corollary 3.3(ii) of the SHF paper: the random law of ends of a stationary start

`paper-shf/sections/03-junction.tex:172–175`. For a random height `φ` (the centred height
`H_{s-ς/2} - ⟨H_{s-ς/2}⟩`), a random weight `g ≥ 0` and a duration `T`, the law of ends is

`ν(ω) = β(ω)⁻¹ e^{φ(ω, x)} g(ω, y) p_T(y - x) dx dy`, `β = ∬ e^{φ(x)} g(y) p_T(y-x) dx dy`,

replaced by `δ_0` where `β ∉ (0, ∞)` (`statEnds`). It is measurable for every σ-algebra for which
`φ` and `g` are measurable (`stat_measurable_ends`), it is a probability law at every sample point
(`stat_isProbability_ends`), and its mass is `β⁻¹ ∬ e^{φ(x)} g(y) K_{s,t}(x, y) dx dy`
(`stat_mass_ends`). The bounds `e^{-M} ∫ g ≤ β ≤ e^{M} ∫ g` for `|φ| ≤ M` are
`stat_ends_univ_le`, `stat_ends_univ_ge`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type}

/-- The unnormalised law of ends `e^{φ(ω, x)} g(ω, y) p_T(y - x) dx dy` (`multiEnds`). -/
@[expose] public noncomputable def statEndsRaw (φ : Ω → Height) (g : Ω → Plane → ℝ≥0∞) (T : ℝ)
    (ω : Ω) : Measure (Plane × Plane) :=
  multiEnds (fun x => ENNReal.ofReal (Real.exp (φ ω x))) (g ω) T

/-- The normalising constant `β(ω) = ∬ e^{φ(ω, x)} g(ω, y) p_T(y - x) dx dy`. -/
@[expose] public noncomputable def statMass (φ : Ω → Height) (g : Ω → Plane → ℝ≥0∞) (T : ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  statEndsRaw φ g T ω univ

/-- The law of ends `β⁻¹ e^{φ(x)} g(y) p_T(y - x) dx dy` of the stationary start, and `δ_0` where
`β` is `0` or `∞`. -/
@[expose] public noncomputable def statEnds (φ : Ω → Height) (g : Ω → Plane → ℝ≥0∞) (T : ℝ)
    (ω : Ω) : Measure (Plane × Plane) :=
  if statMass φ g T ω ≠ 0 ∧ statMass φ g T ω ≠ ⊤ then
    (statMass φ g T ω)⁻¹ • statEndsRaw φ g T ω
  else Measure.dirac 0

/-- The density of the law of ends is jointly measurable. -/
public theorem stat_measurable_density [m : MeasurableSpace Ω] {φ : Ω → Height}
    (hφ : Measurable φ) {g : Ω → Plane → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (T : ℝ) :
    Measurable fun p : Ω × (Plane × Plane) =>
      ENNReal.ofReal (Real.exp (φ p.1 p.2.1)) * g p.1 p.2.2 *
        ENNReal.ofReal (heatKernel T (p.2.2 - p.2.1)) := by
  have he : Measurable fun p : Ω × (Plane × Plane) => φ p.1 p.2.1 :=
    continuous_eval.measurable.comp ((hφ.comp measurable_fst).prodMk measurable_snd.fst)
  have hg' : Measurable fun p : Ω × (Plane × Plane) => g p.1 p.2.2 :=
    hg.comp (measurable_fst.prodMk measurable_snd.snd)
  refine (he.exp.ennreal_ofReal.mul hg').mul (ENNReal.measurable_ofReal.comp ?_)
  have hc : Continuous fun z : Plane => heatKernel T z := by
    unfold heatKernel
    fun_prop
  exact hc.measurable.comp (measurable_snd.snd.sub measurable_snd.fst)

/-- The density at a fixed sample point is measurable. -/
public theorem stat_measurable_density_at (φ : Height) {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (T : ℝ) : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (Real.exp (φ z.1)) * g z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) := by
  refine ((φ.continuous.measurable.comp measurable_fst).exp.ennreal_ofReal.mul
    (hg.comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp ?_)
  have hc : Continuous fun z : Plane => heatKernel T z := by
    unfold heatKernel
    fun_prop
  exact hc.measurable.comp (measurable_snd.sub measurable_fst)

/-- The value of the unnormalised law of ends on a set, as a lintegral. -/
private theorem stat_endsRaw_apply {φ : Ω → Height} {g : Ω → Plane → ℝ≥0∞} {T : ℝ} (ω : Ω)
    {S : Set (Plane × Plane)} (hS : MeasurableSet S) :
    statEndsRaw φ g T ω S = ∫⁻ z, S.indicator (fun z =>
      ENNReal.ofReal (Real.exp (φ ω z.1)) * g ω z.2 *
        ENNReal.ofReal (heatKernel T (z.2 - z.1))) z := by
  rw [statEndsRaw, multiEnds, withDensity_apply _ hS, lintegral_indicator hS]

/-- `ω ↦ β(ω)` is measurable. -/
public theorem stat_measurable_mass [m : MeasurableSpace Ω] {φ : Ω → Height}
    (hφ : Measurable φ) {g : Ω → Plane → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (T : ℝ) : Measurable (statMass φ g T) := by
  have h := (stat_measurable_density hφ hg T).lintegral_prod_right'
    (ν := (volume : Measure (Plane × Plane)))
  convert h using 1
  funext ω
  rw [statMass, stat_endsRaw_apply ω MeasurableSet.univ, indicator_univ]

/-- **The law of ends is measurable** for every σ-algebra for which `φ` and `g` are. -/
public theorem stat_measurable_ends [m : MeasurableSpace Ω] {φ : Ω → Height}
    (hφ : Measurable φ) {g : Ω → Plane → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (T : ℝ) : Measurable (statEnds φ g T) := by
  classical
  have hβ := stat_measurable_mass hφ hg T
  have hset : MeasurableSet {ω | statMass φ g T ω ≠ 0 ∧ statMass φ g T ω ≠ ⊤} :=
    ((measurableSet_singleton 0).compl.preimage hβ).inter
      ((measurableSet_singleton ⊤).compl.preimage hβ)
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hraw : Measurable fun ω => statEndsRaw φ g T ω S := by
    have hd := stat_measurable_density hφ hg T
    have hi : Measurable fun p : Ω × (Plane × Plane) => S.indicator (fun z =>
        ENNReal.ofReal (Real.exp (φ p.1 z.1)) * g p.1 z.2 *
          ENNReal.ofReal (heatKernel T (z.2 - z.1))) p.2 := by
      have : (fun p : Ω × (Plane × Plane) => S.indicator (fun z =>
          ENNReal.ofReal (Real.exp (φ p.1 z.1)) * g p.1 z.2 *
            ENNReal.ofReal (heatKernel T (z.2 - z.1))) p.2) =
          (Prod.snd ⁻¹' S).indicator fun p : Ω × (Plane × Plane) =>
            ENNReal.ofReal (Real.exp (φ p.1 p.2.1)) * g p.1 p.2.2 *
              ENNReal.ofReal (heatKernel T (p.2.2 - p.2.1)) := by
        funext p
        rfl
      rw [this]
      exact hd.indicator (measurable_snd hS)
    convert hi.lintegral_prod_right' (ν := (volume : Measure (Plane × Plane))) using 1
    funext ω
    rw [stat_endsRaw_apply ω hS]
  have h₁ : Measurable fun ω => (statMass φ g T ω)⁻¹ * statEndsRaw φ g T ω S :=
    hβ.inv.mul hraw
  have h₂ : Measurable fun _ : Ω => (Measure.dirac (0 : Plane × Plane)) S := measurable_const
  convert h₁.ite hset h₂ using 1
  swap
  · exact Classical.decPred _
  funext ω
  simp only [statEnds]
  split_ifs <;> simp only [Measure.smul_apply, smul_eq_mul]

/-- The law of ends where `β ∈ (0, ∞)`. -/
public theorem stat_ends_of {φ : Ω → Height} {g : Ω → Plane → ℝ≥0∞} {T : ℝ} {ω : Ω}
    (hβ : statMass φ g T ω ≠ 0 ∧ statMass φ g T ω ≠ ⊤) :
    statEnds φ g T ω = (statMass φ g T ω)⁻¹ • statEndsRaw φ g T ω := by
  unfold statEnds
  split_ifs
  rfl

/-- The law of ends is a probability measure at every sample point. -/
public theorem stat_isProbability_ends (φ : Ω → Height) (g : Ω → Plane → ℝ≥0∞) (T : ℝ)
    (ω : Ω) : IsProbabilityMeasure (statEnds φ g T ω) := by
  unfold statEnds
  split_ifs with h
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1 h.2
  · infer_instance

/-- The law of ends as a Markov kernel, for a σ-algebra below the ambient one. -/
@[expose] public noncomputable def statKernel [MeasurableSpace Ω] (φ : Ω → Height)
    (g : Ω → Plane → ℝ≥0∞) (T : ℝ) (h : Measurable (statEnds φ g T)) :
    Kernel Ω (Plane × Plane) :=
  ⟨statEnds φ g T, h⟩

public instance stat_isMarkov [MeasurableSpace Ω] (φ : Ω → Height) (g : Ω → Plane → ℝ≥0∞)
    (T : ℝ) (h : Measurable (statEnds φ g T)) : IsMarkovKernel (statKernel φ g T h) :=
  ⟨fun ω => stat_isProbability_ends φ g T ω⟩

/-- `β` as an iterated integral, the end `y` outside. -/
public theorem stat_mass_iter {φ : Ω → Height} {g : Ω → Plane → ℝ≥0∞} (hg : ∀ ω, Measurable (g ω))
    (T : ℝ) (ω : Ω) :
    statMass φ g T ω = ∫⁻ y, g ω y * ∫⁻ x, ENNReal.ofReal (Real.exp (φ ω x)) *
      ENNReal.ofReal (heatKernel T (y - x)) := by
  have hd : Measurable fun z : Plane × Plane => ENNReal.ofReal (Real.exp (φ ω z.1)) * g ω z.2 *
      ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    stat_measurable_density_at (φ ω) (hg ω) T
  rw [statMass, stat_endsRaw_apply ω MeasurableSet.univ, indicator_univ,
    show (volume : Measure (Plane × Plane)) = volume.prod volume from rfl,
    lintegral_prod_symm' _ hd]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun x => ?_
    ring
  · refine (Measurable.ennreal_ofReal ?_).mul (ENNReal.measurable_ofReal.comp ?_)
    · exact (φ ω).continuous.measurable.exp
    · have hc : Continuous fun z : Plane => heatKernel T z := by
        unfold heatKernel
        fun_prop
      exact hc.measurable.comp (measurable_const.sub measurable_id)

/-- **Upper bound** `β ≤ e^{M} ∫ g` for `φ ≤ M`. -/
public theorem stat_ends_univ_le {φ : Ω → Height} {g : Ω → Plane → ℝ≥0∞}
    (hg : ∀ ω, Measurable (g ω)) {T : ℝ} (hT : 0 < T) {ω : Ω} {M : ℝ} (hM : ∀ x, φ ω x ≤ M) :
    statMass φ g T ω ≤ ENNReal.ofReal (Real.exp M) * ∫⁻ y, g ω y := by
  rw [stat_mass_iter hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hin : ∫⁻ x, ENNReal.ofReal (Real.exp (φ ω x)) * ENNReal.ofReal (heatKernel T (y - x))
      ≤ ENNReal.ofReal (Real.exp M) :=
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (φ ω x)) * ENNReal.ofReal (heatKernel T (y - x))
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (heatKernel T (y - x)) := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact hM x
      _ = ENNReal.ofReal (Real.exp M) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_sub_left hT,
            mul_one]
  calc g ω y * ∫⁻ x, ENNReal.ofReal (Real.exp (φ ω x)) * ENNReal.ofReal (heatKernel T (y - x))
      ≤ g ω y * ENNReal.ofReal (Real.exp M) := by gcongr
    _ = ENNReal.ofReal (Real.exp M) * g ω y := mul_comm _ _

/-- **Lower bound** `β ≥ e^{-M} ∫ g` for `φ ≥ -M`. -/
public theorem stat_ends_univ_ge {φ : Ω → Height} {g : Ω → Plane → ℝ≥0∞}
    (hg : ∀ ω, Measurable (g ω)) {T : ℝ} (hT : 0 < T) {ω : Ω} {M : ℝ} (hM : ∀ x, -M ≤ φ ω x) :
    ENNReal.ofReal (Real.exp (-M)) * ∫⁻ y, g ω y ≤ statMass φ g T ω := by
  rw [stat_mass_iter hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hin : ENNReal.ofReal (Real.exp (-M)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ ω x)) * ENNReal.ofReal (heatKernel T (y - x)) :=
    calc ENNReal.ofReal (Real.exp (-M))
        = ∫⁻ x, ENNReal.ofReal (Real.exp (-M)) * ENNReal.ofReal (heatKernel T (y - x)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_sub_left hT,
            mul_one]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ ω x)) * ENNReal.ofReal (heatKernel T (y - x)) := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact hM x
  calc ENNReal.ofReal (Real.exp (-M)) * g ω y = g ω y * ENNReal.ofReal (Real.exp (-M)) :=
        mul_comm _ _
    _ ≤ _ := by gcongr

variable [MeasurableSpace Ω] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}

/-- **The mass of the law of ends**: where `β ∈ (0, ∞)`,
`e^{G^J_{s,t}[ν]} = β⁻¹ ∬ e^{φ(x)} g(y) K^J_{s,t}(x, y) dx dy`. -/
public theorem stat_mass_ends (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {J : Set ℝ} (hJ : MeasurableSet J) {s t : ℝ}
    {φ : Ω → Height} {g : Ω → Plane → ℝ≥0∞} (hg : ∀ ω, Measurable (g ω))
    (hν : Measurable (statEnds φ g (t - s))) {ω : Ω}
    (hβ : statMass φ g (t - s) ω ≠ 0 ∧ statMass φ g (t - s) ω ≠ ⊤) :
    mass η d v ξ J s t (statKernel φ g (t - s) hν) ω =
      (statMass φ g (t - s) ω)⁻¹ * ∫⁻ z : Plane × Plane,
        ENNReal.ofReal (Real.exp (φ ω z.1)) * g ω z.2 *
          transitionKernel η d v ξ J s t z.1 z.2 ω := by
  have hinner : Measurable fun z : Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω) ∂bridge s t z.1 z.2 := by
    have h := Foundations.Measurability.measurable_inner η hd hv hl hm hJ s t (G := 1)
      measurable_const
    simp only [Pi.one_apply, one_mul] at h
    exact (h.comp (measurable_id.prodMk measurable_const) : _)
  have hdens : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (Real.exp (φ ω z.1)) * g ω z.2 *
        ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) :=
    stat_measurable_density_at (φ ω) (hg ω) (t - s)
  change (∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω) ∂bridge s t z.1 z.2
    ∂statEnds φ g (t - s) ω) = _
  rw [stat_ends_of hβ, lintegral_smul_measure, statEndsRaw, multiEnds,
    lintegral_withDensity_eq_lintegral_mul _ hdens hinner, smul_eq_mul]
  congr 1
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, transitionKernel, mul_assoc]

end KPZ.SHF
