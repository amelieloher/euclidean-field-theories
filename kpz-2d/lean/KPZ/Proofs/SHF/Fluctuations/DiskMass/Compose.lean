module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Split
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability

/-!
# Step 2 of the proof of Lemma 6.2 of the SHF paper: composition

Source: `paper-shf/sections/06-fluctuations.tex:116-122`: "Since
`K^{[0,T]}_{0,T+1}(x,y) = ∫ 𝒵_{0,T}(x,y') p_1(y-y') dy'`, we have `D_T(1) = G^{[0,T]}_{0,T+1}[ω]`
... composition at the times `1/2` and `T` gives the identity."

* `transitionKernel_congr_ae`: sets of times that agree almost everywhere on `[s,t]` give the
  same kernel.
* `mass_extend`: the window extension `M^{[0,T]}_{0,T}[𝒰_q p_T] = M^{[0,T]}_{0,T+1}[𝒰_q p_{T+1}]`.
* `mass_compose`: if the noise is on during all of `[s,r]`, then almost surely
  `M^I_{s,t}[f(x) p_{t-s}(y-x)] = ∫ f(x) ∫ Π^{[s,r]}_{s,r}(x,z) ∫ Π^I_{r,t}(z,y) dy dz dx`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- Sets of times that agree almost everywhere on `[s, t]` give the same kernel. -/
theorem transitionKernel_congr_ae (hd : 0 < d) (hv : 0 ≤ v) {I I' : Set ℝ}
    (hI : MeasurableSet I) (hI' : MeasurableSet I') {s t : ℝ}
    (hae : I ∩ Icc s t =ᵐ[volume] I' ∩ Icc s t) (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω = transitionKernel η d v ξ I' s t x y ω := by
  have hf : ∀ J : Set ℝ, volume (J ∩ Icc s t) < ⊤ := fun J =>
    (measure_mono inter_subset_right).trans_lt (by simp)
  unfold transitionKernel
  congr 1
  refine lintegral_congr fun X => ?_
  rw [Foundations.Additivity.weight_eq_of_ae η hd hv ENNReal.zero_lt_top
    (hI.inter measurableSet_Icc) (hI'.inter measurableSet_Icc) (hf I) (hf I') hae X ω]

/-- **The window extension**: `M^{[0,T]}_{0,T}[𝒰_q p_T] = M^{[0,T]}_{0,T+1}[𝒰_q p_{T+1}]`. -/
theorem mass_extend (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ} (hT : 0 < T)
    (q : ℝ) (ω : Ω) :
    mass η d v ξ (Icc 0 T) 0 T (ProbabilityTheory.Kernel.const Ω (diskLaw q T)) ω =
      mass η d v ξ (Icc 0 T) 0 (T + 1) (ProbabilityTheory.Kernel.const Ω (diskLaw q (T + 1)))
        ω := by
  have hg : Measurable fun z : Plane × Plane => ENNReal.ofReal (uniformDisk q z.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_uniformDisk q).comp measurable_fst)
  have e1 : diskLaw q T = (volume : Measure (Plane × Plane)).withDensity fun z =>
      ENNReal.ofReal (uniformDisk q z.1) * ENNReal.ofReal (heatKernel (T - 0) (z.2 - z.1)) := by
    rw [diskLaw, sub_zero]
  have e2 : diskLaw q (T + 1) = (volume : Measure (Plane × Plane)).withDensity fun z =>
      ENNReal.ofReal (uniformDisk q z.1) *
        ENNReal.ofReal (heatKernel (T + 1 - 0) (z.2 - z.1)) := by
    rw [diskLaw, sub_zero]
  rw [e1, e2, mass_withDensity η hξ hd hv measurableSet_Icc 0 T hg ω,
    mass_withDensity η hξ hd hv measurableSet_Icc 0 (T + 1) hg ω]
  have hK : ∀ t, 0 < t → Measurable fun z : Plane × Plane =>
      transitionKernel η d v ξ (Icc 0 T) 0 t z.1 z.2 ω := fun t ht =>
    measurable_transitionKernel η hξ hd hv measurableSet_Icc ht ω
  have hm : ∀ t, 0 < t → Measurable fun z : Plane × Plane => ENNReal.ofReal (uniformDisk q z.1) *
      transitionKernel η d v ξ (Icc 0 T) 0 t z.1 z.2 ω := fun t ht => hg.mul (hK t ht)
  rw [Measure.volume_eq_prod, lintegral_prod _ (hm T hT).aemeasurable,
    lintegral_prod _ (hm (T + 1) (by linarith)).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : ∀ t, 0 < t → Measurable fun y : Plane =>
      transitionKernel η d v ξ (Icc 0 T) 0 t x y ω := fun t ht =>
    (hK t ht).comp (f := fun y : Plane => (x, y)) (measurable_const.prodMk measurable_id)
  change ∫⁻ y, ENNReal.ofReal (uniformDisk q x) *
      transitionKernel η d v ξ (Icc 0 T) 0 T x y ω = ∫⁻ y, ENNReal.ofReal (uniformDisk q x) *
      transitionKernel η d v ξ (Icc 0 T) 0 (T + 1) x y ω
  rw [lintegral_const_mul _ (hx T hT), lintegral_const_mul _ (hx (T + 1) (by linarith)),
    lintegral_transitionKernel_split_right η hd hv ENNReal.zero_lt_top hξ.measurable_uncurry
      measurableSet_Icc hT (by linarith : T < T + 1) subset_rfl x ω (hx T hT)]

/-- The right side of `mass_compose` is measurable in the sample point. -/
theorem measurable_compose_inner (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {I : Set ℝ} (hI : MeasurableSet I) {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    Measurable fun p : (Plane × Plane) × Ω => ∫⁻ z, transitionKernel η d v ξ I s r p.1.1 z p.2 *
      transitionKernel η d v ξ I r t z p.1.2 p.2 := by
  have h1 := measurable_transitionKernel_uncurry η hξ hd hv hI hsr
  have h2 := measurable_transitionKernel_uncurry η hξ hd hv hI hrt
  refine Measurable.lintegral_prod_right' (f := fun q : ((Plane × Plane) × Ω) × Plane =>
    transitionKernel η d v ξ I s r q.1.1.1 q.2 q.1.2 *
      transitionKernel η d v ξ I r t q.2 q.1.1.2 q.1.2) ?_
  refine Measurable.mul ?_ ?_
  · exact h1.comp (f := fun q : ((Plane × Plane) × Ω) × Plane => ((q.1.1.1, q.2), q.1.2))
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  · exact h2.comp (f := fun q : ((Plane × Plane) × Ω) × Plane => ((q.2, q.1.1.2), q.1.2))
      ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))

/-- Chapman–Kolmogorov, almost surely for almost every pair of ends. -/
theorem ae_ae_chapmanKolmogorov (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {I : Set ℝ} (hI : MeasurableSet I) {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    ∀ᵐ ω ∂P, ∀ᵐ w ∂(volume : Measure (Plane × Plane)),
      transitionKernel η d v ξ I s t w.1 w.2 ω =
        ∫⁻ z, transitionKernel η d v ξ I s r w.1 z ω * transitionKernel η d v ξ I r t z w.2 ω := by
  have hst : s < t := hsr.trans hrt
  have hmeas : MeasurableSet {p : (Plane × Plane) × Ω |
      transitionKernel η d v ξ I s t p.1.1 p.1.2 p.2 =
        ∫⁻ z, transitionKernel η d v ξ I s r p.1.1 z p.2 *
          transitionKernel η d v ξ I r t z p.1.2 p.2} :=
    measurableSet_eq_fun (measurable_transitionKernel_uncurry η hξ hd hv hI hst)
      (measurable_compose_inner η hξ hd hv hI hsr hrt)
  have h : ∀ᵐ w ∂(volume : Measure (Plane × Plane)), ∀ᵐ ω ∂P,
      transitionKernel η d v ξ I s t w.1 w.2 ω =
        ∫⁻ z, transitionKernel η d v ξ I s r w.1 z ω *
          transitionKernel η d v ξ I r t z w.2 ω :=
    Filter.Eventually.of_forall fun w =>
      Foundations.chapmanKolmogorov η d v ⊤ hd hv le_top Ω P ξ hξ I hI s r t hsr hrt w.1 w.2
  exact (Measure.ae_ae_comm hmeas).1 h

/-- **Composition at an intermediate time.** If the noise is on during all of `[s, r]`, then
almost surely `M^I_{s,t}[f(x) p_{t-s}(y-x)] = ∫ f(x) ∫ Π^{[s,r]}_{s,r}(x,z) ∫ Π^I_{r,t}(z,y)`. -/
theorem mass_compose (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {I : Set ℝ}
    (hI : MeasurableSet I) {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (hIs : I ∩ Icc s r =ᵐ[volume] Icc s r ∩ Icc s r) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, mass η d v ξ I s t (ProbabilityTheory.Kernel.const Ω
        ((volume : Measure (Plane × Plane)).withDensity
          fun w => f w.1 * ENNReal.ofReal (heatKernel (t - s) (w.2 - w.1)))) ω =
      ∫⁻ x, f x * ∫⁻ z, transitionKernel η d v ξ (Icc s r) s r x z ω *
        ∫⁻ y, transitionKernel η d v ξ I r t z y ω := by
  have hst : s < t := hsr.trans hrt
  filter_upwards [ae_ae_chapmanKolmogorov η hξ hd hv hI hsr hrt] with ω hω
  have hg : Measurable fun w : Plane × Plane => f w.1 := hf.comp measurable_fst
  rw [mass_withDensity η hξ hd hv hI s t hg ω]
  have hcongr : (fun w : Plane × Plane => f w.1 * transitionKernel η d v ξ I s t w.1 w.2 ω) =ᵐ[volume]
      fun w => f w.1 * ∫⁻ z, transitionKernel η d v ξ I s r w.1 z ω *
        transitionKernel η d v ξ I r t z w.2 ω :=
    hω.mono fun w hw => by simp only; rw [hw]
  rw [lintegral_congr_ae hcongr]
  have hin := measurable_compose_inner η hξ hd hv hI hsr hrt
  have hin' : Measurable fun w : Plane × Plane => ∫⁻ z, transitionKernel η d v ξ I s r w.1 z ω *
      transitionKernel η d v ξ I r t z w.2 ω :=
    hin.comp (f := fun w : Plane × Plane => (w, ω)) (measurable_id.prodMk measurable_const)
  have hgin : Measurable fun w : Plane × Plane => f w.1 * ∫⁻ z,
      transitionKernel η d v ξ I s r w.1 z ω * transitionKernel η d v ξ I r t z w.2 ω :=
    hg.mul hin'
  rw [Measure.volume_eq_prod, lintegral_prod _ hgin.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h1 := measurable_transitionKernel_uncurry η hξ hd hv hI hsr
  have h2 := measurable_transitionKernel_uncurry η hξ hd hv hI hrt
  have hA : Measurable fun z : Plane => transitionKernel η d v ξ I s r x z ω :=
    h1.comp (f := fun z : Plane => ((x, z), ω))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hB : Measurable (Function.uncurry fun (y z : Plane) =>
      transitionKernel η d v ξ I s r x z ω * transitionKernel η d v ξ I r t z y ω) := by
    refine (hA.comp measurable_snd).mul ?_
    exact h2.comp (f := fun q : Plane × Plane => ((q.2, q.1), ω))
      ((measurable_snd.prodMk measurable_fst).prodMk measurable_const)
  have hB' : Measurable fun y : Plane =>
      ∫⁻ z, transitionKernel η d v ξ I s r x z ω * transitionKernel η d v ξ I r t z y ω :=
    hB.lintegral_prod_right'
  change ∫⁻ y, f x * ∫⁻ z, transitionKernel η d v ξ I s r x z ω *
      transitionKernel η d v ξ I r t z y ω ∂volume ∂volume = _
  rw [lintegral_const_mul _ hB', lintegral_lintegral_swap hB.aemeasurable]
  congr 1
  refine lintegral_congr fun z => ?_
  have hC : Measurable fun y : Plane => transitionKernel η d v ξ I r t z y ω :=
    h2.comp (f := fun y : Plane => ((z, y), ω))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  rw [lintegral_const_mul _ hC,
    transitionKernel_congr_ae η hd hv hI measurableSet_Icc hIs x z ω]

end KPZ.SHF.DiskMassProof
