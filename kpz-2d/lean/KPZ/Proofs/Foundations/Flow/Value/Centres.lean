module

public import KPZ.Statements.Foundations.Value
public import KPZ.Statements.Foundations.Interpolation
public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Value.Log
import KPZ.Proofs.Foundations.Flow.Value.Path
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# The value at several centres

Interpolate the path masses before normalizing, as in
the proof of Lemma 5.2. Logarithms give the diagonal correction
to the second derivative of the test.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem flow_initial (h : Height) (ω : Ω) : flow η d v ξ 0 0 h ω = h := by
  have he : evolve η d v ξ 0 0 h ω = (h : Plane → ℝ) := by
    funext y
    simp [evolve]
  rw [flow, he]
  exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))

private theorem centresSubstitution (hMass : FlowMass.Stmt) (hFlow : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {k : ℕ} (x : Fin k → Plane) {S t : ℝ} (ht : 0 < t) (htS : t < S)
    {h : Height} (hh : IsPeriodic l h) :
    let μ := fun a => Value.endpointBridge S h (x a)
    let e := fun a ω => Real.exp (valueAlong η d v ξ S t h (x a) ω)
    let m := fun a ω => maximiser (S - t) (flow η d v ξ 0 t h ω) (x a)
    ∀ᵐ ω ∂P,
      (∀ a, massAt η d v ξ t (μ a) ω = e a ω) ∧
      (∀ a b, pairAt η d v ξ t (μ a) (μ b) ω =
        e a ω * e b ω * pairing η d v l (m a ω) (m b ω)) := by
  dsimp only
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hc : Measurable (torusPotential η d v l) :=
    (moments_continuous_periodized_pairPotential η hd hl).measurable
  have hmap := ae_all_iff.mpr (fun a : Fin k =>
    Value.weightedEndpoint (η := η) hMass hd hv hdl hlt hξ ht htS hh (x a))
  filter_upwards [hmap, (hFlow η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1]
    with ω hω hper
  have hprob (a : Fin k) := Value.periodicMaximiser_probability (sub_pos.mpr htS) hl hlt
    (hper h hh).1 (x a)
  have hW := Value.measurable_valueWeight (η := η) hd hv hl hξ.toIsWhiteNoise t ω
  have hWp (X : Path) : 0 ≤ weight η d v ξ (Icc 0 t) X ω := (Real.exp_pos _).le
  constructor
  · intro a
    let := hprob a
    have hInt := Value.endpointIntegral hW hWp (Real.exp_pos _).le (hω a)
      (f := fun _ => 1) measurable_const
    rw [massAt]
    simpa only [one_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] using hInt
  · intro a b
    let := hprob b
    exact Value.endpointPair hW hWp (Real.exp_pos _).le (Real.exp_pos _).le
      (hω a) (hω b) hc

private theorem restrict_Icc_eq_Ioc (T : ℝ) :
    volume.restrict (Icc 0 T) = volume.restrict (Ioc 0 T) := by
  apply Measure.restrict_congr_set
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff]
  filter_upwards [hzero] with x hx
  simp only [mem_Icc, mem_Ioc]
  exact propext (and_congr_left' (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hx))))

/-- Jointly measurable extension of the flow with the initial time fixed at zero. -/
public theorem measurable_valueFlow (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) :
    Measurable (fun p : (ℝ × Height) × Ω => flow η d v ξ 0 (max 0 p.1.1) p.1.2 p.2) := by
  have hj := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2
  let f (p : (ℝ × Height) × Ω) : (Ici (0 : ℝ) × Height) × Ω :=
    ((⟨max 0 p.1.1, le_max_left _ _⟩, p.1.2), p.2)
  have ht : Measurable (fun p : (ℝ × Height) × Ω => max 0 p.1.1) :=
    measurable_const.max measurable_fst.fst
  have ht' : Measurable (fun p : (ℝ × Height) × Ω =>
      (⟨max 0 p.1.1, le_max_left _ _⟩ : Ici (0 : ℝ))) := ht.subtype_mk
  exact hj.comp (show Measurable f from
    (ht'.prodMk measurable_fst.snd).prodMk measurable_snd)

public theorem measurable_valueAt (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) (S : ℝ) (x : Plane) :
    Measurable (fun p : (ℝ × Height) × Ω =>
      valueAlong η d v ξ S (max 0 p.1.1) p.1.2 x p.2) := by
  have ht : Measurable (fun p : (ℝ × Height) × Ω => S - max 0 p.1.1) :=
    measurable_const.sub (measurable_const.max measurable_fst.fst)
  have hm := maximiserMeasurable.1
  have h1 : Measurable (fun p : (ℝ × Height) × Ω =>
      ((S - max 0 p.1.1, flow η d v ξ 0 (max 0 p.1.1) p.1.2 p.2), x)) :=
    (ht.prodMk (measurable_valueFlow (η := η) hd hv hdl hξ)).prodMk measurable_const
  have h2 : Measurable (fun p : (ℝ × Height) × Ω => ((S, p.1.2), x)) := by fun_prop
  exact (hm.comp h1).sub (hm.comp h2)

public theorem measurable_energyAt (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) (S : ℝ) (x y : Plane) :
    Measurable (fun p : (ℝ × Height) × Ω =>
      pairing η d v l (maximiser (S - max 0 p.1.1) (flow η d v ξ 0 (max 0 p.1.1) p.1.2 p.2) x)
        (maximiser (S - max 0 p.1.1) (flow η d v ξ 0 (max 0 p.1.1) p.1.2 p.2) y)) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have ht : Measurable (fun p : (ℝ × Height) × Ω => S - max 0 p.1.1) :=
    measurable_const.sub (measurable_const.max measurable_fst.fst)
  have hf : Measurable (fun p : (ℝ × Height) × Ω =>
      ((S - max 0 p.1.1, flow η d v ξ 0 (max 0 p.1.1) p.1.2 p.2), (x, y))) :=
    (ht.prodMk (measurable_valueFlow (η := η) hd hv hdl hξ)).prodMk measurable_const
  have hm : Measurable (fun p : (ℝ × Height) × (Plane × Plane) =>
      pairing η d v l (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2)) :=
    maximiserMeasurable.2.2.1 η d v l hd hl
  let z (p : (ℝ × Height) × Ω) : (ℝ × Height) × (Plane × Plane) :=
    ((S - max 0 p.1.1, flow η d v ξ 0 (max 0 p.1.1) p.1.2 p.2), (x, y))
  exact hm.comp (f := z) hf

private theorem measurable_valuePathMass (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) (μ : Measure Path) [SFinite μ] :
    Measurable (fun p : ℝ × Ω => massAt η d v ξ p.1 μ p.2) := by
  have hj := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  have hf : Measurable (fun p : (ℝ × Ω) × Path => ((p.1.1, p.2), p.1.2)) := by fun_prop
  exact ((hj.comp hf).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem measurable_pairIntegral {A : Type*} [MeasurableSpace A]
    {W : A × Path → ℝ} (hW : Measurable W) {Z : A × Path → Plane} (hZ : Measurable Z)
    {c : Plane → ℝ} (hc : Measurable c) (μ μ' : Measure Path) [SFinite μ] [SFinite μ'] :
    Measurable (fun a => ∫ X, ∫ X', c (Z (a, X) - Z (a, X')) *
      (W (a, X) * W (a, X')) ∂μ' ∂μ) := by
  let L : (A × Path) × Path → A × Path := Prod.fst
  let R (p : (A × Path) × Path) : A × Path := (p.1.1, p.2)
  have hL : Measurable L := measurable_fst
  have hR : Measurable R := measurable_fst.fst.prodMk measurable_snd
  have hf : Measurable (fun p : (A × Path) × Path =>
      c (Z (L p) - Z (R p)) * (W (L p) * W (R p))) :=
    (hc.comp ((hZ.comp hL).sub (hZ.comp hR))).mul ((hW.comp hL).mul (hW.comp hR))
  exact ((hf.stronglyMeasurable.integral_prod_right' (ν := μ')).integral_prod_right'
    (ν := μ)).measurable

private theorem measurable_valuePathPair (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P)
    (μ μ' : Measure Path) [SFinite μ] [SFinite μ'] :
    Measurable (fun p : ℝ × Ω => pairAt η d v ξ p.1 μ μ' p.2) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let rearrange (p : (ℝ × Ω) × Path) : (ℝ × Path) × Ω := ((p.1.1, p.2), p.1.2)
  have hf : Measurable rearrange :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hw₀ := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  have hw := hw₀.comp hf
  have he' : Measurable (fun p : Path × ℝ => p.1 p.2) := continuous_eval.measurable
  have he : Measurable (fun p : (ℝ × Ω) × Path => p.2 p.1.1) :=
    he'.comp (measurable_snd.prodMk measurable_fst.fst)
  have hc : Measurable (torusPotential η d v l) :=
    (moments_continuous_periodized_pairPotential η hd hl).measurable
  simpa only [pairAt, rearrange, Function.comp_apply] using measurable_pairIntegral hw he hc μ μ'

private theorem centres_second_order {k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG : ContDiff ℝ 3 G) (Y : Fin k → ℝ) (Q : Fin k → Fin k → ℝ) :
    (∑ a, ∑ b, iteratedFDeriv ℝ 2 (G ∘ Value.logMass) (fun a => Real.exp (Y a))
      ![Pi.single a 1, Pi.single b 1] * (Real.exp (Y a) * Real.exp (Y b) * Q a b)) =
    (∑ a, ∑ b, iteratedFDeriv ℝ 2 G Y ![Pi.single a 1, Pi.single b 1] * Q a b) -
      ∑ a, fderiv ℝ G Y (Pi.single a 1) * Q a a := by
  classical
  have he : Value.logMass (fun a => Real.exp (Y a)) = Y := by
    funext a
    exact Real.log_exp _
  have hid (a b : Fin k) :
      iteratedFDeriv ℝ 2 (G ∘ Value.logMass) (fun a => Real.exp (Y a))
        ![Pi.single a 1, Pi.single b 1] * (Real.exp (Y a) * Real.exp (Y b) * Q a b) =
      iteratedFDeriv ℝ 2 G Y ![Pi.single a 1, Pi.single b 1] * Q a b -
        if a = b then fderiv ℝ G Y (Pi.single a 1) * Q a a else 0 := by
    rw [Value.iteratedFDeriv_two_logMass_comp hG (fun a => Real.exp_pos (Y a)), he]
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left (by rfl), ite_eq_left (by rfl)]
      field_simp [Real.exp_ne_zero]
    · rw [ite_eq_right hab, ite_eq_right hab, sub_zero, sub_zero]
      field_simp [Real.exp_ne_zero]
  simp_rw [hid, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp

private theorem centresSubstitution_time (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    {k : ℕ} (x : Fin k → Plane) (S T : ℝ) (h : Height) (μ : Fin k → Measure Path)
    (hμ : ∀ a, IsProbabilityMeasure (μ a))
    (hsubst : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂P,
      (fun a => massAt η d v ξ t (μ a) ω) =
        (fun a => Real.exp (valueAlong η d v ξ S t h (x a) ω)) ∧
      ∀ a b, pairAt η d v ξ t (μ a) (μ b) ω =
        Real.exp (valueAlong η d v ξ S t h (x a) ω) *
        Real.exp (valueAlong η d v ξ S t h (x b) ω) *
        pairing η d v l (maximiser (S - t) (flow η d v ξ 0 t h ω) (x a))
          (maximiser (S - t) (flow η d v ξ 0 t h ω) (x b))) :
    ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Icc 0 T)).prod P),
      (fun a => massAt η d v ξ p.1 (μ a) p.2) =
        (fun a => Real.exp (valueAlong η d v ξ S p.1 h (x a) p.2)) ∧
      ∀ a b, pairAt η d v ξ p.1 (μ a) (μ b) p.2 =
        Real.exp (valueAlong η d v ξ S p.1 h (x a) p.2) *
        Real.exp (valueAlong η d v ξ S p.1 h (x b) p.2) *
        pairing η d v l (maximiser (S - p.1) (flow η d v ξ 0 p.1 h p.2) (x a))
          (maximiser (S - p.1) (flow η d v ξ 0 p.1 h p.2) (x b)) := by
  let Y (t : ℝ) (ω : Ω) (a : Fin k) := valueAlong η d v ξ S t h (x a) ω
  let m (t : ℝ) (ω : Ω) (a : Fin k) := maximiser (S - t) (flow η d v ξ 0 t h ω) (x a)
  let Q (t : ℝ) (ω : Ω) (a b : Fin k) := pairing η d v l (m t ω a) (m t ω b)
  let M (t : ℝ) (ω : Ω) (a : Fin k) := massAt η d v ξ t (μ a) ω
  let R (t : ℝ) (ω : Ω) (a b : Fin k) := pairAt η d v ξ t (μ a) (μ b) ω
  let (a : Fin k) : IsProbabilityMeasure (μ a) := hμ a
  rw [restrict_Icc_eq_Ioc]
  let tg (p : ℝ × Ω) : (ℝ × Height) × Ω := ((p.1, h), p.2)
  have htg : Measurable tg :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  let Y' (p : ℝ × Ω) a := Y (max 0 p.1) p.2 a
  let Q' (p : ℝ × Ω) a b := Q (max 0 p.1) p.2 a b
  have hY' (a : Fin k) : Measurable (fun p => Y' p a) := by
    exact (measurable_valueAt (η := η) hd hv hdl hξ S (x a)).comp (f := tg) htg
  have hQ' (a b : Fin k) : Measurable (fun p => Q' p a b) := by
    exact (measurable_energyAt (η := η) hd hv hdl hξ S (x a) (x b)).comp (f := tg) htg
  have hM (a) : Measurable (fun p : ℝ × Ω => M p.1 p.2 a) :=
    measurable_valuePathMass (η := η) hd hv hdl hξ (μ a)
  have hR (a b) : Measurable (fun p : ℝ × Ω => R p.1 p.2 a b) :=
    measurable_valuePathPair (η := η) hd hv hdl hξ (μ a) (μ b)
  have hme : MeasurableSet {p : ℝ × Ω | (∀ a, M p.1 p.2 a = Real.exp (Y' p a)) ∧
      ∀ a b, R p.1 p.2 a b = Real.exp (Y' p a) * Real.exp (Y' p b) * Q' p a b} := by
    apply MeasurableSet.inter
    · change MeasurableSet {p : ℝ × Ω | ∀ a, M p.1 p.2 a = Real.exp (Y' p a)}
      rw [show {p : ℝ × Ω | ∀ a, M p.1 p.2 a = Real.exp (Y' p a)} =
          ⋂ a, {p | M p.1 p.2 a = Real.exp (Y' p a)} by ext; simp]
      exact MeasurableSet.iInter fun a => measurableSet_eq_fun (hM a) (hY' a).exp
    · change MeasurableSet {p : ℝ × Ω | ∀ a b, R p.1 p.2 a b = Real.exp (Y' p a) *
        Real.exp (Y' p b) * Q' p a b}
      rw [show {p : ℝ × Ω | ∀ a b, R p.1 p.2 a b = Real.exp (Y' p a) *
            Real.exp (Y' p b) * Q' p a b} = ⋂ a, ⋂ b, {p | R p.1 p.2 a b =
              Real.exp (Y' p a) * Real.exp (Y' p b) * Q' p a b} by ext; simp]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        measurableSet_eq_fun (hR a b) (((hY' a).exp.mul (hY' b).exp).mul (hQ' a b))
  have htAE : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∈ Ioc 0 T :=
    ae_restrict_mem measurableSet_Ioc
  have hAE := (Measure.ae_prod_iff_ae_ae hme).mpr (by
    filter_upwards [htAE] with t ht
    filter_upwards [hsubst t ht] with ω hω
    constructor
    · intro a
      simp only [Y', max_eq_right ht.1.le]
      exact congrFun hω.1 a
    · intro a b
      simp only [Y', Q', max_eq_right ht.1.le]
      exact hω.2 a b)
  have hpAE : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Ioc 0 T)).prod P), p.1 ∈ Ioc 0 T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
      (htAE.mono fun _ ht => ae_of_all _ fun _ => ht)
  filter_upwards [hAE, hpAE] with p hp ht
  exact ⟨funext fun a => by simpa only [Y', max_eq_right ht.1.le] using hp.1 a,
    fun a b => by simpa only [Y', Q', max_eq_right ht.1.le] using hp.2 a b⟩

/-- The several-centre drift is obtained by applying interpolation without path tests. -/
public theorem valueDriftCentres_of (h1 : Interpolation.Stmt) (h2 : FlowMass.Stmt)
    (h3 : FlowBasic.Stmt) : ValueDriftCentres.Stmt := by
  classical
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ h hh k x S T hT hTS G hG hGrowth
  let Y (t : ℝ) (ω : Ω) (a : Fin k) := valueAlong η d v ξ S t h (x a) ω
  let m (t : ℝ) (ω : Ω) (a : Fin k) := maximiser (S - t) (flow η d v ξ 0 t h ω) (x a)
  let Q (t : ℝ) (ω : Ω) (a b : Fin k) := pairing η d v l (m t ω a) (m t ω b)
  let D (t : ℝ) (ω : Ω) := ((∑ a, ∑ b,
    iteratedFDeriv ℝ 2 G (Y t ω) ![Pi.single a 1, Pi.single b 1] * Q t ω a b) -
      ∑ a, fderiv ℝ G (Y t ω) (Pi.single a 1) * Q t ω a a) / 2
  change Integrable (fun ω => G (Y T ω)) P ∧
    Integrable (fun p : ℝ × Ω => D p.1 p.2) ((volume.restrict (Icc 0 T)).prod P) ∧
    ∫ ω, G (Y T ω) ∂P = G 0 + ∫ t in (0 : ℝ)..T, ∫ ω, D t ω ∂P
  rcases hT.eq_or_lt with hT0 | hT'
  · subst T
    have hz (ω : Ω) : Y 0 ω = 0 := by
      funext a
      simp only [Y, valueAlong, flow_initial, sub_zero, sub_self, Pi.zero_apply]
    simp only [hz, integrable_const, Icc_self, Measure.restrict_singleton, measure_singleton,
      zero_smul, Measure.zero_prod, integrable_zero_measure, intervalIntegral.integral_same,
      add_zero, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, and_self]
  let μ (a : Fin k) := Value.endpointBridge S h (x a)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let hμ (a : Fin k) : IsProbabilityMeasure (μ a) :=
    Value.endpointBridge_probability (hT.trans_lt hTS) hl hlt hh (x a)
  let Φ := G ∘ Value.logMass
  obtain ⟨hcΦ, hbΦ⟩ := Value.logMass_comp k hG hGrowth
  let Λ : Measure (Fin 0 → Path) := Measure.dirac (fun i => Fin.elim0 i)
  have hI := h1 η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise k 0 μ hμ Λ T hT
    (fun _ _ => 1) (fun _ _ => 0) measurable_const measurable_const
    ⟨1, fun _ _ _ => by norm_num⟩ (fun _ _ _ => by simp)
    Φ hcΦ hbΦ (fun _ => 0)
  let M (t : ℝ) (ω : Ω) (a : Fin k) := massAt η d v ξ t (μ a) ω
  let R (t : ℝ) (ω : Ω) (a b : Fin k) := pairAt η d v ξ t (μ a) (μ b) ω
  let DI (t : ℝ) (ω : Ω) := (∑ a, ∑ b,
    iteratedFDeriv ℝ 2 Φ (M t ω) ![Pi.single a 1, Pi.single b 1] * R t ω a b) / 2
  have hΦ1 : Φ 1 = G 0 := by
    change G (Value.logMass 1) = G 0
    exact congrArg G (funext fun _ => Real.log_one)
  have hsI :
      Integrable (fun ω => Φ (M T ω)) P ∧
      Integrable (fun p : ℝ × Ω => DI p.1 p.2) ((volume.restrict (Icc 0 T)).prod P) ∧
      ∫ ω, Φ (M T ω) ∂P = G 0 + ∫ t in (0 : ℝ)..T, ∫ ω, DI t ω ∂P := by
    simpa [killing, testAt, crossAt, Λ, M, R, DI, hΦ1] using hI
  have hsubst (t : ℝ) (ht : t ∈ Ioc 0 T) : ∀ᵐ ω ∂P,
      M t ω = (fun a => Real.exp (Y t ω a)) ∧
      (∀ a b, R t ω a b = Real.exp (Y t ω a) * Real.exp (Y t ω b) * Q t ω a b) := by
    filter_upwards [centresSubstitution (η := η) h2 h3 hd hv hdl hlt hξ x ht.1
      (ht.2.trans_lt hTS) hh] with ω hω
    exact ⟨funext hω.1, hω.2⟩
  have hEnd : (fun ω => Φ (M T ω)) =ᵐ[P] fun ω => G (Y T ω) := by
    filter_upwards [hsubst T ⟨hT', le_rfl⟩] with ω hω
    rw [hω.1]
    change G (Value.logMass _) = G _
    exact congrArg G (funext fun _ => Real.log_exp _)
  have hD (t : ℝ) (ω : Ω) (hm : M t ω = (fun a => Real.exp (Y t ω a)))
      (hr : ∀ a b, R t ω a b = Real.exp (Y t ω a) * Real.exp (Y t ω b) * Q t ω a b) :
      DI t ω = D t ω := by
    dsimp only [DI, D, Φ]
    rw [hm]
    simp_rw [hr]
    rw [centres_second_order hG]
  have hDEq : (fun p : ℝ × Ω => DI p.1 p.2) =ᵐ[(volume.restrict (Icc 0 T)).prod P]
      (fun p => D p.1 p.2) := by
    filter_upwards [centresSubstitution_time (η := η) hd hv hdl hξ.toIsWhiteNoise
      x S T h μ hμ hsubst] with p hp
    exact hD p.1 p.2 hp.1 hp.2
  refine ⟨hsI.1.congr hEnd, hsI.2.1.congr hDEq, ?_⟩
  rw [← integral_congr_ae hEnd, hsI.2.2]
  congr 1
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    integral_congr_ae ((hsubst t ht).mono fun ω hω => hD t ω hω.1 hω.2)

end KPZ.Foundations
