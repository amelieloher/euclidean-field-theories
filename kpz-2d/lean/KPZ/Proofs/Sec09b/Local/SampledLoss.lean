module

public import KPZ.Proofs.Sec09b.Local.Events
import KPZ.Proofs.Sec09b.Local.Density
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The lost fraction of path mass and its posterior estimate in
Step 3 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v a b : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The unnormalized bridge integral with a path test under the prior. -/
@[expose] public noncomputable def priorTestMass (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (ν : Ω → Measure (Plane × Plane))
    (E : Set (Ω × Path)) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, (∫⁻ X, E.indicator (fun _ => (1 : ℝ≥0∞)) (ω, X) *
      ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
        ∂bridge a b z.1 z.2) ∂ν ω

/-- The unnormalized mass with all paths allowed. -/
@[expose] public noncomputable def totalPriorMass (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (ν : Ω → Measure (Plane × Plane))
    (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂ν ω

omit [IsProbabilityMeasure P] in
/-- Measurability of the endpoint mass integrated against a fixed
sample-point bridge law. -/
public theorem measurable_endpoint_mass (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω) :
    Measurable fun z : Plane × Plane => twoEndedMass η d v ξ a b z.1 z.2 ω := by
  let W (X : Path) := ENNReal.ofReal
    (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
  have hw := Foundations.Measurability.measurable_factor η hd hv (by simp : 0 < (⊤ : ℝ≥0∞))
    hξ.measurable_uncurry (I := Icc (a + 1) (b - 1)) measurableSet_Icc a b
    (G := 1) measurable_const
  have hm : Measurable W := by
    simpa only [W, Function.comp_def, id_eq, Pi.one_apply, one_mul] using
      hw.comp (measurable_id.prodMk (measurable_const (a := ω)))
  have he (z : Plane × Plane) : twoEndedMass η d v ξ a b z.1 z.2 ω =
      ∫⁻ X, W X ∂bridge a b z.1 z.2 := twoEndedMass_eq η d v ξ a b z.1 z.2 ω
  simp_rw [he, ← Foundations.Measurability.bridgeKernel_apply]
  exact hm.lintegral_kernel

omit [IsProbabilityMeasure P] in
public theorem measurable_confined_mass (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω) (o : Plane) (R : ℝ) :
    Measurable fun z : Plane × Plane =>
      restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac z))
        (Metric.closedBall o R) ω := by
  let W (X : Path) := ENNReal.ofReal
    (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
  have hw := Foundations.Measurability.measurable_factor η hd hv (by simp : 0 < (⊤ : ℝ≥0∞))
    hξ.measurable_uncurry (I := Icc (a + 1) (b - 1)) measurableSet_Icc a b
    (G := 1) measurable_const
  have hm : Measurable W := by
    simpa only [W, Function.comp_def, id_eq, Pi.one_apply, one_mul] using
      hw.comp (measurable_id.prodMk (measurable_const (a := ω)))
  have he (z : Plane × Plane) :
      restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac z))
          (Metric.closedBall o R) ω =
        ∫⁻ X, (stayInDisk a b R o).indicator W X ∂bridge a b z.1 z.2 := by
    rw [restrictedMass, Kernel.const_apply, lintegral_dirac]
    rfl
  simp_rw [he, ← Foundations.Measurability.bridgeKernel_apply]
  exact (hm.indicator (measurable_stayInDisk _ _ _ _)).lintegral_kernel

omit [IsProbabilityMeasure P] in
/-- The two complementary path tests partition the prior mass. -/
public theorem priorTestMass_compl (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (ν : Ω → Measure (Plane × Plane)) {E : Set (Ω × Path)} (hE : MeasurableSet E) (ω : Ω) :
    priorTestMass η d v ξ a b ν E ω + priorTestMass η d v ξ a b ν Eᶜ ω =
      totalPriorMass η d v ξ a b ν ω := by
  classical
  let W (X : Path) := ENNReal.ofReal
    (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
  let A := {X | (ω, X) ∈ E}
  have hm : MeasurableSet A := measurable_prodMk_left hE
  have hw := Foundations.Measurability.measurable_factor η hd hv (by simp : 0 < (⊤ : ℝ≥0∞))
    hξ.measurable_uncurry (I := Icc (a + 1) (b - 1)) measurableSet_Icc a b
    (G := 1) measurable_const
  have hW : Measurable W := by
    simpa only [W, Function.comp_def, id_eq, Pi.one_apply, one_mul] using
      hw.comp (measurable_id.prodMk (measurable_const (a := ω)))
  have hE' (X : Path) : E.indicator (fun _ => (1 : ℝ≥0∞)) (ω, X) * W X = A.indicator W X := by
    by_cases h : (ω, X) ∈ E <;> simp [A, h]
  have hEc (X : Path) : Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (ω, X) * W X = Aᶜ.indicator W X := by
    by_cases h : (ω, X) ∈ E <;> simp [A, h]
  change (∫⁻ z : Plane × Plane, ∫⁻ X, _ * W X ∂bridge a b z.1 z.2 ∂ν ω) +
    (∫⁻ z : Plane × Plane, ∫⁻ X, _ * W X ∂bridge a b z.1 z.2 ∂ν ω) =
      ∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂ν ω
  simp only [hE', hEc]
  have hmeas (B : Set Path) (hB : MeasurableSet B) :
      Measurable fun z : Plane × Plane => ∫⁻ X, B.indicator W X ∂bridge a b z.1 z.2 := by
    simp_rw [← Foundations.Measurability.bridgeKernel_apply]
    exact (hW.indicator hB).lintegral_kernel
  rw [← lintegral_add_left (hmeas A hm)]
  refine lintegral_congr fun z => ?_
  rw [lintegral_indicator hm, lintegral_indicator hm.compl, lintegral_add_compl _ hm]
  exact (twoEndedMass_eq η d v ξ a b z.1 z.2 ω).symm

/-- The numerator for an endpoint test is a restricted prior integral. -/
public theorem priorTestMass_endpoints (hab : a < b) (ν : Ω → Measure (Plane × Plane))
    (B : Ω → Set (Plane × Plane)) (hB : ∀ ω, MeasurableSet (B ω)) (ω : Ω) :
    priorTestMass η d v ξ a b ν {q | (q.2 a, q.2 b) ∈ B q.1} ω =
      ∫⁻ z in B ω, twoEndedMass η d v ξ a b z.1 z.2 ω ∂ν ω := by
  classical
  rw [← lintegral_indicator (hB ω)]
  refine lintegral_congr fun z => ?_
  let W (X : Path) := ENNReal.ofReal
    (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
  change (∫⁻ X, (if (X a, X b) ∈ B ω then (1 : ℝ≥0∞) else 0) * W X
      ∂bridge a b z.1 z.2) = _
  rw [bridge_test_endpoints (F := fun u _ => if u ∈ B ω then 1 else 0) hab z W]
  by_cases hz : z ∈ B ω
  · rw [ite_eq_left hz, indicator_of_mem hz]
    simp only [one_mul]
    exact (twoEndedMass_eq η d v ξ a b z.1 z.2 ω).symm
  · simp only [ite_eq_right hz, zero_mul, lintegral_zero, indicator_of_notMem hz]

omit [IsProbabilityMeasure P] in
public theorem measurable_priorTestMass (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {E : Set (Ω × Path)} (hE : MeasurableSet E) :
    Measurable (priorTestMass η d v ξ a b ν E) := by
  have hw := Foundations.Measurability.measurable_factor η hd hv (by simp : 0 < (⊤ : ℝ≥0∞))
    hξ.measurable_uncurry (I := Icc (a + 1) (b - 1)) measurableSet_Icc a b
    (G := 1) measurable_const
  have hm : Measurable fun q : (Ω × (Plane × Plane)) × Path =>
      E.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2) *
        ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) q.2 q.1.1) := by
    refine ((measurable_const.indicator hE).comp (measurable_fst.fst.prodMk measurable_snd)).mul ?_
    simpa only [Function.comp_def, id_eq, Pi.one_apply, one_mul] using
      hw.comp (measurable_snd.prodMk measurable_fst.fst)
  let K : Kernel (Ω × (Plane × Plane)) Path :=
    (bridgeKernel a b).comap Prod.snd measurable_snd
  have hK : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  have h := (hm.lintegral_kernel_prod_right' (κ := K)).lintegral_kernel_prod_right' (κ := ν)
  unfold priorTestMass
  simpa only [K, Kernel.comap_apply, Foundations.Measurability.bridgeKernel_apply] using h

omit [IsProbabilityMeasure P] in
/-- A deficiency of at least half the total implies loss probability at least
one half at that sample point. -/
public theorem probability_lost_half (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {E : Set (Ω × Path)} (hE : MeasurableSet E)
    {T L : Ω → ℝ≥0∞} (hT : ∀ᵐ ω ∂P, T ω = totalPriorMass η d v ξ a b ν ω ∧
      T ω ≠ 0 ∧ T ω ≠ ⊤)
    (hTm : Measurable T) (hL : ∀ᵐ ω ∂P, L ω = priorTestMass η d v ξ a b ν E ω) :
    P {ω | L ω / T ω < 1 / 2} ≤ 2 *
      (∫⁻ ω, priorTestMass η d v ξ a b ν Eᶜ ω / T ω ∂P) := by
  let f (ω : Ω) := priorTestMass η d v ξ a b ν Eᶜ ω / T ω
  have hf : Measurable f := (measurable_priorTestMass hξ hd hv ν hE.compl).div hTm
  have hs : ∀ᵐ ω ∂P, L ω / T ω < 1 / 2 → 1 / 2 ≤ f ω := by
    filter_upwards [hT, hL] with ω hω hLω hbad
    have hh := priorTestMass_compl (a := a) (b := b) (η := η) hξ hd hv ν hE ω
    rw [← hω.1, ← hLω] at hh
    have hsum : L ω / T ω + f ω = 1 := by
      change L ω / T ω + priorTestMass η d v ξ a b ν Eᶜ ω / T ω = 1
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, hh, ENNReal.mul_inv_cancel hω.2.1 hω.2.2]
    by_contra! hlt
    have he := ENNReal.add_lt_add hbad hlt
    rw [hsum, ← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)] at he
    exact (lt_irrefl _ he)
  have hm : P {ω | L ω / T ω < 1 / 2} ≤ P {ω | 1 / 2 ≤ f ω} := measure_mono_ae hs
  have he : (1 / 2 : ℝ≥0∞) * P {ω | L ω / T ω < 1 / 2} ≤ ∫⁻ ω, f ω ∂P :=
    (mul_le_mul_right hm (1 / 2)).trans (mul_meas_ge_le_lintegral hf (1 / 2))
  have hh := mul_le_mul_right he (2 : ℝ≥0∞)
  rw [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2) = 1 by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)], one_mul] at hh
  exact hh

omit [IsProbabilityMeasure P] in
public theorem posterior_discard_bound (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hab : a < b)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (Q : Measure (Ω × Path)) {T : Ω → ℝ≥0∞}
    (hT : ∀ᵐ ω ∂P, T ω = totalPriorMass η d v ξ a b ν ω ∧ T ω ≠ 0 ∧ T ω ≠ ⊤)
    (hTest : ∀ E : Set (Ω × Path), MeasurableSet E →
      (∀ ω X, (ω, Path.clamp a b X) ∈ E ↔ (ω, X) ∈ E) →
      Q E = ∫⁻ ω, priorTestMass η d v ξ a b ν E ω / T ω ∂P)
    {r L M γ : ℝ} {S : Ω → Finset CellIndex} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    {Bad : Set Ω} (hBad : MeasurableSet Bad)
    (hB : ∀ᵐ ω ∂P, ω ∉ Bad → ν ω (discarded r L (S ω)) ≤ ENNReal.ofReal (Real.exp (-M)) ∧
      -M / 3 ≤ Real.log (T ω).toReal - γ)
    (hF : Measurable fun p : Ω × (Plane × Plane) => twoEndedHeight η d v ξ a b p.2.1 p.2.2 p.1)
    (hRep : ∀ᵐ ω ∂P, ∀ z : Plane × Plane, twoEndedMass η d v ξ a b z.1 z.2 ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b z.1 z.2 ω))) :
    Q {q | (q.2 a, q.2 b) ∈ discarded r L (S q.1)} ≤
      P Bad + ENNReal.ofReal (Real.exp (-M / 3)) * P univ +
      Q {q | γ + M / 3 < twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1} := by
  let B (ω : Ω) : Set (Plane × Plane) :=
    {z | ω ∉ Bad ∧ z ∈ discarded r L (S ω) ∧ twoEndedHeight η d v ξ a b z.1 z.2 ω ≤ γ + M / 3}
  let Low : Set (Ω × Path) := {q | (q.2 a, q.2 b) ∈ B q.1}
  let High : Set (Ω × Path) := {q | γ + M / 3 < twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1}
  have hBset : MeasurableSet {q : Ω × (Plane × Plane) | q.2 ∈ B q.1} :=
    (measurable_fst hBad.compl).inter
      ((measurableSet_discarded hS).inter (measurableSet_le hF measurable_const))
  have hlm : MeasurableSet Low := (measurable_fst.prodMk
    (((ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)).comp
      measurable_snd)) hBset
  have hclamp (X : Path) :
      Path.clamp a b X a = X a ∧ Path.clamp a b X b = X b :=
    ⟨Foundations.FeynmanKac.clamp_apply_of_mem _ le_rfl hab.le,
      Foundations.FeynmanKac.clamp_apply_of_mem _ hab.le le_rfl⟩
  have hLow := hTest Low hlm (fun ω X => by simp only [Low, mem_ofPred_eq, (hclamp X).1, (hclamp X).2])
  have hLow' : Q Low ≤ ENNReal.ofReal (Real.exp (-M / 3)) * P univ := by
    rw [hLow, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hT, hB, hRep] with ω hω hBω hRepω
    rw [priorTestMass_endpoints hab ν B (fun ω => measurable_prodMk_left hBset) ω]
    by_cases hw : ω ∈ Bad
    · have hEmpty : B ω = ∅ := by ext z; simp [B, hw]
      rw [hEmpty, Measure.restrict_empty, lintegral_zero_measure, ENNReal.zero_div]
      exact zero_le
    · have h := hBω hw
      let F (z : Plane × Plane) := twoEndedMass η d v ξ a b z.1 z.2 ω
      have hsub : B ω ⊆ discarded r L (S ω) ∩ {z | F z ≤ ENNReal.ofReal (Real.exp (γ + M / 3))} := by
        intro z hz
        exact ⟨hz.2.1, by
          change F z ≤ _
          rw [show F z = _ from hRepω z]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hz.2.2)⟩
      exact (ENNReal.div_le_div_right (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl) _).trans
        (density_loss ((measurable_prodMk_left (measurableSet_discarded hS)) :
          MeasurableSet (discarded r L (S ω))) (measurable_endpoint_mass hξ hd hv ω)
          hω.2.1 hω.2.2 h.2 h.1)
  have hbad : Q (Prod.fst ⁻¹' Bad) = P Bad := by
    rw [hTest _ (measurable_fst hBad) (fun _ _ => Iff.rfl), ← lintegral_indicator_one hBad]
    refine lintegral_congr_ae (hT.mono fun ω hω => ?_)
    change priorTestMass η d v ξ a b ν (Prod.fst ⁻¹' Bad) ω / T ω = Bad.indicator 1 ω
    by_cases h : ω ∈ Bad
    · have he : priorTestMass η d v ξ a b ν (Prod.fst ⁻¹' Bad) ω =
          totalPriorMass η d v ξ a b ν ω := by
        apply lintegral_congr
        intro z
        simp only [indicator_of_mem (show (ω, _) ∈ Prod.fst ⁻¹' Bad from h), one_mul]
        exact (twoEndedMass_eq η d v ξ a b z.1 z.2 ω).symm
      rw [he, ← hω.1, ENNReal.div_self hω.2.1 hω.2.2, indicator_of_mem h, Pi.one_apply]
    · have he : priorTestMass η d v ξ a b ν (Prod.fst ⁻¹' Bad) ω = 0 := by
        simp only [priorTestMass, indicator_of_notMem
          (show (ω, _) ∉ Prod.fst ⁻¹' Bad from h), zero_mul, lintegral_zero]
      rw [he, ENNReal.zero_div, indicator_of_notMem h]
  have hsub : {q : Ω × Path | (q.2 a, q.2 b) ∈ discarded r L (S q.1)} ⊆
      (Prod.fst ⁻¹' Bad ∪ Low) ∪ High := by
    intro q hq
    by_cases hb : q.1 ∈ Bad
    · exact Or.inl (Or.inl hb)
    · by_cases hh : q ∈ High
      · exact Or.inr hh
      · exact Or.inl (Or.inr ⟨hb, hq, le_of_not_gt hh⟩)
  calc
    _ ≤ Q ((Prod.fst ⁻¹' Bad ∪ Low) ∪ High) := measure_mono hsub
    _ ≤ (Q (Prod.fst ⁻¹' Bad) + Q Low) + Q High :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by rw [hbad]; exact add_le_add_left (add_le_add_right hLow' _) _

end KPZ.IntervalLocal
