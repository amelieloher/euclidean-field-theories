module

public import KPZ.Proofs.Sec09a.LocalTest.ShareCovariance
public import KPZ.Proofs.Sec09a.LocalTest.ConditionalMass
public import KPZ.Proofs.Sec09a.LocalTest.ConditionalLogCovariance
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The logarithmic estimate for one share

Apply conditional association to the assigned part and its complement in
Step 5 of the proof of Lemma 9.10. A bounded version of the test remains monotone under
the extended nonnegative truncation.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

public theorem clippedTest_condMono {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {H : {m : MeasurableSpace Ω // m ≤ mΩ}}
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (t : ℝ) (x u : Plane)
    (hind : Indep H.1 (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    {B : ℝ} {f : Ω → ℝ} (hf : f =ᵐ[P] fun ω => clipMass B (testMass η d v ξ t x u ω)) :
    IsCondNondecreasingInNoise ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ) H P f := by
  let a := t + 3 / 8
  let b := t + 5 / 8
  have hab : a < b := by dsimp [a, b]; linarith
  have hsub : Icc a b ×ˢ (univ : Set Plane) ⊆ Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ :=
    prod_mono (Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith)) le_rfl
  let K : Kernel[H.1] Ω (Plane × Plane) := @Kernel.const Ω _ H.1 _ (testEnds x u)
  have he : ∀ᵐ ω ∂P, testMass η d v ξ t x u ω =
      ∫⁻ y, ∫⁻ X, (1 : Ω × Path → ℝ≥0∞) (ω, X) *
        ENNReal.ofReal (weight η d v ξ (Icc a b) X ω) ∂bridge a b y.1 y.2 ∂K ω := by
    exact Eventually.of_forall fun _ => by
      simp only [K, Kernel.const_apply, Pi.one_apply, one_mul, testMass, mass, inter_self, a, b]
  have hmono : Monotone (clipMass B) := fun _ _ h =>
    ENNReal.toReal_mono (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top))
      (min_le_min_right _ h)
  have hOne : Measurable[H.1.prod inferInstance] (1 : Ω × Path → ℝ≥0∞) := by
    let : MeasurableSpace (Ω × Path) := H.1.prod inferInstance
    exact measurable_one
  exact mixture_condMono hξ hind η hd hv hdl hab hsub K 1 hOne MeasurableSet.univ
    (clipMass B) (measurable_clipMass B) (hmono.monotoneOn univ) _ he
    (Eventually.of_forall fun _ => mem_univ _) hf

/-- The nonnegative mass of a share cut out by a restriction of the endpoint kernel. -/
@[expose] public noncomputable def bridgeShare {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) (d v t : ℝ)
    {H : MeasurableSpace Ω} (κ : Kernel[H] Ω (Plane × Plane)) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, @middleBridgeMass Ω mΩ l η d v ξ t y.1 y.2 ω ∂κ ω

private theorem bridgeShare_condMono {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {H : {m : MeasurableSpace Ω // m ≤ mΩ}}
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (t : ℝ) (hind : Indep H.1 (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    (κ : Kernel[H.1] Ω (Plane × Plane)) [IsSFiniteKernel κ]
    (hfin : ∀ᵐ ω ∂P, bridgeShare (ξ := ξ) η d v t κ ω ≠ ⊤) :
    IsCondNondecreasingInNoise ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ) H P
      (fun ω => (bridgeShare (ξ := ξ) η d v t κ ω).toReal) := by
  let a := t + 1 / 4
  let b := t + 3 / 4
  have hab : a < b := by dsimp [a, b]; linarith
  let D : Set ℝ≥0∞ := (singleton ⊤)ᶜ
  have hmono : MonotoneOn ENNReal.toReal D := by
    intro x hx y hy hle
    exact ENNReal.toReal_mono hy hle
  have hOne : Measurable[H.1.prod inferInstance] (1 : Ω × Path → ℝ≥0∞) := by
    let : MeasurableSpace (Ω × Path) := H.1.prod inferInstance
    exact measurable_one
  refine mixture_condMono hξ hind η hd hv hdl hab Subset.rfl κ 1 hOne
    (measurableSet_singleton ⊤).compl ENNReal.toReal ENNReal.measurable_toReal hmono
    (bridgeShare (ξ := ξ) η d v t κ) ?_ hfin EventuallyEq.rfl
  exact Eventually.of_forall fun _ => by simp only [bridgeShare, Pi.one_apply, one_mul, a, b, middleBridgeMass]

/-- The covariance bound on an exterior event for the share assigned to one test. -/
public theorem assigned_log_transfer (hAssoc : Association.partCond.Stmt)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {H : {m : MeasurableSpace Ω // m ≤ mΩ}} (κ : Kernel[H.1] Ω (Plane × Plane))
    [IsMarkovKernel κ] (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (t : ℝ)
    (hind : Indep H.1 (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    {S : Set (Plane × Plane)} (hS : MeasurableSet S) {f : Ω → ℝ}
    (hf : Measurable[noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)] f)
    (hfm : IsCondNondecreasingInNoise ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ) H P f)
    {B a : ℝ} (hfB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (ha : 0 ≤ a)
    (hfixed : ∀ y ∈ S, a ≤ (∫ ω, f ω * (middleBridgeMass η d v ξ t y.1 y.2 ω).toReal ∂P) -
      ∫ ω, f ω ∂P)
    {Z : Ω → ℝ≥0∞} (hZ : Z =ᵐ[P] bridgeShare (ξ := ξ) η d v t κ)
    (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0 ∧ Z ω ≠ ⊤)
    (hZ₂ : MemLp (fun ω => (Z ω).toReal) 2 P)
    (hlog : Integrable (fun ω => Real.log (Z ω).toReal) P)
    {Q : ℝ} (hQ : 0 < Q) {D : Set Ω} (hD : MeasurableSet[H.1] D) :
    (a * (∫ ω in D, (κ ω).real S ∂P)) / Q -
      B * (∫ ω in D, (Z ω).toReal * (bridgeShare (ξ := ξ) η d v t (κ.restrict hS) ω).toReal ∂P) / Q ^ 2 ≤
        ∫ ω in D, (f ω - (∫ ω', f ω' ∂P)) * Real.log (Z ω).toReal ∂P := by
  let U := bridgeShare (ξ := ξ) η d v t (κ.restrict hS)
  let V := bridgeShare (ξ := ξ) η d v t (κ.restrict hS.compl)
  let m := ∫ ω', f ω' ∂P
  let N := noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ (univ : Set Plane))
  let : MeasurableSpace Ω := mΩ
  have hN : N ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hUV : Z =ᵐ[P] fun ω => U ω + V ω := by
    refine hZ.trans (Eventually.of_forall fun ω => ?_)
    change _ = U ω + V ω
    simp only [U, V, bridgeShare, Kernel.restrict_apply, ← lintegral_add_measure,
      Measure.restrict_add_restrict_compl hS]
  have hUfin : ∀ᵐ ω ∂P, U ω ≠ ⊤ := by
    filter_upwards [hUV, hZpos] with ω hω hpos
    exact ne_of_lt ((show U ω ≤ U ω + V ω from le_self_add).trans_lt (hω ▸ hpos.2.lt_top))
  have hVfin : ∀ᵐ ω ∂P, V ω ≠ ⊤ := by
    filter_upwards [hUV, hZpos] with ω hω hpos
    exact ne_of_lt ((show V ω ≤ U ω + V ω from le_add_self).trans_lt (hω ▸ hpos.2.lt_top))
  have hsum : (fun ω => (Z ω).toReal) =ᵐ[P] fun ω => (U ω).toReal + (V ω).toReal := by
    filter_upwards [hUV, hUfin, hVfin] with ω hω hu hv
    exact (congrArg ENNReal.toReal hω).trans (ENNReal.toReal_add hu hv)
  have hsum_pos : ∀ᵐ ω ∂P, 0 ≤ (U ω).toReal ∧ 0 ≤ (V ω).toReal ∧
      0 < (U ω).toReal + (V ω).toReal := by
    filter_upwards [hsum, hZpos] with ω hω hpos
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, hω ▸ ENNReal.toReal_pos hpos.1 hpos.2⟩
  have hUm := bridgeShare_condMono hξ η hd hv hdl t hind (κ.restrict hS) hUfin
  have hVm := bridgeShare_condMono hξ η hd hv hdl t hind (κ.restrict hS.compl) hVfin
  have habs : AEStronglyMeasurable (fun ω => (U ω).toReal) P := by
    obtain ⟨F, hF, hFa⟩ := exists_frozenBridgeMixture hξ (κ.restrict hS) η hd hv hdl t
    have hId : @Measurable Ω Ω mΩ H.1 id := measurable_id.mono H.2 le_rfl
    have hFp : Measurable (fun ω => F (ω, ω)) :=
      hF.comp ((measurable_id.mono H.2 le_rfl).prodMk (measurable_id.mono hN le_rfl))
    exact hFp.ennreal_toReal.aestronglyMeasurable.congr
      ((hFa id hId).mono fun _ h => congrArg ENNReal.toReal h)
  have hcond : condExp H.1 P f =ᵐ[P] fun _ => m :=
    condExp_indep_eq hN H.2 hf.stronglyMeasurable hind.symm
  have hm : 0 ≤ m := integral_nonneg fun ω => (hfB ω).1
  have hFmeas : AEStronglyMeasurable f P := (hf.mono hN le_rfl).aestronglyMeasurable
  have hlogsum : Integrable (fun ω => Real.log ((U ω).toReal + (V ω).toReal)) P :=
    hlog.congr (hsum.fun_comp Real.log)
  have hb := conditional_log_transfer hAssoc ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hξ hind
    hUm hVm hfm hsum_pos habs (hZ₂.ae_eq hsum) hlogsum hFmeas
    (Eventually.of_forall hfB) hm hcond hQ hD
  have hκ (ω : Ω) : (κ.restrict hS ω) univ ≤ 1 := by
    rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ S)).trans_eq (measure_univ (μ := κ ω))
  have hp (ω : Ω) : ∀ᵐ y ∂κ.restrict hS ω, a ≤
      (∫ ω', f ω' * (middleBridgeMass η d v ξ t y.1 y.2 ω').toReal ∂P) - m := by
    rw [Kernel.restrict_apply]
    exact (ae_restrict_mem hS).mono hfixed
  have hlin := share_covariance hξ H.2 (κ.restrict hS) hκ η hd hv hdl t hind hf hfB ha hp hD
  have hE (ω : Ω) : (κ.restrict hS ω).real univ = (κ ω).real S := by
    rw [Measure.real, Measure.real, Kernel.restrict_apply, Measure.restrict_apply_univ]
  simp only [hE] at hlin
  have he₁ : (fun ω => (f ω - m) * Real.log ((U ω).toReal + (V ω).toReal)) =ᵐ[P]
      fun ω => (f ω - m) * Real.log (Z ω).toReal :=
    hsum.symm.mono fun ω hω => congrArg (fun z => (f ω - m) * Real.log z) hω
  have he₂ : (fun ω => ((U ω).toReal + (V ω).toReal) * (U ω).toReal) =ᵐ[P]
      fun ω => (Z ω).toReal * (U ω).toReal :=
    hsum.symm.mono fun ω hω => congrArg (fun z => z * (U ω).toReal) hω
  rw [integral_congr_ae (ae_restrict_of_ae he₁), integral_congr_ae (ae_restrict_of_ae he₂)] at hb
  exact (sub_le_sub_right (div_le_div_of_nonneg_right hlin hQ.le) _).trans hb

end KPZ.LocalTest
