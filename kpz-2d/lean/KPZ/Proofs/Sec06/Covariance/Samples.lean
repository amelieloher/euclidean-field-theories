module

public import KPZ.Defs.Observations
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Stationary
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Block indexing for monomial tests of the two future maximisers
in Step 2 of the proof of Lemma 6.10. -/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.CovarianceExpansion

/-- The two future blocks with no initial draws. -/
@[expose] public def futureShape (p q r s : ℕ) : ObservationShape := ⟨0, 0, r, s, p, q⟩

public theorem futureShape_positions (p q r s : ℕ) : (futureShape p q r s).positions = r + s := by
  simp [futureShape, ObservationShape.positions]

public theorem futureShape_size (p q r s : ℕ) :
    (futureShape p q r s).size = r + s + p + q := by
  rw [ObservationShape.size, futureShape_positions]
  rfl

public theorem futureShape_group (p q r s : ℕ) (i : Fin (futureShape p q r s).positions) :
    (futureShape p q r s).group i = if (i : ℕ) < r then 2 else 3 := by
  simp [ObservationShape.group, futureShape]

/-- Supply a test for each draw in the two ordered blocks. -/
@[expose] public def blockTest {p q r s : ℕ} (f : Fin r → Plane → ℝ) (g : Fin s → Plane → ℝ)
    (i : Fin (futureShape p q r s).positions) : Plane → ℝ :=
  Fin.append f g (i.cast (futureShape_positions p q r s))

public theorem productTest {l : ℝ≥0∞} {N : ℕ} (f : Fin N → Plane → ℝ)
    {U : ℝ} (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ U) :
    let F := fun X : Fin N → Plane => ∏ i, f i (X i)
    Measurable F ∧ IsPeriodicTest l F ∧ ∀ X, |F X| ≤ U ^ N := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hf i).1.comp (measurable_pi_apply i), ?_, ?_⟩
  · intro β hβ X
    exact Finset.prod_congr rfl fun i _ => (hf i).2.1 (β i) (hβ i) (X i)
  · intro X
    rw [Finset.abs_prod]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (f i (X i)))
        (fun i _ => (hf i).2.2 (X i))

/-- The height change in one of the two independent futures. -/
@[expose] public noncomputable def futureIncrement
    {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (i : Fin 2)
    (z : Height × (Ω × Ω)) : ℝ :=
  smoothedHeight 1 (flow η d v ξ 0 T z.1 (if i = 0 then z.2.1 else z.2.2)) 0 -
    smoothedHeight (1 + T) z.1 0

/-- The integrals of one test in either of the sampled future maximisers. -/
@[expose] public noncomputable def futureTestIntegral
    {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (i : Fin 2)
    (f : Plane → ℝ) (z : Height × (Ω × Ω)) : ℝ :=
  ∫ x, f x ∂observationMaximiser η d v ξ T z (if i = 0 then 2 else 3)

public theorem sampledMaximisers {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {η : Mollifier} {d v T u₀ : ℝ}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hw : WeakCoupling η u₀ d v) (hμ : IsStationaryLaw η d v l μ) (hT : 0 ≤ T) :
    (∀ g, Measurable (fun z => observationMaximiser η d v ξ T z g)) ∧
    ∀ᵐ z ∂observationInputLaw μ P,
      ∀ g, IsProbabilityMeasure (observationMaximiser η d v ξ T z g) := by
  let : IsProbabilityMeasure μ := hμ.1
  let A := Height × (Ω × Ω)
  let π₁ (z : A) : Height × Ω := (z.1, z.2.1)
  let π₂ (z : A) : Height × Ω := (z.1, z.2.2)
  have hπ₁ : Measurable π₁ := measurable_fst.prodMk measurable_snd.fst
  have hπ₂ : Measurable π₂ := measurable_fst.prodMk measurable_snd.snd
  obtain ⟨hflow, _, hper, _, _, _⟩ :=
    Foundations.flowBasic η d v l hw.d_pos hw.v_pos.le
      ((ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl) hlt Ω P ξ hξ 0 T hT
  have hinit : ∀ᵐ z : A ∂observationInputLaw μ P, IsPeriodic l z.1 :=
    (measurePreserving_fst (μ := μ) (ν := P.prod P)).quasiMeasurePreserving.ae
      (hμ.2.1.mono fun _ hh => hh.1)
  have hsnd := measurePreserving_snd (μ := μ) (ν := P.prod P)
  have hω₁ := ((measurePreserving_fst (μ := P) (ν := P)).comp hsnd).quasiMeasurePreserving.ae hper
  have hω₂ := ((measurePreserving_snd (μ := P) (ν := P)).comp hsnd).quasiMeasurePreserving.ae hper
  have hp {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) :=
    Energy.probability_maximiser (zero_lt_one.trans_le hl) hlt hs hh
  have hs : 0 < 1 + T := by linarith
  constructor
  · intro g
    fin_cases g
    · simpa [observationMaximiser, Function.comp_def] using (Energy.measurable_maximiser_fixed (1 + T)).comp
        (measurable_fst : Measurable (Prod.fst : A → Height))
    · simpa [observationMaximiser, Function.comp_def] using (Energy.measurable_maximiser_fixed 1).comp
        (measurable_fst : Measurable (Prod.fst : A → Height))
    · simpa [observationMaximiser, Function.comp_def, π₁] using
        (Energy.measurable_maximiser_fixed 1).comp (hflow.comp hπ₁)
    · simpa [observationMaximiser, Function.comp_def, π₂] using
        (Energy.measurable_maximiser_fixed 1).comp (hflow.comp hπ₂)
  · filter_upwards [hinit, hω₁, hω₂] with z hz hz₁ hz₂
    intro g
    fin_cases g
    · simpa [observationMaximiser] using hp hs hz 0
    · simpa [observationMaximiser] using hp one_pos hz 0
    · simpa [observationMaximiser] using hp one_pos (hz₁ _ hz).1 0
    · simpa [observationMaximiser] using hp one_pos (hz₂ _ hz).1 0

/-- The product law for the draws evaluates a test to a product of the
individual expectations, with the two recorded height powers. -/
public theorem blockSample_eq {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    {z : Height × (Ω × Ω)} {p q r s : ℕ}
    (hp : ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i))
    (f : Fin r → Plane → ℝ) (g : Fin s → Plane → ℝ) :
    observationSampleIntegral η d v ξ T (futureShape p q r s)
        (fun X => ∏ i, blockTest (p := p) (q := q) f g i (X i)) z =
      futureIncrement η d v ξ T 0 z ^ p * futureIncrement η d v ξ T 1 z ^ q *
        ((∏ i, futureTestIntegral η d v ξ T 0 (f i) z) *
          ∏ i, futureTestIntegral η d v ξ T 1 (g i) z) := by
  let _ (i : Fin (futureShape p q r s).positions) :
      IsProbabilityMeasure (observationMaximiser η d v ξ T z
        ((futureShape p q r s).group i)) := hp _
  unfold observationSampleIntegral
  rw [integral_fintype_prod_eq_prod]
  have h₀ : futureIncrement η d v ξ T 0 z = _ := rfl
  have h₁ : futureIncrement η d v ξ T 1 z =
      smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.2) 0 - smoothedHeight (1 + T) z.1 0 := rfl
  rw [h₀, h₁]
  change futureIncrement η d v ξ T 0 z ^ p * futureIncrement η d v ξ T 1 z ^ q * _ =
    futureIncrement η d v ξ T 0 z ^ p * futureIncrement η d v ξ T 1 z ^ q * _
  congr 1
  have he := Fin.prod_congr' (fun i : Fin (futureShape p q r s).positions =>
    ∫ x, blockTest (p := p) (q := q) f g i x
      ∂observationMaximiser η d v ξ T z ((futureShape p q r s).group i))
    (futureShape_positions p q r s).symm
  rw [← he, Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [blockTest, futureShape_group, futureTestIntegral]
  · apply Finset.prod_congr rfl
    intro i _
    simp [blockTest, futureShape_group, futureTestIntegral]

public theorem integral_one_sub {ν : Measure Plane} [IsProbabilityMeasure ν]
    {f : Plane → ℝ} (hf : Integrable f ν) :
    (∫ x, 1 - f x ∂ν) = 1 - ∫ x, f x ∂ν := by
  rw [integral_sub (integrable_const _) hf]
  simp

end KPZ.CovarianceExpansion
