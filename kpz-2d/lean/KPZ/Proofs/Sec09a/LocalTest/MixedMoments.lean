module

public import KPZ.Statements.Foundations.Noise
public import Mathlib.MeasureTheory.Constructions.Pi
import KPZ.Proofs.Foundations.Profile.Moments
import KPZ.Proofs.Foundations.Measurability.Weight
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mixed moments of deterministic path masses

Step 2 of the proof of Lemma 9.10. Tonelli averages the product of path
weights over the noise. The trajectories can have different active intervals, so the
interaction of each pair sees the intersection of its two intervals.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

/-- Tonelli for a finite product of nonnegative functions of the individual coordinates. -/
public theorem lintegral_fin_prod {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → E, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, Measure.pi_empty_univ]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding e)]
    have he (z : E × (Fin n → E)) :
        (∏ i : Fin (n + 1), f i (e z i)) = f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i) := by
      rw [Fin.prod_univ_succ]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero, cast_eq]
    change (∫⁻ z, ∏ i, f i (e z i) ∂(μ 0).prod (Measure.pi fun j => μ j.succ)) = _
    simp only [he]
    have htail : Measurable (fun z : Fin n → E => ∏ i, f i.succ (z i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
      ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private theorem fixed_paths_lintegral {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {n : ℕ} (I : Fin n → Set ℝ)
    (hI : ∀ i, MeasurableSet (I i)) (hbounded : ∀ i, Bornology.IsBounded (I i))
    (X : Fin n → Path) :
    (∫⁻ ω, ∏ i, ENNReal.ofReal (weight η d v ξ (I i) (X i) ω) ∂P) =
        ENNReal.ofReal (Real.exp (∑ i, ∑ j ∈ Finset.Ioi i,
          ∫ r in I i ∩ I j, periodize l (pairPotential η d v) (X i r - X j r))) := by
  obtain ⟨hint, hval⟩ := Foundations.moments η d v l hd hv hdl Ω P ξ hξ n I hI
    (fun i => (hbounded i).measure_lt_top) X
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ ∏ i, weight η d v ξ (I i) (X i) ω :=
    Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  apply lintegral_congr
  intro ω
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le).symm

private theorem lintegral_mass_prod_swap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (μ : Fin n → Measure Path)
    [∀ i, IsFiniteMeasure (μ i)] (f : Fin n → Path × Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω, ∏ i, ∫⁻ X, f i (X, ω) ∂μ i ∂P) =
      ∫⁻ X : Fin n → Path, ∫⁻ ω, ∏ i, f i (X i, ω) ∂P ∂Measure.pi μ := by
  have hprod (ω : Ω) : (∏ i, ∫⁻ X, f i (X, ω) ∂μ i) =
      ∫⁻ X : Fin n → Path, ∏ i, f i (X i, ω) ∂Measure.pi μ :=
    (lintegral_fin_prod μ (fun i X => f i (X, ω))
      (fun i => (hf i).comp (measurable_id.prodMk measurable_const))).symm
  have hswap : Measurable (Function.uncurry (fun (ω : Ω) (X : Fin n → Path) => ∏ i, f i (X i, ω))) :=
    Finset.measurable_prod _ (fun i _ => (hf i).comp
      (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst))
  simp_rw [hprod]
  exact lintegral_lintegral_swap hswap.aemeasurable

/-- Path masses under deterministic finite laws have the replica moment formula. -/
public theorem mixed_mass_lintegral {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {n : ℕ} (I : Fin n → Set ℝ)
    (hI : ∀ i, MeasurableSet (I i)) (hbounded : ∀ i, Bornology.IsBounded (I i))
    (μ : Fin n → Measure Path) [∀ i, IsFiniteMeasure (μ i)] :
    (∫⁻ ω, ∏ i, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I i) X ω) ∂μ i ∂P) =
      ∫⁻ X : Fin n → Path, ENNReal.ofReal (Real.exp (∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ r in I i ∩ I j, periodize l (pairPotential η d v) (X i r - X j r))) ∂Measure.pi μ := by
  let f := fun (i : Fin n) (p : Path × Ω) => ENNReal.ofReal (weight η d v ξ (I i) p.1 p.2)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hf (i : Fin n) : Measurable (f i) := ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry (hI i) (hbounded i))
  have he : (∫⁻ ω, ∏ i, ∫⁻ X, f i (X, ω) ∂μ i ∂P) =
      ∫⁻ X : Fin n → Path, ∫⁻ ω, ∏ i, f i (X i, ω) ∂P ∂Measure.pi μ :=
    lintegral_mass_prod_swap μ f hf
  refine he.trans (lintegral_congr fun X => ?_)
  exact fixed_paths_lintegral hξ.toIsWhiteNoise η hd hv hdl I hI hbounded X

end KPZ.LocalTest
