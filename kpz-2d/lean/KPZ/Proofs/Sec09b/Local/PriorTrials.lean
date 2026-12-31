module

public import KPZ.Proofs.Sec09b.Local.Overload
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The good fraction of each prior cell and the probability that the
capped total is large, Steps 1 and 2 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω ι X : Type} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] [Countable ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

private theorem mean_fraction {μ : Measure X} [IsProbabilityMeasure μ]
    {G : Set (X × Ω)} (hG : MeasurableSet G) {B : Set X} (hB : MeasurableSet B)
    (hsub : G ⊆ B ×ˢ univ) (hμB : μ B ≠ 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (hprob : ∀ x ∈ B, κ ≤ P.real {ω | (x, ω) ∈ G}) :
    κ ≤ ∫ ω, (μ {x | (x, ω) ∈ G} / μ B).toReal ∂P := by
  let f (ω : Ω) := μ {x | (x, ω) ∈ G} / μ B
  have hf : Measurable f := (measurable_measure_prodMk_right (μ := μ) hG).div_const _
  have hf₁ (ω : Ω) : f ω ≤ 1 := by
    apply (ENNReal.div_le_iff hμB (measure_ne_top μ _)).2
    rw [one_mul]
    exact measure_mono (fun x hx => (hsub (show (x, ω) ∈ G from hx)).1)
  have hfn (ω : Ω) : f ω ≠ ⊤ := ne_of_lt ((hf₁ ω).trans_lt (by simp))
  have hint : ENNReal.ofReal κ * μ B ≤ (μ.prod P) G := by
    rw [Measure.prod_apply hG, ← lintegral_indicator_const hB]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      change _ ≤ P {ω | (x, ω) ∈ G}
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        using ENNReal.ofReal_le_ofReal (hprob x hx)
    · rw [indicator_of_notMem hx]
      exact zero_le
  rw [Measure.prod_apply_symm hG] at hint
  have hinv := mul_le_mul_left hint (μ B)⁻¹
  rw [mul_assoc, ENNReal.mul_inv_cancel hμB (measure_ne_top μ _), mul_one,
    ← lintegral_mul_const _ (measurable_measure_prodMk_right hG)] at hinv
  have hq : (∫⁻ ω, f ω ∂P) ≠ ⊤ :=
    ne_of_lt ((lintegral_mono hf₁).trans_lt (by simp))
  have he := ENNReal.toReal_mono hq hinv
  rw [ENNReal.toReal_ofReal hκ] at he
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  simpa only [ENNReal.ofReal_toReal (hfn _)] using he

/-- The good fractions give a lower bound for the total successful prior
mass, and a large capped total forces this mass high with conditional
probability at least one half. -/
public theorem prior_trials {H C : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (hC : C ≤ mΩ) (hind : Indep H C P)
    (ν : Kernel[H] Ω X) [IsMarkovKernel ν]
    (B : ι → Set X) (hB : ∀ i, MeasurableSet (B i))
    (C' : ι → MeasurableSpace Ω) (hC' : ∀ i, C' i ≤ C)
    (G : ι → Set (X × Ω)) (hG : ∀ i, MeasurableSet[mX.prod (C' i)] (G i))
    (hsub : ∀ i, G i ⊆ B i ×ˢ univ)
    (near : ι → Finset ι) (N : ℕ) (hN : ∀ i, (near i).card ≤ N)
    (hpair : ∀ i j, j ∉ near i → Indep (C' i) (C' j) P)
    {cap τ κ : ℝ} (hcap : 0 ≤ cap) (hτ : 0 < τ) (hκ : 0 < κ)
    (hsmall : (N : ℝ) * cap ≤ κ ^ 2 * τ / 8)
    (hprob : ∀ i, ∀ x ∈ B i, κ ≤ P.real {ω | (x, ω) ∈ G i}) :
    P.real {ω | ENNReal.ofReal τ < ∑' i, min (ν ω (B i)) (ENNReal.ofReal cap)} ≤
      2 * P.real {ω | ENNReal.ofReal (κ * τ / 2) < ∑' i, ν ω {x | (x, ω) ∈ G i}} := by
  let _ : MeasurableSpace Ω := mΩ
  let w (i : ι) (ω : Ω) := min (ν ω (B i)) (ENNReal.ofReal cap)
  let Z (i : ι) (p : Ω × Ω) := (ν p.1 {x | (x, p.2) ∈ G i} / ν p.1 (B i)).toReal
  have hGamb (i : ι) : MeasurableSet (G i) :=
    ((measurable_fst : Measurable (Prod.fst : X × Ω → X)).prodMk
      ((measurable_id'' ((hC' i).trans hC)).comp measurable_snd)) (hG i)
  have hzmeas (i : ι) : Measurable[H.prod (C' i)] (Z i) := by
    let _ : MeasurableSpace (Ω × Ω) := H.prod (C' i)
    let L : Kernel (Ω × Ω) X := ν.comap Prod.fst measurable_fst
    have : IsMarkovKernel L := Kernel.IsMarkovKernel.comap _ _
    have hs : MeasurableSet {q : (Ω × Ω) × X | (q.2, q.1.2) ∈ G i} :=
      (measurable_snd.prodMk measurable_fst.snd) (hG i)
    have h := Kernel.measurable_kernel_prodMk_left (κ := L) hs
    exact (h.div ((ν.measurable_coe (hB i)).comp measurable_fst)).ennreal_toReal
  have hnum (i : ι) (p : Ω × Ω) : ν p.1 {x | (x, p.2) ∈ G i} ≤ ν p.1 (B i) :=
    measure_mono fun x hx => (hsub i hx).1
  have hratio (i : ι) (p : Ω × Ω) : ν p.1 {x | (x, p.2) ∈ G i} / ν p.1 (B i) ≤ 1 := by
    by_cases h : ν p.1 (B i) = 0
    · rw [h, le_antisymm ((hnum i p).trans_eq h) zero_le, ENNReal.zero_div]
      exact zero_le
    · exact (ENNReal.div_le_iff h (measure_ne_top _ _)).2
        (by simpa only [one_mul] using hnum i p)
  have hmean (i : ι) (ω : Ω) (hw : 0 < w i ω) : κ ≤ ∫ ω', Z i (ω, ω') ∂P := by
    exact mean_fraction (hGamb i) (hB i) (hsub i) (ne_of_gt (hw.trans_le (min_le_left _ _)))
      hκ.le (hprob i)
  have hind' (i j : ι) (hij : j ∉ near i) (ω : Ω) :
      IndepFun (fun ω' => Z i (ω, ω')) (fun ω' => Z j (ω, ω')) P := by
    apply (IndepFun_iff_Indep _ _ _).2
    exact indep_of_indep_of_le (hpair i j hij)
      (((hzmeas i).comp (measurable_const.prodMk measurable_id)).comap_le)
      (((hzmeas j).comp (measurable_const.prodMk measurable_id)).comap_le)
  have h := overload_probability hH hC hind N hN w Z hcap hτ hκ hsmall
    (fun i => (ν.measurable_coe (hB i)).min measurable_const)
    (fun _ _ => min_le_right _ _)
    (fun i => (hzmeas i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (hC' i))) le_rfl)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun i p => by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) (hratio i p))
    hmean hind'
  refine h.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num))
  intro ω hω
  refine lt_of_lt_of_le hω (ENNReal.tsum_le_tsum fun i => ?_)
  dsimp only [w, Z]
  rw [ENNReal.ofReal_toReal (ne_of_lt ((hratio i (ω, ω)).trans_lt (by simp)))]
  change min (ν ω (B i)) (ENNReal.ofReal cap) * (ν ω {x | (x, ω) ∈ G i} / ν ω (B i)) ≤ _
  by_cases hem : ν ω (B i) = 0
  · rw [hem, min_eq_left (show 0 ≤ ENNReal.ofReal cap from zero_le), zero_mul]
    exact zero_le
  · exact (mul_le_mul_left (min_le_left _ _) _).trans_eq (by
      rw [mul_comm, ENNReal.div_mul_cancel hem (measure_ne_top _ _)])

end KPZ.IntervalLocal
