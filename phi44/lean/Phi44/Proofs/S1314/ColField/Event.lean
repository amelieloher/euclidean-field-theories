module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# An event in the observation chain as a density on the spins

The event probability conditional on the spins is the weight in the
integration by parts at paper lines 5216–5221.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.ColField

private theorem indicator_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) :
    (∫ x, A.indicator (fun _ => (1 : ℂ)) x ∂μ) = ((μ A).toReal : ℂ) := by
  rw [integral_indicator_const 1 hA, measureReal_def, Complex.real_smul, mul_one]

private theorem indicator_pairing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) {w : X → ℝ}
    (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) :
    (∫ x, conj (A.indicator (fun _ => (1 : ℂ)) x) * (w x : ℂ) ∂μ) =
      (((∫⁻ x in A, ENNReal.ofReal (w x) ∂μ).toReal : ℝ) : ℂ) := by
  have he (x : X) : conj (A.indicator (fun _ => (1 : ℂ)) x) * (w x : ℂ) =
      ((A.indicator w x : ℝ) : ℂ) := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [he]
  rw [integral_complex_ofReal, integral_indicator hA,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hw.aestronglyMeasurable]

private theorem extended_event_weight
    (hLaw : LevelLawChain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (d : ℕ) (h : 0 + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (V : Set (TorusField (C.extSide (0 + d)))), MeasurableSet V →
      let τ (x : TorusField (C.extSide 0)) := (C.forwardLaw 0 d h x V).toReal
      (∀ x, τ x ∈ Set.Icc (0 : ℝ) 1) ∧ Measurable τ ∧
        (∫⁻ x, ENNReal.ofReal (τ x) ∂C.extLaw 0) = C.extLaw (0 + d) V ∧
        ((C.extLaw (0 + d)).restrict V).bind (C.stepLawUp 0 d h) =
          (C.extLaw 0).withDensity (fun x => ENNReal.ofReal (τ x)) := by
  intro C V hV τ
  let hDom := TwoGrad.flowDomain_from_levelLaw hLaw
  obtain ⟨hmF, hpF, hbF⟩ := TwoGrad.forwardLaw_marginal hDom hCons b Q M mass g hg 0 d h
  obtain ⟨hmB, hpB, _⟩ := TwoGrad.backwardLaw_marginal hDom hCons b Q M mass g hg 0 d h
  let μ := C.extLaw 0
  let ν := C.extLaw (0 + d)
  let K := C.stepLawUp 0 d h
  let p (x : TorusField (C.extSide 0)) := C.forwardLaw 0 d h x V
  have hp (x) : p x ≤ 1 := (measure_mono (Set.subset_univ V)).trans (hpF x).measure_univ.le
  have hpt (x) : p x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hp x)
  have heτ (x) : ENNReal.ofReal (τ x) = p x := ENNReal.ofReal_toReal (hpt x)
  have hmτ : Measurable τ := ((Measure.measurable_coe hV).comp hmF).ennreal_toReal
  have hμP : IsProbabilityMeasure μ := (hLaw b Q M mass g hg).1.isProbabilityMeasure
  have hνP : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((depthChain b Q M mass g).extLaw (0 + d))
    rw [← hbF]
    exact isProbabilityMeasure_bind hmF.aemeasurable (ae_of_all _ hpF)
  have hjoint : (ν.restrict V).bind K = μ.withDensity (fun x => ENNReal.ofReal (τ x)) := by
    ext A hA
    rw [Measure.bind_apply hA hmB.aemeasurable, withDensity_apply _ hA]
    have hB (y) : K y A ≤ 1 := (measure_mono (Set.subset_univ A)).trans (hpB y).measure_univ.le
    let B := fun y => (K y A).toReal
    have hmB' : Measurable B := ((Measure.measurable_coe hA).comp hmB).ennreal_toReal
    have hf : MemLp (A.indicator (fun _ => (1 : ℂ))) 2 μ := (memLp_const 1).indicator hA
    have hv : MemLp (V.indicator (fun _ => (1 : ℂ))) 2 ν := (memLp_const 1).indicator hV
    have hh := TwoGrad.chain_pairing hDom hCons b Q M mass g hg 0 d h _ _ hf hv
    have hTa (x) : C.condExpDown 0 d h (V.indicator (fun _ => (1 : ℂ))) x = (τ x : ℂ) :=
      indicator_integral _ hV
    have hTb : C.condExpUp 0 d h (A.indicator (fun _ => (1 : ℂ))) =ᵐ[ν]
        fun y => (B y : ℂ) := by
      filter_upwards [TwoGrad.condExpUp_ae_posterior hDom hCons b Q M mass g hg
        0 d h _ hf] with y hy
      exact hy.2.trans (indicator_integral _ hA)
    change (∫ x, conj (A.indicator (fun _ => (1 : ℂ)) x) *
        C.condExpDown 0 d h (V.indicator (fun _ => (1 : ℂ))) x ∂μ) = _ at hh
    simp_rw [hTa] at hh
    rw [indicator_pairing μ hA hmτ (fun _ => ENNReal.toReal_nonneg)] at hh
    have hh' : (∫ y, conj (C.condExpUp 0 d h (A.indicator (fun _ => (1 : ℂ))) y) *
          V.indicator (fun _ => (1 : ℂ)) y ∂ν) =
        ∫ y, conj (V.indicator (fun _ => (1 : ℂ)) y) * (B y : ℂ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hTb] with y hy
      rw [hy, Complex.conj_ofReal, mul_comm]
      by_cases hy : y ∈ V
      · rw [Set.indicator_of_mem hy]; simp only [map_one]
      · rw [Set.indicator_of_notMem hy]; simp only [map_zero]
    rw [hh', indicator_pairing ν hV hmB' (fun _ => ENNReal.toReal_nonneg)] at hh
    have hz (y) : ENNReal.ofReal (B y) = K y A := ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hB y))
    simp_rw [hz] at hh
    apply (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp (Complex.ofReal_injective hh.symm)
    · exact (lintegral_mono hB |>.trans_lt (by simp)).ne
    · exact (lintegral_mono (fun x => (heτ x).le.trans (hp x)) |>.trans_lt (by simp)).ne
  refine ⟨fun x => ⟨ENNReal.toReal_nonneg, ?_⟩, hmτ, ?_, hjoint⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using hp x)
  · change (∫⁻ x, ENNReal.ofReal (τ x) ∂μ) = ν V
    simp_rw [heτ]
    exact (Measure.bind_apply hV hmF.aemeasurable).symm.trans (congrArg (fun m : Measure _ => m V) hbF)

/-- Restricting the observation to an event gives a measure on the spins
whose density is the forward probability of that event. -/
public theorem event_weight
    (hLaw : LevelLawChain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (E : Set (TorusField (C.side j))), MeasurableSet E →
      let h : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
      let V := (castField (C.extSide_spins j)) ⁻¹' E
      let p (x : TorusField (C.side 0)) := C.forwardLaw 0 (j + 1) h x V
      let τ (x : TorusField (C.extSide 0)) := (p x).toReal
      let ν : Measure (TorusField (C.side j)) := C.extLaw (j + 1)
      (∀ x, τ x ∈ Set.Icc (0 : ℝ) 1) ∧ Measurable τ ∧
        (∫⁻ x, ENNReal.ofReal (τ x) ∂C.extLaw 0) = ν E ∧
        (ν.restrict E).bind (C.spinsLawGiven j hj) =
          (C.extLaw 0).withDensity (fun x => ENNReal.ofReal (τ x)) := by
  intro C E hE h V _ τ ν'
  let e := C.extSide_spins j
  have hc {i k : ℕ} (h : i = k) : Measurable (castField h : TorusField i → TorusField k) := by
    subst k
    exact measurable_id
  have hV : MeasurableSet V := hc e hE
  let hDom := TwoGrad.flowDomain_from_levelLaw hLaw
  obtain ⟨hmB, _, _⟩ := TwoGrad.backwardLaw_marginal hDom hCons b Q M mass g hg 0 (j + 1) h
  let ν := C.extLaw (0 + (j + 1))
  let K := C.stepLawUp 0 (j + 1) h
  have hν {d : ℕ} (hd : d = j + 1) :
      C.extLaw d = (C.extLaw (j + 1)).map (castField (congrArg C.extSide hd.symm)) := by
    subst d
    exact Measure.map_id.symm
  have hνr : ν.restrict V = (ν'.restrict E).map (castField e.symm) := by
    have hh := hν (Nat.zero_add (j + 1))
    change ν = ν'.map (castField e.symm) at hh
    rw [hh, Measure.restrict_map (hc e.symm) hV]
    congr 2
    ext x
    change castField e (castField e.symm x) ∈ E ↔ x ∈ E
    have hback {i k : ℕ} (h : i = k) (x : TorusField k) : castField h (castField h.symm x) = x := by
      subst k
      rfl
    rw [hback]
  have hVE : ν V = ν' E := by
    have hh := congrArg (fun m : Measure _ => m Set.univ) hνr
    change ν.restrict V Set.univ = (ν'.restrict E).map (castField e.symm) Set.univ at hh
    simpa only [Measure.restrict_apply_univ, Measure.map_apply (hc e.symm) MeasurableSet.univ,
      Set.preimage_univ] using hh
  obtain ⟨hτ, hmτ, hmean, hweight⟩ := extended_event_weight hLaw hCons hg (j + 1) h V hV
  refine ⟨hτ, hmτ, hmean.trans hVE, ?_⟩
  change (ν.restrict V).bind K = (C.extLaw 0).withDensity (fun x => ENNReal.ofReal (τ x)) at hweight
  refine Eq.trans ?_ hweight
  rw [hνr]
  change (ν'.restrict E).bind (K ∘ castField e.symm) = _
  ext A hA
  rw [Measure.bind_apply hA (hmB.comp (hc e.symm)).aemeasurable, Measure.bind_apply hA hmB.aemeasurable]
  exact (lintegral_map (f := fun y => K y A) ((Measure.measurable_coe hA).comp hmB) (hc e.symm)).symm

/-- The probability of the event given the spins is a differentiable
multiplier with squared gradient bounded by the score estimate. -/
public theorem scored_event_weight
    (hScore : NoiseScore.Stmt) (hLaw : LevelLawChain.Stmt) (hCons : ChainConsistency.Stmt)
    (b : ℕ) [NeZero b] :
    ∃ K > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] (mass g : ℝ), 0 < g →
      let C := depthChain b Q M mass g
      ∀ (j : ℕ) (hj : j ≤ M) (E : Set (TorusField (C.side j))), MeasurableSet E →
        let ν : Measure (TorusField (C.side j)) := C.extLaw (j + 1)
        ∃ τ : TorusField (C.extSide 0) → ℝ,
          (∀ x, τ x ∈ Set.Icc (0 : ℝ) 1) ∧ Differentiable ℝ (fun x => (τ x : ℂ)) ∧
          (∀ x, ∑ i, ‖partialAt (fun z => (τ z : ℂ)) i x‖ ^ 2 ≤ K / C.extEll (j + 1) ^ 2 * τ x) ∧
          (∫⁻ x, ENNReal.ofReal (τ x) ∂C.extLaw 0) = ν E ∧
          (ν.restrict E).bind (C.spinsLawGiven j hj) =
            (C.extLaw 0).withDensity (fun x => ENNReal.ofReal (τ x)) := by
  obtain ⟨K, hK, hScore⟩ := hScore b
  refine ⟨K, hK, ?_⟩
  intro Q M _ mass g hg C j hj E hE ν
  let h : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  let V := (castField (C.extSide_spins j)) ⁻¹' E
  let I := V.indicator (fun _ => (1 : ℂ))
  let τ (x : TorusField (C.extSide 0)) := (C.forwardLaw 0 (j + 1) h x V).toReal
  have hc {i k : ℕ} (e : i = k) : Measurable (castField e : TorusField i → TorusField k) := by
    subst k
    exact measurable_id
  have hV : MeasurableSet V := hc _ hE
  have hI : Measurable I := measurable_const.indicator hV
  have hIb (x) : ‖I x‖ ≤ 1 := by
    by_cases hx : x ∈ V <;> simp [I, hx]
  have hIe : (fun x => ((‖I x‖ ^ 2 : ℝ) : ℂ)) = I := by
    funext x
    by_cases hx : x ∈ V <;> simp [I, hx]
  have he : C.condExpDown 0 (j + 1) h I = fun x => (τ x : ℂ) :=
    funext fun _ => indicator_integral _ hV
  obtain ⟨hd, hs⟩ := hScore Q M mass g j h I hI ⟨1, hIb⟩
  change Differentiable ℝ (C.condExpDown 0 (j + 1) h I) at hd
  change ∀ x, ∑ i, ‖partialAt (C.condExpDown 0 (j + 1) h I) i x‖ ^ 2 ≤
    K / C.extEll (j + 1) ^ 2 * (C.condExpDown 0 (j + 1) h (fun x => ((‖I x‖ ^ 2 : ℝ) : ℂ)) x).re at hs
  rw [hIe, he] at hs
  rw [he] at hd
  obtain ⟨htr, _, hmean, hweight⟩ := event_weight hLaw hCons hg j hj E hE
  exact ⟨τ, htr, hd, fun x => by simpa only [Complex.ofReal_re] using hs x, hmean, hweight⟩

end Phi44.Proofs.ColField
