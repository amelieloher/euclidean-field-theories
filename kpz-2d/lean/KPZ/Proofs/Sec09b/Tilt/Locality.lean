module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Locality.Bridge
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sanity

/-!
# The heights used in the interval estimates

The middle height uses only noise in the open unit-trimmed interval.
Dropping the two boundary points preserves the time profiles and the masses.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

open Foundations.Measurability Foundations.Regional

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v a b : ℝ}

public theorem measurable_intervalHeight (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) (hab : a + 2 ≤ b) :
    Measurable (fun z : (Plane × Plane) × Ω => twoEndedHeight η d v ξ a b z.1.1 z.1.2 z.2) := by
  have h := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab
  exact measurable_uncurry_of_continuous_of_measurable h.2.2.2 (fun z => h.2.1 z.1 z.2)

public theorem regional_intervalHeight (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hab : a + 2 ≤ b) :
    ∃ G : (Plane × Plane) × Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
        (noiseSigma ξ (Ioo (a + 1) (b - 1) ×ˢ univ))] G ∧
      ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
        ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω, G (z, ω) = twoEndedHeight η d v ξ a b z.1 z.2 ω := by
  let I := Ioo (a + 1) (b - 1)
  let J := I ∩ Icc a b
  let K := Icc (a + 1) (b - 1) ∩ Icc a b
  have hab' : a < b := by linarith
  obtain ⟨W, hW, _, heq⟩ := Foundations.bridgeWeightLocality η d v ⊤ hd hv le_top Ω P ξ hξ
    I measurableSet_Ioo a b hab' (fun _ => univ) (fun _ => isClosed_univ)
  have hsub : {p : ℝ × Plane | p.1 ∈ J ∧
      ∃ c ∈ (univ : Set Plane), torusNorm ⊤ (p.2 - c) ≤ d / 8} ⊆ I ×ˢ univ :=
    fun p hp => ⟨hp.1.1, mem_univ p.2⟩
  have hW' : Measurable[(inferInstance : MeasurableSpace Path).prod
      (noiseSigma ξ (I ×ˢ univ))] W :=
    hW.comp (measurable_fst.prodMk (measurable_snd.mono le_rfl (noiseSigma_mono hsub)))
  let G (q : (Plane × Plane) × Ω) :=
    Real.log ((∫⁻ X, W (X, q.2) ∂bridge a b q.1.1 q.1.2).toReal)
  refine ⟨G, ?_, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ (I ×ˢ univ)
    have h := measurable_lintegral_bridge a b (hW'.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (ENNReal.measurable_toReal.comp h).log
  · intro ν hν
    have hJK : J =ᵐ[volume] K := by
      filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := a + 1) (b := b - 1)]
        with r hr
      exact propext (and_congr (eq_iff_iff.mp hr) Iff.rfl)
    have hJfin : volume J < ⊤ := (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
    have hKfin : volume K < ⊤ := (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
    have he := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ
      hξ.toIsWhiteNoise a b hab).1
    filter_upwards [heq ν hν, he] with ω hω hmass
    filter_upwards [hω] with z hz
    have hw : (fun X => W (X, ω)) =ᵐ[bridge a b z.1 z.2]
        fun X => ENNReal.ofReal (weight η d v ξ K X ω) := by
      filter_upwards [hz] with X hX
      have hw : W (X, ω) = ENNReal.ofReal (weight η d v ξ J X ω) := by
        simpa only [mem_univ, implies_true, ofPred_true, indicator_univ] using hX
      rw [hw, Foundations.Additivity.weight_eq_of_ae η hd hv (by simp)
        (measurableSet_Ioo.inter measurableSet_Icc) (measurableSet_Icc.inter measurableSet_Icc)
        hJfin hKfin hJK]
    change Real.log ((∫⁻ X, W (X, ω) ∂bridge a b z.1 z.2).toReal) = _
    rw [lintegral_congr_ae hw, ← twoEndedMass_eq, hmass,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

omit mΩ in
public theorem measurableSet_displacement {m : MeasurableSpace Ω} (a b k : ℝ) :
    MeasurableSet[m.prod inferInstance]
      {q : Ω × Path | ∃ r ∈ Icc a b, k < ‖q.2 r - q.2 a‖} := by
  have hopen : IsOpen {X : Path | ∃ r ∈ Icc a b, k < ‖X r - X a‖} := by
    have heq : {X : Path | ∃ r ∈ Icc a b, k < ‖X r - X a‖} =
        ⋃ r ∈ Icc a b, {X : Path | k < ‖X r - X a‖} := by
      ext X
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact isOpen_biUnion fun r _ =>
      isOpen_lt continuous_const ((continuous_eval_const r).sub
        (continuous_eval_const a)).norm
  exact measurable_snd hopen.measurableSet

end KPZ.TiltProof
