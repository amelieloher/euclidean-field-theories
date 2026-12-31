module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Sec09b.Tilt.Independent
import KPZ.Proofs.Sec09b.Tilt.Locality
import KPZ.Proofs.Sec09b.OneInterval
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Measure.GiryMonad
import KPZ.Proofs.Common.Independence

/-!
# The independent prior of the interval endpoints

The prior is replaced on a null set by a probability kernel measurable for
the outside noise. The height is evaluated using its middle-noise version.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v a b t : ℝ}

omit [IsProbabilityMeasure P] in
private theorem probability_prior_kernel {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (prior : Ω → Measure (Plane × Plane))
    (hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (prior ω))
    (hversion : ∃ κ : Ω → Measure (Plane × Plane),
      (∀ B : Set (Plane × Plane), MeasurableSet B → Measurable[H] fun ω => κ ω B) ∧
        ∀ᵐ ω ∂P, prior ω = κ ω) :
    ∃ κ : @Kernel Ω (Plane × Plane) mΩ inferInstance,
      IsMarkovKernel κ ∧ (∀ B : Set (Plane × Plane), MeasurableSet B →
        Measurable[H] fun ω => κ ω B) ∧ ∀ᵐ ω ∂P, prior ω = κ ω := by
  classical
  let : MeasurableSpace Ω := mΩ
  obtain ⟨κ, hκ, heq⟩ := hversion
  let S := {ω | κ ω univ = 1}
  have hS : MeasurableSet[H] S := measurableSet_eq_fun (hκ univ MeasurableSet.univ) measurable_const
  let K (ω : Ω) : Measure (Plane × Plane) := if ω ∈ S then κ ω else Measure.dirac (0, 0)
  have hK (B : Set (Plane × Plane)) (hB : MeasurableSet B) : Measurable[H] fun ω => K ω B := by
    have heq : (fun ω => K ω B) = S.piecewise (fun ω => κ ω B) (fun _ => Measure.dirac (0, 0) B) := by
      funext ω
      by_cases hw : ω ∈ S <;> simp only [K, piecewise, hw, ite_true, ite_false]
    rw [heq]
    exact (hκ B hB).piecewise hS measurable_const
  let ν : @Kernel Ω (Plane × Plane) mΩ inferInstance :=
    ⟨K, Measure.measurable_measure.2 fun B hB => (hK B hB).mono hH le_rfl⟩
  refine ⟨ν, ⟨fun ω => ⟨?_⟩⟩, hK, ?_⟩
  · change K ω univ = 1
    by_cases h : ω ∈ S
    · simpa only [K, ite_eq_left h] using (show κ ω univ = 1 from h)
    · dsimp only [K]
      rw [ite_eq_right h, measure_univ]
  · filter_upwards [hprob, heq] with ω hp he
    have hh : ω ∈ S := by
      change κ ω univ = 1
      rw [← he]
      exact hp.measure_univ
    change prior ω = K ω
    dsimp only [K]
    rw [ite_eq_left hh, he]

public theorem lintegral_prior_height_le (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b t : ℝ} (hab : a + 2 ≤ b)
    (hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (intervalPrior η d v ξ t a b ω))
    (hversion : ∃ κ : Ω → Measure (Plane × Plane),
      (∀ B : Set (Plane × Plane), MeasurableSet B →
        Measurable[offSlabSigma ξ a b] fun ω => κ ω B) ∧
      ∀ᵐ ω ∂P, intervalPrior η d v ξ t a b ω = κ ω)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {L : ℝ≥0∞}
    (hL : ∀ x y, (∫⁻ ω, φ (twoEndedHeight η d v ξ a b x y ω) ∂P) ≤ L) :
    (∫⁻ ω, ∫⁻ z, φ (twoEndedHeight η d v ξ a b z.1 z.2 ω)
        ∂intervalPrior η d v ξ t a b ω ∂P) ≤ L := by
  let J := Ioo (a + 1) (b - 1) ×ˢ (univ : Set Plane)
  have hJ := Foundations.Regional.noiseSigma_le (R := J) hξ.toIsWhiteNoise
  have hH := Foundations.Regional.noiseSigma_le (R := (timeSlab a b)ᶜ) hξ.toIsWhiteNoise
  have hsub : J ⊆ timeSlab a b := by
    intro q hq
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> linarith [hq.1.1, hq.1.2]
  have hi : Indep (noiseSigma ξ J) (offSlabSigma ξ a b) P := by
    apply KPZ.indep_noiseSigma hξ.toIsWhiteNoise
    rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hsub),
      measure_empty]
  obtain ⟨G, hG, heq⟩ := regional_intervalHeight (η := η) hd hv hξ hab
  obtain ⟨κ, hκ, hmκ, hae⟩ := probability_prior_kernel hH _ hprob hversion
  have hk := lintegral_independent_kernel hJ hH hi κ hmκ
    (f := fun q : Ω × (Plane × Plane) => φ (G (q.2, q.1))) (hφ.comp (hG.comp measurable_swap))
  have hfix (z : Plane × Plane) :
      ∀ᵐ ω ∂P, G (z, ω) = twoEndedHeight η d v ξ a b z.1 z.2 ω := by
    filter_upwards [heq (Kernel.const Ω (Measure.dirac z)) inferInstance] with ω hω
    rw [Kernel.const_apply] at hω
    exact (ae_dirac_iff (measurableSet_eq_fun
      (hG.comp measurable_prodMk_right)
      ((measurable_intervalHeight hd hv hξ.toIsWhiteNoise hab).comp measurable_prodMk_right))).mp hω
  calc
    _ = ∫⁻ ω, ∫⁻ z, φ (G (z, ω)) ∂κ ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hae, heq κ hκ] with ω hω he
      rw [hω]
      exact lintegral_congr_ae (he.mono fun z hz => congrArg φ hz.symm)
    _ = _ := hk
    _ ≤ L := by
      have hh (z : Plane × Plane) : (∫⁻ ω, φ (G (z, ω)) ∂P) ≤ L :=
        (lintegral_congr_ae ((hfix z).mono fun _ hz => congrArg φ hz)).trans_le (hL z.1 z.2)
      exact (lintegral_mono hh).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

end KPZ.TiltProof
