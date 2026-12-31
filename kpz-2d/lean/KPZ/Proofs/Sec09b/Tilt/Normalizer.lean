module

public import KPZ.Proofs.Sec09b.Tilt.Removal
import KPZ.Proofs.Sec09b.OneInterval
import KPZ.Proofs.Sec09b.OneInterval.Weights
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.SampledPath.Increments

/-!
# The interval normalizer and the posterior endpoint law

The restored mass identity and the path law in Section 9.4 give
the corresponding statements for log masses and endpoint tests.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

open Foundations.Measurability
open OneIntervalProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v : ℝ}

public noncomputable abbrev restoredNormalizer (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (t a b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂intervalPrior η d v ξ t a b ω

public theorem restored_log_mass (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s γ : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n) :
    let t : ℝ := n * s
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    ∀ᵐ ω ∂P, restoredNormalizer η d v ξ t a b ω ≠ 0 ∧
      restoredNormalizer η d v ξ t a b ω ≠ ⊤ ∧
      intervalTilt η d v ξ γ t a b ω =
        logMass η d v ξ t (endsRemovedSet t a b) ω -
          logMass η d v ξ t (intervalFreeSet t a b) ω - γ * s := by
  intro t a b
  have ht : 0 < t := mul_pos (Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)) (by linarith)
  have hs' : b - a = s := by dsimp [a, b]; ring
  let E := endsRemovedSet t a b
  let F := intervalFreeSet t a b
  let M := mass η d v ξ E 0 t (fixedEnds : Kernel Ω (Plane × Plane))
  let N := mass η d v ξ F 0 t (fixedEnds : Kernel Ω (Plane × Plane))
  obtain ⟨_, hMpos, hMfin, _⟩ := Rough.det_mass_facts (η := η)
    hd hv le_top hξ.toIsWhiteNoise (measurableEndsRemoved t a b) ht (0, 0)
  obtain ⟨_, hNpos, hNfin, _⟩ := Rough.det_mass_facts (η := η)
    hd hv le_top hξ.toIsWhiteNoise ((measurableEndsRemoved t a b).diff (measurableSet_Icc (a := a) (b := b))) ht (0, 0)
  have hmass := (intervalDecomposition η d v hd hv Ω P ξ hξ s hs n j hj).2.1
  filter_upwards [hMfin, hNfin, hmass] with ω hM hN hmul
  let Z := restoredNormalizer η d v ξ t a b ω
  have hm : M ω = N ω * Z := hmul
  have hZ₀ : Z ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    exact (hMpos ω).ne' hm
  have hZf : Z ≠ ⊤ := by
    intro hz
    rw [hz, ENNReal.mul_top (show N ω ≠ 0 from (hNpos ω).ne')] at hm
    exact hM hm
  refine ⟨hZ₀, hZf, ?_⟩
  have hNreal : (N ω).toReal ≠ 0 := (ENNReal.toReal_pos (hNpos ω).ne' hN).ne'
  have hZreal : Z.toReal ≠ 0 := (ENNReal.toReal_pos hZ₀ hZf).ne'
  change Real.log Z.toReal - γ * (b - a) =
      Real.log (M ω).toReal - Real.log (N ω).toReal - γ * s
  rw [hs', hm, ENNReal.toReal_mul, Real.log_mul hNreal hZreal]
  ring

public theorem intervalTilt_aemeasurable (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s γ : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n) :
    AEMeasurable (intervalTilt η d v ξ γ (n * s) (j * s) ((j + 1) * s)) P := by
  let t : ℝ := n * s
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  have ht : 0 < t := mul_pos (Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)) (by linarith)
  have hE := measurableEndsRemoved t a b
  have hm {I : Set ℝ} (hI : MeasurableSet I) : Measurable (logMass η d v ξ t I) :=
    (ENNReal.measurable_toReal.comp
      (Rough.det_mass_facts hd hv le_top hξ.toIsWhiteNoise hI ht (0, 0)).1).log
  refine (((hm hE).sub (hm (hE.diff (measurableSet_Icc (a := a) (b := b))))).sub_const (γ * s)).aemeasurable.congr ?_
  exact (restored_log_mass hξ hd hv hs (γ := γ) hj).mono fun _ h => h.2.2.symm

public theorem posterior_endpoints_lintegral (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n)
    {G : (Plane × Plane) × Ω → ℝ≥0∞} (hG : Measurable G) :
    let t : ℝ := n * s
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    (∫⁻ q, G ((q.2 a, q.2 b), q.1)
        ∂sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t fixedEnds) =
      ∫⁻ ω, ((∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω * G (z, ω)
        ∂intervalPrior η d v ξ t a b ω) / restoredNormalizer η d v ξ t a b ω) ∂P := by
  intro t a b
  have hab : a < b := by dsimp [a, b]; linarith
  let Φ (q : Ω × Path) := G ((q.2 a, q.2 b), q.1)
  have hΦ : Measurable Φ := hG.comp (((ContinuousMap.measurable_eval a).comp
    measurable_snd).prodMk ((ContinuousMap.measurable_eval b).comp measurable_snd) |>.prodMk
    measurable_fst)
  have he := (intervalDecomposition η d v hd hv Ω P ξ hξ s hs n j hj).2.2 Φ hΦ
  have hclamp (q : Ω × Path) : Φ (q.1, Path.clamp a b q.2) = Φ q := by
    dsimp only [Φ]
    rw [Foundations.FeynmanKac.clamp_apply_of_mem q.2 le_rfl hab.le,
      Foundations.FeynmanKac.clamp_apply_of_mem q.2 hab.le le_rfl]
  calc
    _ = ∫⁻ q, Φ (q.1, Path.clamp a b q.2)
          ∂sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t fixedEnds :=
      lintegral_congr fun q => (hclamp q).symm
    _ = _ := he.trans ?_
  refine lintegral_congr fun ω => congrArg (· / restoredNormalizer η d v ξ t a b ω)
    (lintegral_congr fun z => ?_)
  have hw : Measurable (fun X => ENNReal.ofReal
      (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_weight_path η hd hv (by simp)
      hξ.measurable_uncurry (measurableSet_Icc.inter measurableSet_Icc)
      ((Metric.isBounded_Icc a b).subset inter_subset_right) ω)
  change (∫⁻ X, Φ (ω, X) * ENNReal.ofReal
    (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω) ∂bridge a b z.1 z.2) =
    twoEndedMass η d v ξ a b z.1 z.2 ω * G (z, ω)
  rw [twoEndedMass_eq, mul_comm (∫⁻ X, _ ∂bridge a b z.1 z.2) (G (z, ω)),
    ← lintegral_const_mul _ hw]
  exact lintegral_congr_ae ((KPZ.SampledPath.bridge_ae_ends hab z.1 z.2).mono fun X hX => by
    simp only [Φ, hX.1, hX.2])

end KPZ.TiltProof
