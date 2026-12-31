module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurable versions for the three slabs and the confined trials
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

omit mΩ in
theorem concentration_regional_mono {R R' : Set (ℝ × Plane)} (h : R ⊆ R') :
    noiseSigma ξ R ≤ noiseSigma ξ R' :=
  Foundations.Regional.noiseSigma_mono h

omit [IsProbabilityMeasure P] in
theorem concentration_regional_le {R : Set (ℝ × Plane)} (hξ : IsWhiteNoise ⊤ ξ P) :
    noiseSigma ξ R ≤ mΩ :=
  Foundations.Regional.noiseSigma_le hξ

private theorem confinement_weight_measurable (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s < t)
    {B : Set Plane} (hB : IsClosed B) :
    let I := Icc (s + 1) (t - 1)
    Measurable (fun p : Path × Ω => {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}.indicator
      (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X p.2)) p.1) := by
  dsimp only
  let J := Icc (s + 1) (t - 1) ∩ Icc s t
  let T := {X : Path | ∀ r ∈ J, X r ∈ B}
  have hw := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2
    J (measurableSet_Icc.inter measurableSet_Icc)).1
      (isCompact_Icc.isBounded.subset inter_subset_right)
  have hT : MeasurableSet T :=
    (isClosed_setOf_mem_tube J (fun _ => B) (fun _ => hB)).measurableSet
  have hh := hw.ennreal_ofReal.indicator (measurable_fst hT)
  convert hh using 1
  funext p
  change T.indicator _ p.1 = (Prod.fst ⁻¹' T).indicator _ p
  classical
  rw [indicator_apply, indicator_apply]
  rfl

theorem concentration_local_mass (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s < t)
    (B : Set Plane) (hB : IsClosed B) :
    let I := Icc (s + 1) (t - 1)
    let R := {p : ℝ × Plane | p.1 ∈ I ∩ Icc s t ∧ ∃ x ∈ B, ‖p.2 - x‖ ≤ d / 8}
    ∃ G : ((Fin 2 → Plane) × Ω) → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace (Fin 2 → Plane)).prod (noiseSigma ξ R)] G ∧
      ∀ z, (fun ω => G (z, ω)) =ᵐ[P] fun ω =>
        restrictedMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (z 0, z 1))) B ω := by
  dsimp only
  let I := Icc (s + 1) (t - 1)
  obtain ⟨G, hG, hEq⟩ := Foundations.locality η d v ⊤ hd hv le_top
    Ω P ξ hξ I measurableSet_Icc s t hst (fun _ => B) (fun _ => hB)
  let e : (Fin 2 → Plane) ≃ᵐ Plane × Plane := MeasurableEquiv.finTwoArrow
  refine ⟨fun p => G (e p.1, p.2), ?_, fun z => ?_⟩
  · rw [show {p : ℝ × Plane | p.1 ∈ I ∩ Icc s t ∧ ∃ x ∈ B, ‖p.2 - x‖ ≤ d / 8} =
        {p : ℝ × Plane | p.1 ∈ I ∩ Icc s t ∧ ∃ x ∈ B, torusNorm ⊤ (p.2 - x) ≤ d / 8} by
          simp only [torusNorm_top]]
    exact hG.comp ((e.measurable.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hEq (Kernel.const Ω (Measure.dirac (z 0, z 1))) inferInstance] with ω hω
    change G ((z 0, z 1), ω) = restrictedMass η d v ξ I s t
      (Kernel.const Ω (Measure.dirac (z 0, z 1))) B ω
    simpa only [Kernel.const_apply, lintegral_dirac, tubeMass, restrictedMass] using hω.symm

theorem concentration_mass_joint (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s < t)
    (B : Set Plane) (hB : IsClosed B) :
    let I := Icc (s + 1) (t - 1)
    Measurable (fun p : (Fin 2 → Plane) × Ω =>
      restrictedMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (p.1 0, p.1 1))) B p.2) := by
  dsimp only
  have hw := confinement_weight_measurable (η := η) hξ hd hv hst hB
  have hb := (Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).1
  let L : Kernel ((Fin 2 → Plane) × Ω) Path := (bridgeKernel s t).comap
    (fun p : (Fin 2 → Plane) × Ω => (p.1 0, p.1 1))
    (((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 1).comp measurable_fst))
  let : IsMarkovKernel L := by dsimp [L]; infer_instance
  have h := (hw.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
    (κ := L)
  convert h using 1
  funext p
  simp only [restrictedMass, Kernel.const_apply, lintegral_dirac, L, Kernel.comap_apply, hb, Function.comp_apply]

theorem concentration_local_height (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s + 2 ≤ t) :
    let I := Icc (s + 1) (t - 1)
    ∃ G : ((Fin 2 → Plane) × Ω) → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin 2 → Plane)).prod
        (noiseSigma ξ (I ×ˢ univ))] G ∧
      ∀ z, (fun ω => G (z, ω)) =ᵐ[P] twoEndedHeight η d v ξ s t (z 0) (z 1) := by
  let I := Icc (s + 1) (t - 1)
  have ht : s < t := by linarith
  obtain ⟨G, hG, hEq⟩ := concentration_local_mass (η := η) hξ hd hv ht univ isClosed_univ
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise s t hst).1
  refine ⟨fun p => Real.log (G p).toReal, ?_, ?_⟩
  · refine (hG.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (concentration_regional_mono ?_))) le_rfl).ennreal_toReal.log
    intro p hp
    exact ⟨hp.1.1, mem_univ _⟩
  · intro z
    filter_upwards [hEq z, hm] with ω he hω
    have hh : restrictedMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (z 0, z 1))) univ ω =
        twoEndedMass η d v ξ s t (z 0) (z 1) ω := by
      simp only [restrictedMass, twoEndedMass, I, mass, show {X : Path | ∀ r ∈ I ∩ Icc s t,
        X r ∈ (univ : Set Plane)} = univ by simp, indicator_univ]
    rw [he, hh, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end KPZ
