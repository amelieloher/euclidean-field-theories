module

public import KPZ.Proofs.Sec09a.SizeGrows.DiskTrials
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# Second moment for the first trial

The unrestricted middle height at a pair chosen by the exterior has the same
second moment about the velocity as at fixed endpoints. This is the fallback
used in Step 1 of the proof of Proposition 9.17.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SizeGrowsProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem shear_map (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (r : ℝ) {s : ℝ} (hs : 2 ≤ s) (x y : Plane) :
    P.map (twoEndedHeight η d v ξ r (r + s) x y) =
      P.map (twoEndedHeight η d v ξ 0 s 0 0) := by
  let α : Plane := s⁻¹ • (y - x)
  have hy : x + s • α = y := by
    dsimp only [α]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : s ≠ 0), one_smul, add_sub_cancel]
  have h := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ x α r 1
    (fun _ => 0) (fun _ => s) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa only [zero_add] using hs)).1
  simp only [zero_add, zero_smul, add_zero, hy, add_comm s r] at h
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    r (r + s) (by linarith)).2.1 x y
  have hm' := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    0 s (by simpa only [zero_add] using hs)).2.1 0 0
  have hh := congrArg (Measure.map fun a : Fin 1 → ℝ => a 0) h
  rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hm),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hm')] at hh
  exact hh

private theorem lintegral_random_height_sq
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (r : ℝ) {s : ℝ} (hs : 2 ≤ s) (a : ℝ) (x y : Ω → Plane)
    (hx : Measurable[noiseSigma ξ (timeSlab r (r + s))ᶜ] x)
    (hy : Measurable[noiseSigma ξ (timeSlab r (r + s))ᶜ] y) :
    let Z (ω : Ω) := twoEndedHeight η d v ξ r (r + s) (x ω) (y ω) ω - a
    AEMeasurable Z P ∧
      (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) =
        ∫⁻ ω, ENNReal.ofReal ((twoEndedHeight η d v ξ 0 s 0 0 ω - a) ^ 2) ∂P := by
  let I := Icc (r + 1) (r + s - 1)
  let H := noiseSigma ξ (timeSlab r (r + s))ᶜ
  let C := noiseSigma ξ ((I ∩ Icc r (r + s)) ×ˢ (univ : Set Plane))
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hC : C ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hind : Indep H C P := indep_regional_compl hξ.toIsWhiteNoise fun _ h => ⟨h.1.2, h.2⟩
  obtain ⟨g, hg, he⟩ := Foundations.locality η d v ⊤ hd hv le_top Ω P ξ hξ
    I measurableSet_Icc r (r + s) (by linarith) (fun _ => univ) (fun _ => isClosed_univ)
  have hgC : Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod C] g :=
    hg.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Foundations.Regional.noiseSigma_mono
      fun _ h => ⟨h.1, mem_univ _⟩))) le_rfl
  have hF := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
    r (r + s) (by linarith)
  have hgHeight (X Y : Ω → Plane) (hm : Measurable (fun ω => (X ω, Y ω))) :
      (fun ω => Real.log (g ((X ω, Y ω), ω)).toReal - a) =ᵐ[P]
        fun ω => twoEndedHeight η d v ξ r (r + s) (X ω) (Y ω) ω - a := by
    let ν := Kernel.deterministic (fun ω => (X ω, Y ω)) hm
    filter_upwards [he ν inferInstance, hF.1] with ω hω hmass
    have hgEq : g ((X ω, Y ω), ω) = twoEndedMass η d v ξ r (r + s) (X ω) (Y ω) ω := by
      simpa only [ν, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure, tubeMass,
        Kernel.const_apply, lintegral_dirac, twoEndedMass, mass, mem_univ, implies_true,
        ofPred_true, indicator_univ] using hω.symm
    rw [hgEq, hmass, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  let M (w : Ω × Ω) := Real.log (g ((x w.1, y w.1), w.2)).toReal - a
  have hM : Measurable[H.prod C] M :=
    (hgC.comp ((((hx.prodMk hy).comp measurable_fst).prodMk measurable_snd))).ennreal_toReal.log.sub_const _
  have hM2 : Measurable[H.prod C] (fun w => ENNReal.ofReal (M w ^ 2)) :=
    (hM.pow_const 2).ennreal_ofReal
  have hEq := hgHeight x y ((hx.prodMk hy).mono hH le_rfl)
  dsimp only
  refine ⟨(hM.comp ((measurable_id'' hH).prodMk (measurable_id'' hC))).aemeasurable.congr hEq, ?_⟩
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (M (ω, ω) ^ 2) ∂P :=
      lintegral_congr_ae (hEq.symm.mono fun _ h => congrArg (fun z : ℝ => ENNReal.ofReal (z ^ 2)) h)
    _ = ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (M (ω, ω') ^ 2) ∂P ∂P :=
      Removal.lintegral_diagonal hH hC hind hM2
    _ = _ := by
      have hsec (ω : Ω) :
          (∫⁻ ω', ENNReal.ofReal (M (ω, ω') ^ 2) ∂P) =
            ∫⁻ ω', ENNReal.ofReal ((twoEndedHeight η d v ξ 0 s 0 0 ω' - a) ^ 2) ∂P := by
        have h1 := hgHeight (fun _ => x ω) (fun _ => y ω) measurable_const
        have h2 := shear_map (η := η) hξ.toIsWhiteNoise hd hv r hs (x ω) (y ω)
        have hm₀ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
          0 s (by linarith)).2.1 0 0
        let f (z : ℝ) := ENNReal.ofReal ((z - a) ^ 2)
        have hf : Measurable f := ((measurable_id.sub_const _).pow_const _).ennreal_ofReal
        calc
          _ = ∫⁻ ω', f (twoEndedHeight η d v ξ r (r + s) (x ω) (y ω) ω') ∂P :=
            lintegral_congr_ae (h1.mono fun _ h => congrArg (fun z : ℝ => ENNReal.ofReal (z ^ 2)) h)
          _ = ∫⁻ z, f z ∂P.map (twoEndedHeight η d v ξ r (r + s) (x ω) (y ω)) :=
            (lintegral_map hf (hF.2.1 _ _)).symm
          _ = _ := by rw [h2, lintegral_map hf hm₀]
      simp only [hsec, lintegral_const, measure_univ, mul_one]

/-- The fallback at exterior-measurable endpoints has the same centred second
moment as a height of duration `s` at fixed endpoints. -/
theorem random_height_sq (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (r : ℝ) {s : ℝ} (hs : 2 ≤ s) (a : ℝ) (x y : Ω → Plane)
    (hx : Measurable[noiseSigma ξ (timeSlab r (r + s))ᶜ] x)
    (hy : Measurable[noiseSigma ξ (timeSlab r (r + s))ᶜ] y) :
    let Z (ω : Ω) := twoEndedHeight η d v ξ r (r + s) (x ω) (y ω) ω - a
    MemLp Z 2 P ∧
      (∫ ω, Z ω ^ 2 ∂P) =
        ∫ ω, (twoEndedHeight η d v ξ 0 s 0 0 ω - a) ^ 2 ∂P := by
  intro Z
  obtain ⟨hm, he⟩ := lintegral_random_height_sq (η := η) hξ hd hv r hs a x y hx hy
  let Y (ω : Ω) := twoEndedHeight η d v ξ 0 s 0 0 ω - a
  have hY : MemLp Y 2 P :=
    (Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      0 s (by linarith) 0 0 2 (by simp)).sub (memLp_const a)
  have hZ : Integrable (fun ω => Z ω ^ 2) P := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω => sq_nonneg (Z ω))).2 ?_⟩
    change (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) < ∞
    rw [he]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg (Y ω))).1
      hY.integrable_sq.hasFiniteIntegral
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hZ, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (Z ω)) hZ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (Y ω))
      hY.integrable_sq.aestronglyMeasurable, he]

end KPZ.SizeGrowsProof
