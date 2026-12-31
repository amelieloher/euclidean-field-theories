module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import Mathlib.Tactic.Linarith

/-!
# Trials with exterior-measurable endpoints

Local versions of the disk masses give independence for each deterministic family of
separated centres. Freezing the exterior means that the same estimate holds for
centres and endpoints chosen from the exterior noise (Step 1 of the proof of Proposition 9.17).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SizeGrowsProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem indep_regional_compl (hξ : IsWhiteNoise ⊤ ξ P)
    {A B : Set (ℝ × Plane)} (hBA : B ⊆ A) :
    Indep (noiseSigma ξ Aᶜ) (noiseSigma ξ B) P := by
  let R : Bool → Set (ℝ × Plane) := fun i => if i then B else Aᶜ
  have hdis : Disjoint Aᶜ B := disjoint_left.2 fun _ h h' => h (hBA h')
  have h : Pairwise fun i j => spaceTimeMeasure ⊤ (R i ∩ R j) = 0 := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change spaceTimeMeasure ⊤ (Aᶜ ∩ B) = 0
      rw [hdis.inter_eq, measure_empty]
    · change spaceTimeMeasure ⊤ (B ∩ Aᶜ) = 0
      rw [hdis.symm.inter_eq, measure_empty]
    · exact (hij rfl).elim
  have hi : iIndep (fun i => noiseSigma ξ (R i)) P :=
    Foundations.noiseIndependence ⊤ Ω P ξ hξ R h
  have hh : Indep (noiseSigma ξ (R false)) (noiseSigma ξ (R true)) P :=
    hi.indep Bool.false_ne_true
  exact hh

private theorem failure_product {n : ℕ} {m : Fin n → MeasurableSpace Ω}
    (hm : ∀ j, m j ≤ mΩ) (hind : iIndep m P) (E : Fin n → Set Ω)
    (hE : ∀ j, MeasurableSet[m j] (E j)) {p : ℝ}
    (hp : ∀ j, p ≤ P.real (E j)) :
    P.real (⋂ j, (E j)ᶜ) ≤ Real.exp (-(n : ℝ) * p) := by
  rw [measureReal_def, hind.meas_iInter fun j => (hE j).compl, ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _j : Fin n, Real.exp (-p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
      intro j _
      change P.real (E j)ᶜ ≤ _
      rw [measureReal_compl (hm j _ (hE j)), probReal_univ]
      exact (sub_le_sub_left (hp j) 1).trans (by linarith only [Real.add_one_le_exp (-p)])
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, neg_mul, mul_neg]

private theorem freeze_event {H C : MeasurableSpace Ω} (hH : H ≤ mΩ) (hC : C ≤ mΩ)
    (hind : Indep H C P) {E : Set (Ω × Ω)} (hE : MeasurableSet[H.prod C] E)
    {q : ℝ} (hq : 0 ≤ q) (hb : ∀ ω, P.real {ω' | (ω, ω') ∈ E} ≤ q) :
    P.real {ω | (ω, ω) ∈ E} ≤ q := by
  let _ : MeasurableSpace Ω := mΩ
  let f := E.indicator (1 : Ω × Ω → ℝ≥0∞)
  have hf : Measurable[H.prod C] f := by
    let _ : MeasurableSpace (Ω × Ω) := H.prod C
    exact measurable_one.indicator hE
  have hdiag : MeasurableSet {ω | (ω, ω) ∈ E} :=
    ((measurable_id'' hH).prodMk (measurable_id'' hC)) hE
  have hdiagEq : (fun ω => f (ω, ω)) =
      {ω | (ω, ω) ∈ E}.indicator (1 : Ω → ℝ≥0∞) := by
    classical
    funext ω
    simp only [f, indicator_apply, Pi.one_apply, mem_ofPred_eq]
  have h := Removal.lintegral_diagonal hH hC hind hf
  rw [hdiagEq, lintegral_indicator_one hdiag] at h
  have H (ω : Ω) : (∫⁻ ω', f (ω, ω') ∂P) ≤ ENNReal.ofReal q := by
    have hm : MeasurableSet {ω' | (ω, ω') ∈ E} :=
      (measurable_const.prodMk (measurable_id'' hC)) hE
    have he : (fun ω' => f (ω, ω')) =
        {ω' | (ω, ω') ∈ E}.indicator (1 : Ω → ℝ≥0∞) := by
      classical
      funext ω'
      simp only [f, indicator_apply, Pi.one_apply, mem_ofPred_eq]
    rw [he, lintegral_indicator_one hm, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hb ω)
  have hle := h.le.trans (lintegral_mono H)
  rw [lintegral_const, measure_univ, mul_one] at hle
  simpa only [measureReal_def, ENNReal.toReal_ofReal hq] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- A measurable failure event for the trials at the given endpoints. Its sections
use only the middle slab and each individual trial uses only its enlarged disk. -/
theorem disk_trial_failure {η : Mollifier} {d v r t R p : ℝ} {n : ℕ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hrt : r < t)
    (x y : Fin n → Ω → Plane)
    (hx : ∀ j, Measurable[noiseSigma ξ (timeSlab r t)ᶜ] (x j))
    (hy : ∀ j, Measurable[noiseSigma ξ (timeSlab r t)ᶜ] (y j))
    (hsep : ∀ i j ω, i ≠ j → 2 * (R + d / 8) < ‖x i ω - x j ω‖)
    (Q : Plane × Plane → ℝ≥0∞) (hQ : Measurable Q)
    (hprob : ∀ j ω,
      p ≤ P.real {ω' | Q (x j ω, y j ω) ≤
        restrictedMass η d v ξ (Icc (r + 1) (t - 1)) r t
          (Kernel.const Ω (Measure.dirac (x j ω, y j ω))) (Metric.closedBall (x j ω) R) ω'}) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-(n : ℝ) * p) ∧
      ∀ᵐ ω ∂P, ω ∉ B → ∃ j, Q (x j ω, y j ω) ≤
        restrictedMass η d v ξ (Icc (r + 1) (t - 1)) r t
          (Kernel.const Ω (Measure.dirac (x j ω, y j ω))) (Metric.closedBall (x j ω) R) ω := by
  classical
  let I := Icc (r + 1) (t - 1)
  let J := I ∩ Icc r t
  let H := noiseSigma ξ (timeSlab r t)ᶜ
  let C := noiseSigma ξ (J ×ˢ (univ : Set Plane))
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hC : C ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hind : Indep H C P := indep_regional_compl hξ.toIsWhiteNoise fun _ h => ⟨h.1.2, h.2⟩
  obtain ⟨g, hg, hEq, hgc⟩ := Foundations.diskMassLocality η d v ⊤ hd hv le_top
    Ω P ξ hξ I measurableSet_Icc r t hrt R
  let V (j : Fin n) (ω ω' : Ω) := g ((x j ω, (x j ω, y j ω)), ω')
  let B : Set (Ω × Ω) := {w | ∀ j, V j w.1 w.2 < Q (x j w.1, y j w.1)}
  have hm (j : Fin n) : Measurable[H.prod C] (fun w : Ω × Ω => V j w.1 w.2) :=
    hg.comp ((((hx j).prodMk ((hx j).prodMk (hy j))).comp measurable_fst).prodMk measurable_snd)
  have hB : MeasurableSet[H.prod C] B := by
    rw [show B = ⋂ j, {w : Ω × Ω | V j w.1 w.2 < Q (x j w.1, y j w.1)} by
      ext w
      simp only [B, mem_ofPred_eq, mem_iInter]]
    exact MeasurableSet.iInter fun j => measurableSet_lt (hm j)
      ((hQ.comp ((hx j).prodMk (hy j))).comp measurable_fst)
  let D : Set Ω := {ω | (ω, ω) ∈ B}
  have hD : MeasurableSet D := ((measurable_id'' hH).prodMk (measurable_id'' hC)) hB
  refine ⟨D, hD, freeze_event hH hC hind hB (Real.exp_pos _).le ?_, ?_⟩
  · intro ω
    choose gc hgm hge using hgc
    let U (j : Fin n) := {w : ℝ × Plane | w.1 ∈ J ∧ ‖w.2 - x j ω‖ ≤ R + d / 8}
    let E (j : Fin n) := {ω' | Q (x j ω, y j ω) ≤ gc (x j ω) ((x j ω, y j ω), ω')}
    have hu : Pairwise (fun i j => spaceTimeMeasure ⊤ (U i ∩ U j) = 0) := by
      intro i j hij
      have dis : Disjoint (U i) (U j) := by
        refine disjoint_left.2 fun w hi hj => ?_
        have hdist := dist_triangle (x i ω) w.2 (x j ω)
        simp only [dist_eq_norm] at hdist
        rw [norm_sub_rev (x i ω) w.2] at hdist
        exact (not_lt_of_ge (by linarith only [hdist, hi.2, hj.2])) (hsep i j ω hij)
      rw [dis.inter_eq, measure_empty]
    have hEm (j : Fin n) : MeasurableSet[noiseSigma ξ (U j)] (E j) := by
      have hm' := hgm (x j ω)
      change Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
        (noiseSigma ξ {w : ℝ × Plane | w.1 ∈ J ∧ torusNorm ⊤ (w.2 - x j ω) ≤ R + d / 8})]
        (gc (x j ω)) at hm'
      have hsub : {w : ℝ × Plane | w.1 ∈ J ∧ torusNorm ⊤ (w.2 - x j ω) ≤ R + d / 8} ⊆ U j := by
        intro w hw
        exact ⟨hw.1, (torusNorm_top _).symm ▸ hw.2⟩
      exact (Foundations.Regional.noiseSigma_mono (ξ := ξ) hsub) _
        (measurableSet_le measurable_const (hm'.comp (measurable_const.prodMk measurable_id)))
    have hEV (j : Fin n) :
        (fun ω' => V j ω ω') =ᵐ[P] fun ω' => gc (x j ω) ((x j ω, y j ω), ω') := by
      filter_upwards [hge (x j ω) (Kernel.const Ω (Measure.dirac (x j ω, y j ω)))
        inferInstance] with ω' he
      simpa only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure, V] using he
    have hEp (j : Fin n) : p ≤ P.real (E j) := by
      have he := hEq (Kernel.const Ω (Measure.dirac (x j ω, (x j ω, y j ω)))) inferInstance
      have he' : {ω' | Q (x j ω, y j ω) ≤
            restrictedMass η d v ξ I r t (Kernel.const Ω (Measure.dirac (x j ω, y j ω)))
              (Metric.closedBall (x j ω) R) ω'} =ᵐ[P] E j := by
        filter_upwards [he, hEV j] with ω' heω hV
        have hEq' : V j ω ω' =
            restrictedMass η d v ξ I r t (Kernel.const Ω (Measure.dirac (x j ω, y j ω)))
              (Metric.closedBall (x j ω) R) ω' := by
          simpa only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure, V, restrictedMass,
            lintegral_dirac] using heω
        change (_ ≤ _) = (Q (x j ω, y j ω) ≤ gc (x j ω) ((x j ω, y j ω), ω'))
        rw [← hEq', hV]
      exact (hprob j ω).trans_eq (measureReal_congr he')
    have he : {ω' | (ω, ω') ∈ B} =ᵐ[P] ⋂ j, (E j)ᶜ := by
      filter_upwards [ae_all_iff.2 hEV] with ω' heω
      simp only [B, E, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_le, heω]
    rw [measureReal_congr he]
    exact failure_product (fun _ => Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
      (Foundations.noiseIndependence ⊤ Ω P ξ hξ.toIsWhiteNoise U hu) E hEm hEp
  · have hEV (j : Fin n) : ∀ᵐ ω ∂P, V j ω ω =
        restrictedMass η d v ξ I r t (Kernel.const Ω (Measure.dirac (x j ω, y j ω)))
          (Metric.closedBall (x j ω) R) ω := by
      have hxy := ((hx j).prodMk ((hx j).prodMk (hy j))).mono hH le_rfl
      let ν := Kernel.deterministic (fun ω => (x j ω, (x j ω, y j ω))) hxy
      filter_upwards [hEq ν inferInstance] with ω he
      simpa only [ν, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure, V, restrictedMass,
        Kernel.const_apply, lintegral_dirac] using he
    filter_upwards [ae_all_iff.2 hEV] with ω he hn
    simpa only [D, B, mem_ofPred_eq, not_forall, not_lt, he] using hn

end KPZ.SizeGrowsProof
