module

public import KPZ.Proofs.Sec09a.Concentration.Regional
import KPZ.Proofs.Sec09a.Concentration.Crossing
import KPZ.Proofs.Sec09a.Concentration.Geometry
import KPZ.Proofs.Sec09a.Concentration.Selection
import KPZ.Proofs.Sec09a.Concentration.Trials
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A random set of pairs with a high middle crossing

Selection of the pairs in the proof of Lemma 9.8. The selection uses the union of good
pairs in the successful disks.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem normalized_restrict (B : Set (Fin 2 → Plane)) (hB : MeasurableSet B)
    {V : ℝ} (hV : 0 < V) (hvol : volume.real B = V) :
    let μ := (volume B)⁻¹ • (volume.restrict B)
    IsProbabilityMeasure μ ∧ ∀ T ⊆ B, μ.real T = volume.real T / V := by
  dsimp only
  have hn : volume B ≠ ⊤ := by
    intro ht
    simp [measureReal_def, ht] at hvol
    linarith only [hvol, hV]
  have h0 : volume B ≠ 0 := by
    intro ht
    simp [measureReal_def, ht] at hvol
    linarith only [hvol, hV]
  refine ⟨⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h0 hn]⟩, ?_⟩
  intro T hT
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hB,
    inter_eq_left.mpr hT, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (volume.real B)⁻¹ * volume.real T = _
  rw [hvol, div_eq_mul_inv, mul_comm]

theorem concentration_try_disks (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {u s q ρ H : ℝ} (hs : 2 ≤ s)
    (hq : 0 < q) (hq1 : q ≤ 1) (hρ : Real.sqrt s / 2 ≤ ρ) (hdρ : d / 4 < ρ)
    (htrial : ∀ o x y : Plane, x ∈ Metric.closedBall o (Real.sqrt s / 2) →
      y ∈ Metric.closedBall o (Real.sqrt s / 2) →
      q / 2 ≤ P.real {ω | ENNReal.ofReal (Real.exp (H - 1)) <
        restrictedMass η d v ξ (Icc (u + 1) (u + s - 1)) u (u + s)
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o (2 * ρ)) ω}) :
    let I := Icc (u + 1) (u + s - 1)
    let R := I ×ˢ (univ : Set Plane)
    ∃ (S : Set ((Fin 2 → Plane) × Ω)) (F : Set Ω) (B : Set (Fin 2 → Plane)),
      MeasurableSet[(inferInstance : MeasurableSpace (Fin 2 → Plane)).prod (noiseSigma ξ R)] S ∧
      MeasurableSet[noiseSigma ξ R] F ∧ MeasurableSet B ∧
      volume.real B = (Real.pi * s / 4) ^ 2 ∧
      (∀ ω, q / 4 * (Real.pi * s / 4) ^ 2 ≤ volume.real {z | (z, ω) ∈ S}) ∧
      P.real F ≤ Real.exp (-(1 / (4 * q))) ∧
      (∀ z ω, ω ∈ F → ((z, ω) ∈ S ↔ z ∈ B)) ∧
      (∀ z ω, (z, ω) ∈ S → ‖z 0‖ ≤ 11 * ρ / q ∧ ‖z 1‖ ≤ 11 * ρ / q ∧
        ‖z 1 - z 0‖ ^ 2 ≤ s) ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂volume, ω ∉ F → (z, ω) ∈ S →
        H - 1 ≤ twoEndedHeight η d v ξ u (u + s) (z 0) (z 1) ω := by
  classical
  dsimp only
  let Z := Fin 2 → Plane
  let I := Icc (u + 1) (u + s - 1)
  let R := I ×ˢ (univ : Set Plane)
  have hs0 : 0 < s := by linarith
  have hρ0 : 0 < ρ := by linarith only [hd, hdρ]
  obtain ⟨n, hn, hnum, o, ho, hsep⟩ := concentration_grid hq hρ0
  let ι := Fin n × Fin n
  let i₀ : ι := (⟨0, hn⟩, ⟨0, hn⟩)
  let D (i : ι) := Metric.closedBall (o i) (2 * ρ)
  let B (i : ι) : Set Z := {z | z 0 ∈ Metric.closedBall (o i) (Real.sqrt s / 2) ∧
    z 1 ∈ Metric.closedBall (o i) (Real.sqrt s / 2)}
  let V := (Real.pi * s / 4) ^ 2
  have hV : 0 < V := by dsimp [V]; positivity
  have hB (i : ι) : MeasurableSet (B i) :=
    ((measurable_pi_apply 0) measurableSet_closedBall).inter
      ((measurable_pi_apply 1) measurableSet_closedBall)
  have hvol (i : ι) : volume.real (B i) = V := concentration_trial_pair_volume hs0 (o i)
  have hfin (i : ι) : volume (B i) ≠ ⊤ := by
    intro ht
    have hh := hvol i
    rw [measureReal_def, ht, ENNReal.toReal_top] at hh
    linarith only [hV, hh]
  have hfinite : volume (⋃ i, B i) ≠ ⊤ :=
    ne_of_lt ((measure_iUnion_le B).trans_lt (by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (hfin i)))
  let μ (i : ι) : Measure Z := (volume (B i))⁻¹ • volume.restrict (B i)
  have hμ (i : ι) := normalized_restrict (B i) (hB i) hV (hvol i)
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).1
  let R' (i : ι) := {p : ℝ × Plane | p.1 ∈ I ∩ Icc u (u + s) ∧
    ∃ x ∈ D i, ‖p.2 - x‖ ≤ d / 8}
  have hR (i : ι) : R' i ⊆ R := fun _ h => ⟨h.1.1, mem_univ _⟩
  have hdis : ∀ ⦃i j⦄, i ≠ j → Disjoint (R' i) (R' j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro p ⟨_, xi, hxi, hpi⟩ ⟨_, xj, hxj, hpj⟩
    have hh₁ := dist_triangle (o i) xi p.2
    have hh₂ := dist_triangle p.2 xj (o j)
    have hh₃ := dist_triangle (o i) p.2 (o j)
    rw [← dist_eq_norm] at hpi hpj
    rw [Metric.mem_closedBall] at hxi hxj
    rw [dist_comm (o i) xi, dist_comm xi p.2] at hh₁
    linarith only [hh₁, hh₂, hh₃, hxi, hxj, hpi, hpj, hsep hij, hdρ]
  have hind := Foundations.noiseIndependence ⊤ Ω P ξ hξ.toIsWhiteNoise R'
    (fun i j hij => by
      change spaceTimeMeasure ⊤ (R' i ∩ R' j) = 0
      rw [Set.disjoint_iff_inter_eq_empty.mp (hdis hij), measure_empty])
  choose G hG hEq using fun i : ι =>
    concentration_local_mass (η := η) hξ hd hv (by linarith : u < u + s) (D i)
      Metric.isClosed_closedBall
  let Good (i : ι) : Set (Z × Ω) :=
    {p | ENNReal.ofReal (Real.exp (H - 1)) < G i p} ∩ Prod.fst ⁻¹' B i
  have hGood i : MeasurableSet[(inferInstance : MeasurableSpace Z).prod (noiseSigma ξ (R' i))] (Good i) :=
    (measurableSet_lt measurable_const (hG i)).inter (measurable_fst (hB i))
  let τ := q / 4 * V
  let E (i : ι) := {ω | τ < volume.real {z | (z, ω) ∈ Good i}}
  have hEm i : MeasurableSet[noiseSigma ξ (R' i)] (E i) := by
    let : MeasurableSpace Ω := noiseSigma ξ (R' i)
    exact measurableSet_lt measurable_const
      (measurable_measure_prodMk_right (μ := (volume : Measure Z)) (hGood i)).ennreal_toReal
  have hE i : q / 4 ≤ P.real (E i) := by
    let Btype := B i
    have hGoodAmbient : MeasurableSet (Good i) :=
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (concentration_regional_le hξ.toIsWhiteNoise)))
        _ (hGood i)
    have hh (z : Z) (hz : z ∈ B i) : q / 2 ≤ P.real {ω | (z, ω) ∈ Good i} := by
      refine (htrial (o i) (z 0) (z 1) hz.1 hz.2).trans_eq ?_
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hEq i z] with ω he
      simp only [Good, mem_inter_iff, mem_preimage, mem_ofPred_eq, hz, and_true]
      rw [he]
    have hμ1 (T : Set Z) (hT : T ⊆ B i) := (hμ i).2 T hT
    have hsuccess : {ω | q / 4 < (μ i).real {z | (z, ω) ∈ Good i}} = E i := by
      ext ω
      change q / 4 < (μ i).real {z | (z, ω) ∈ Good i} ↔ τ < volume.real {z | (z, ω) ∈ Good i}
      rw [hμ1 _ (fun z hz => hz.2), lt_div_iff₀ hV]
    have htrial' : ∀ z : Btype, q / 2 ≤ P.real {ω | (z.val, ω) ∈ Good i} :=
      fun z => hh z.val z.property
    let μB := (μ i).comap (Subtype.val : Btype → Z)
    have hval : MeasurableEmbedding (Subtype.val : Btype → Z) := MeasurableEmbedding.subtype_coe (hB i)
    have hmap : μB.map (Subtype.val : Btype → Z) = μ i := by
      rw [hval.map_comap, Subtype.range_coe_subtype, Measure.restrict_smul]
      change _ • (volume.restrict (B i)).restrict (B i) = _
      rw [Measure.restrict_restrict (hB i), inter_self]
    have : IsProbabilityMeasure μB := ⟨by
      have hh := Measure.map_apply (μ := μB) hval.measurable (s := univ) MeasurableSet.univ
      rw [hmap, measure_univ, preimage_univ] at hh
      exact hh.symm⟩
    have hprob := concentration_trial_probability (μ := μB)
      (G := (fun p : Btype × Ω => (p.1.val, p.2)) ⁻¹' Good i)
      (by exact (hval.measurable.comp measurable_fst |>.prodMk measurable_snd) hGoodAmbient)
      hq.le htrial'
    have hsec (ω : Ω) : μB.real {z : Btype | (z.val, ω) ∈ Good i} =
        (μ i).real {z | (z, ω) ∈ Good i} := by
      have hsec : MeasurableSet {z | (z, ω) ∈ Good i} := measurable_prodMk_right hGoodAmbient
      rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hval.measurable hsec]
      rfl
    change q / 4 ≤ P.real {ω | q / 4 < μB.real {z : Btype | (z.val, ω) ∈ Good i}} at hprob
    simp_rw [hsec, hsuccess] at hprob
    exact hprob
  let F := (⋃ i, E i)ᶜ
  have hfail : P.real F ≤ Real.exp (-(1 / (4 * q))) := by
    rw [show F = ⋂ i, (E i)ᶜ by simp [F, compl_iUnion]]
    exact concentration_all_fail _ (fun _ => concentration_regional_le hξ.toIsWhiteNoise)
      E hEm hind hq hE hnum
  have hFR : MeasurableSet[noiseSigma ξ R] F := (MeasurableSet.iUnion (fun i =>
    concentration_regional_mono (hR i) _ (hEm i))).compl
  have hGR i : MeasurableSet[(inferInstance : MeasurableSpace Z).prod (noiseSigma ξ R)] (Good i) :=
    (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (concentration_regional_mono (hR i)))) _ (hGood i)
  obtain ⟨S, hS, hmass, hsupport, hfallback, hselect⟩ := @concentration_select_pairs Ω Z ι
    (noiseSigma ξ R) inferInstance _ volume _ i₀ Good B hGR hB (fun _ _ _ hp => hp.2)
      hfinite (τ := τ) (by rw [hvol]; dsimp [τ]; nlinarith only [hV, hq1, mul_le_mul_of_nonneg_right hq1 hV.le])
  refine ⟨S, F, B i₀, hS, hFR, hB i₀, hvol i₀, hmass, hfail, hfallback, ?_, ?_⟩
  · intro z ω hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsupport z ω hz)
    change dist (z 0) (o i) ≤ Real.sqrt s / 2 ∧ dist (z 1) (o i) ≤ Real.sqrt s / 2 at hi
    have ho' : 10 * ρ / q + ρ ≤ 11 * ρ / q := by
      have hh : ρ ≤ ρ / q := (le_div_iff₀ hq).mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 hρ0.le)
      linarith only [hh, show 11 * ρ / q = 10 * ρ / q + ρ / q by ring]
    have hnorm (x : Plane) (hx : dist x (o i) ≤ Real.sqrt s / 2) :
        ‖x‖ ≤ 11 * ρ / q := by
      have h := dist_triangle x (o i) 0
      rw [dist_zero_right, dist_zero_right] at h
      linarith only [h, hx, ho i, hρ, ho']
    refine ⟨hnorm _ hi.1, hnorm _ hi.2, ?_⟩
    have hdist := dist_triangle (z 1) (o i) (z 0)
    rw [dist_comm (o i) (z 0), dist_eq_norm (z 1) (z 0)] at hdist
    exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hdist, hi.1, hi.2]) 2).trans
      (Real.sq_sqrt hs0.le).le
  · have hJ (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Z),
        G i (z, ω) = restrictedMass η d v ξ I u (u + s)
          (Kernel.const Ω (Measure.dirac (z 0, z 1))) (D i) ω := by
      have hm := (hG i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (concentration_regional_le hξ.toIsWhiteNoise))) le_rfl
      have hv := concentration_mass_joint (η := η) hξ.toIsWhiteNoise hd hv
        (by linarith : u < u + s) (D i) Metric.isClosed_closedBall
      refine (Measure.ae_ae_comm (μ := (volume : Measure Z)) (ν := P)
        (p := fun z ω => G i (z, ω) = restrictedMass η d v ξ I u (u + s)
          (Kernel.const Ω (Measure.dirac (z 0, z 1))) (D i) ω)
        (measurableSet_eq_fun hm hv)).mp (.of_forall (hEq i))
    have hAll : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Z), ∀ i,
        G i (z, ω) = restrictedMass η d v ξ I u (u + s)
          (Kernel.const Ω (Measure.dirac (z 0, z 1))) (D i) ω := by
      simpa only [ae_all_iff] using hJ
    have hMass := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      u (u + s) (by linarith)).1
    filter_upwards [hAll, hMass] with ω he hω
    filter_upwards [he] with z hz hnot hS'
    have hE' : ω ∈ ⋃ i, E i := by simpa only [F, mem_compl_iff, not_not] using hnot
    obtain ⟨i, hi⟩ := hselect z ω hE' hS'
    have hgt : ENNReal.ofReal (Real.exp (H - 1)) < G i (z, ω) := hi.1
    rw [hz i] at hgt
    have hle : restrictedMass η d v ξ I u (u + s)
        (Kernel.const Ω (Measure.dirac (z 0, z 1))) (D i) ω ≤
        twoEndedMass η d v ξ u (u + s) (z 0) (z 1) ω := by
      unfold restrictedMass twoEndedMass mass
      exact lintegral_mono fun z => lintegral_mono fun X =>
        indicator_le_self' (fun _ _ => bot_le) X
    have hh := hgt.trans_le hle
    rw [hω] at hh
    exact (Real.exp_lt_exp.mp ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hh)).le

end KPZ
