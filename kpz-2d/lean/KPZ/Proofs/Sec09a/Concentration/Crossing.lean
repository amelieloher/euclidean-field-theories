module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.Law.Invariance

/-!
# Confined crossings

The comparison between the confined partition function and the probability of exit under
the sampled path law in the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem ennreal_half : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem confinement_fiber {η : Mollifier} {d v : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s + 2 ≤ t)
    (x y : Plane) (B : Set Plane) (hB : IsClosed B) :
    let I := Icc (s + 1) (t - 1)
    let ν := Kernel.const Ω (Measure.dirac (x, y))
    let T := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}
    ∃ K : Kernel Ω Path, IsMarkovKernel K ∧
      sampledLaw η d v P ξ I s t ν = P ⊗ₘ K ∧
      ∀ᵐ ω ∂P, K ω T * twoEndedMass η d v ξ s t x y ω =
        restrictedMass η d v ξ I s t ν B ω := by
  dsimp only
  let I := Icc (s + 1) (t - 1)
  let ν := Kernel.const Ω (Measure.dirac (x, y))
  let T := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}
  have hT : MeasurableSet T :=
    (isClosed_setOf_mem_tube (I ∩ Icc s t) (fun _ => B) (fun _ => hB)).measurableSet
  have ht : s < t := by linarith
  obtain ⟨hMass, _, _, _⟩ := Foundations.twoEndedConvex η d v ⊤ hd hv le_top
    Ω P ξ hξ.toIsWhiteNoise s t hst
  have hae : ∀ᵐ ω ∂P, pathMass η d v ξ I s t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I s t ν 1 ω ≠ ⊤ := by
    filter_upwards [hMass] with ω hω
    rw [← mass_eq_pathMass]
    change twoEndedMass η d v ξ s t x y ω ≠ 0 ∧ twoEndedMass η d v ξ s t x y ω ≠ ⊤
    rw [hω x y]
    exact ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  let : IsMarkovKernel ν := by dsimp [ν]; infer_instance
  obtain ⟨K, hK, hfib, hKlaw⟩ := (pathMassMeasurability η d v ⊤ hd hv le_top Ω P ξ hξ
    s t ht I measurableSet_Icc ν inferInstance 1 measurable_const).2 hae |>.2.2
  obtain ⟨hbridge, hmeas⟩ := Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ
    hξ.toIsWhiteNoise s t ht
  have hweight := (hmeas (I ∩ Icc s t) (measurableSet_Icc.inter measurableSet_Icc)).1
    (Bornology.IsBounded.subset isCompact_Icc.isBounded inter_subset_right)
  refine ⟨K, hK, (sampledLaw_eq_pathSampledLaw (η := η) (d := d) (v := v) P ξ I s t ν).trans hKlaw, ?_⟩
  filter_upwards [hfib, hae] with ω hω hfin
  simp only [← mass_eq_pathMass, Pi.one_apply, one_mul] at hω
  rw [← mass_eq_pathMass] at hfin
  change twoEndedMass η d v ξ s t x y ω ≠ 0 ∧ twoEndedMass η d v ξ s t x y ω ≠ ⊤ at hfin
  have hκ : (bridgeKernel s t ∘ₖ ν) ω = bridge s t x y := by
    ext A hA
    rw [Kernel.comp_apply' _ _ _ hA]
    change (∫⁻ z, bridgeKernel s t z A ∂Measure.dirac (x, y)) = _
    rw [lintegral_dirac, hbridge]
  rw [hω, hκ, withDensity_apply _ hT, lintegral_const_mul]
  · change _ = restrictedMass η d v ξ I s t ν B ω
    rw [restrictedMass, show ν ω = Measure.dirac (x, y) from rfl, lintegral_dirac,
      lintegral_indicator hT]
    change (twoEndedMass η d v ξ s t x y ω)⁻¹ * _ * twoEndedMass η d v ξ s t x y ω = _
    rw [mul_right_comm, ENNReal.inv_mul_cancel hfin.1 hfin.2, one_mul]
  · exact hweight.of_uncurry_right.ennreal_ofReal

theorem concentration_confined_crossing {η : Mollifier} {d v : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s + 2 ≤ t)
    (x y : Plane) (B : Set Plane) (hB : IsClosed B) (H : ℝ) :
    let I := Icc (s + 1) (t - 1)
    let ν := Kernel.const Ω (Measure.dirac (x, y))
    let T := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}
    (1 / 2 : ℝ≥0∞) * P {ω | H < twoEndedHeight η d v ξ s t x y ω} ≤
      (1 / 2 : ℝ≥0∞) * P {ω | ENNReal.ofReal (Real.exp (H - 1)) <
        restrictedMass η d v ξ I s t ν B ω} +
      sampledLaw η d v P ξ I s t ν (Prod.snd ⁻¹' Tᶜ) := by
  dsimp only
  let I := Icc (s + 1) (t - 1)
  let ν := Kernel.const Ω (Measure.dirac (x, y))
  let T := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}
  let U := {ω | H < twoEndedHeight η d v ξ s t x y ω}
  let V := {ω | ENNReal.ofReal (Real.exp (H - 1)) < restrictedMass η d v ξ I s t ν B ω}
  obtain ⟨K, hK, hKlaw, hEq⟩ := confinement_fiber (η := η) hξ hd hv hst x y B hB
  have hT : MeasurableSet T :=
    (isClosed_setOf_mem_tube (I ∩ Icc s t) (fun _ => B) (fun _ => hB)).measurableSet
  obtain ⟨hMass, _, _, _⟩ := Foundations.twoEndedConvex η d v ⊤ hd hv le_top
    Ω P ξ hξ.toIsWhiteNoise s t hst
  have hsub : U ≤ᵐ[P] V ∪ {ω | (1 / 2 : ℝ≥0∞) ≤ K ω Tᶜ} := by
    filter_upwards [hEq, hMass] with ω he hm hU
    by_cases hV : ω ∈ V
    · exact Or.inl hV
    refine Or.inr ?_
    have hlim : K ω T ≤ 1 / 2 := by
      by_contra! h
      have hh : ENNReal.ofReal (Real.exp H) < twoEndedMass η d v ξ s t x y ω := by
        rw [hm x y]
        exact ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _) |>.2 (Real.exp_lt_exp.mpr hU)
      apply hV
      change ENNReal.ofReal (Real.exp (H - 1)) < _
      rw [← he]
      calc
        _ < (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp H) := by
          rw [ennreal_half, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.exp_sub]
          apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2
          have htwo : 2 < Real.exp 1 := by
            have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
            linarith only [this]
          have := div_lt_div_of_pos_left (Real.exp_pos H) (by norm_num : (0 : ℝ) < 2) htwo
          linarith only [this]
        _ ≤ _ := mul_le_mul' h.le hh.le
    have hc := prob_add_prob_compl (μ := K ω) hT
    have hh : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [ennreal_half, ← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves,
        ENNReal.ofReal_one]
    have hh' : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ 1 / 2 + K ω Tᶜ := by
      calc
        _ = 1 := hh
        _ = K ω T + K ω Tᶜ := hc.symm
        _ ≤ _ := add_le_add_left hlim _
    exact ENNReal.le_of_add_le_add_left (by simp) hh'
  let W := {ω | (1 / 2 : ℝ≥0∞) ≤ K ω Tᶜ}
  have hbound := (measure_mono_ae hsub).trans (measure_union_le (μ := P) V W)
  change (1 / 2 : ℝ≥0∞) * P U ≤ (1 / 2 : ℝ≥0∞) * P V + _
  rw [hKlaw, Measure.compProd_apply (measurable_snd hT.compl)]
  change _ ≤ (1 / 2 : ℝ≥0∞) * P V + ∫⁻ ω, K ω Tᶜ ∂P
  calc
    _ ≤ (1 / 2 : ℝ≥0∞) * (P V + P W) := mul_le_mul_right hbound _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add_right (mul_meas_ge_le_lintegral (μ := P) (K.measurable_coe hT.compl) _) _

theorem concentration_height_law {η : Mollifier} {d v : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {u s : ℝ} (hs : 2 ≤ s) (x y : Plane) :
    P.map (twoEndedHeight η d v ξ u (u + s) x y) =
      P.map (twoEndedHeight η d v ξ 0 s 0 0) := by
  let α : Plane := s⁻¹ • (y - x)
  have hy : x + s • α = y := by
    dsimp [α]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : s ≠ 0), one_smul, add_sub_cancel]
  have h := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ
    x α u 1 (fun _ => 0) (fun _ => s) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa only [zero_add] using hs)).1
  obtain ⟨_, hm₁, _, _⟩ := Foundations.twoEndedConvex η d v ⊤ hd hv le_top
    Ω P ξ hξ u (u + s) (by linarith)
  obtain ⟨_, hm₂, _, _⟩ := Foundations.twoEndedConvex η d v ⊤ hd hv le_top
    Ω P ξ hξ 0 s (by simpa only [zero_add] using hs)
  have hh := congrArg (Measure.map fun f : Fin 1 → ℝ => f 0) h
  simp only [zero_add, zero_smul, add_zero, hy, add_comm s u] at hh
  rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hm₁ x y),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hm₂ 0 0)] at hh
  exact hh

theorem concentration_exit_bound {η : Mollifier} {d v C c : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {s t : ℝ} {x y o : Plane}
    {ρ z : ℝ}
    (hpath : let A := twoEndedGrowthSize η d v P ξ (t - s)
      let Pstar := sampledLaw η d v P ξ (Icc (s + 1) (t - 1)) s t
        (Kernel.const Ω (Measure.dirac (x, y)))
      ∀ a : ℝ, 0 ≤ a →
        Pstar {p | ∃ r ∈ Icc s t, a * Real.sqrt ((t - s) * A) <
          ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} ≤
          ENNReal.ofReal (C * Real.exp (-c * a ^ 2)))
    (hst : s < t) (hx : x ∈ Metric.closedBall o ρ) (hy : y ∈ Metric.closedBall o ρ)
    (hz : 0 ≤ z)
    (hρ : z * Real.sqrt ((t - s) * twoEndedGrowthSize η d v P ξ (t - s)) ≤ ρ) :
    let I := Icc (s + 1) (t - 1)
    let T := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ Metric.closedBall o (2 * ρ)}
    sampledLaw η d v P ξ I s t (Kernel.const Ω (Measure.dirac (x, y)))
      (Prod.snd ⁻¹' Tᶜ) ≤ ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) := by
  dsimp only
  refine (measure_mono ?_).trans (hpath z hz)
  intro p hp
  change ¬∀ r ∈ Icc (s + 1) (t - 1) ∩ Icc s t, p.2 r ∈ Metric.closedBall o (2 * ρ) at hp
  push Not at hp
  obtain ⟨r, hr, hnot⟩ := hp
  refine ⟨r, hr.2, ?_⟩
  let a := (r - s) / (t - s)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr.2.1) (sub_nonneg.mpr hst.le)
  have ha1 : a ≤ 1 := (div_le_one (sub_pos.mpr hst)).mpr (by linarith only [hr.2.2])
  have hchord : x + a • (y - x) ∈ Metric.closedBall o ρ := by
    have H := (convex_closedBall o ρ) hx hy (sub_nonneg.mpr ha1) ha
      (sub_add_cancel 1 a)
    convert H using 1
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [Metric.mem_closedBall, dist_eq_norm] at hchord
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  have H := norm_add_le (p.2 r - x - a • (y - x)) (x + a • (y - x) - o)
  have hsum : p.2 r - x - a • (y - x) + (x + a • (y - x) - o) = p.2 r - o := by abel
  rw [hsum] at H
  exact hρ.trans_lt (by linarith only [H, hchord, hnot])

end KPZ
