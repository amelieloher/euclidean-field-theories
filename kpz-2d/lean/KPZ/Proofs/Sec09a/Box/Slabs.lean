module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Foundations.Transform
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec08.Rough.Region
import KPZ.Proofs.Sec08.Rough.Height

/-!
# Lemma 9.4: heights on three consecutive time intervals

From the proof of Lemma 9.4 ("Given the middle noise both outer heights have
the law of `𝔉_t`"), and (8.8) (Section 8.3, `Foundations.TwoEndedInvariance`).

* `height_event_law`: the law of one height `𝔉_{s,t}(x,y)` is that of `𝔉_{0,t-s}(0,0)`, by the time
  shift and the shear.
* `exists_version`: `𝔉_{s,t}(x,y)` is almost surely a function of the noise in
  `[s+1,t-1] × ℝ²` (`Foundations.Locality` through `Rough.exists_measurable_log_mass`).
* `slabs_indep`: the noise on the three slabs `[-t+1,-1]`, `[1,t-1]`, `[t+1,2t-1]` is independent.
* `indep_inter`: events almost surely equal to events of independent σ-algebras are independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Box

/-- The law of one height depends only on `t - s`: time shift and shear. -/
theorem height_event_law {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) {S : Set ℝ} (hS : MeasurableSet S) :
    P {ω | twoEndedHeight η d v ξ s t x y ω ∈ S} =
      P {ω | twoEndedHeight η d v ξ 0 (t - s) 0 0 ω ∈ S} := by
  have hpos : t - s ≠ 0 := by intro h; linarith
  have hinv := (KPZ.Foundations.twoEndedInvariance η d v l hd hv hdl Ω P ξ hξ x
    ((t - s)⁻¹ • (y - x)) s 1 (fun _ => 0) (fun _ => t - s) (fun _ => 0) (fun _ => 0)
    (fun _ => by linarith)).1
  have e1 : ((t - s) • ((t - s)⁻¹ • (y - x)) : Plane) = y - x := by
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
  have hF : (fun ω (k : Fin 1) => twoEndedHeight η d v ξ (0 + s) (t - s + s)
      (0 + x + (0 : ℝ) • ((t - s)⁻¹ • (y - x))) (0 + x + (t - s) • ((t - s)⁻¹ • (y - x))) ω) =
      fun ω (k : Fin 1) => twoEndedHeight η d v ξ s t x y ω := by
    funext ω k
    rw [e1]
    simp
  simp only [hF] at hinv
  have hm1 : Measurable fun ω (k : Fin 1) => twoEndedHeight η d v ξ s t x y ω :=
    measurable_pi_iff.2 fun _ => KPZ.Rough.measurable_height hd hv hdl hξ hst x y
  have hm2 : Measurable fun ω (k : Fin 1) => twoEndedHeight η d v ξ 0 (t - s) 0 0 ω :=
    measurable_pi_iff.2 fun _ => KPZ.Rough.measurable_height hd hv hdl hξ (by linarith) 0 0
  have hset : MeasurableSet {f : Fin 1 → ℝ | f 0 ∈ S} := measurable_pi_apply 0 hS
  have := congrArg (fun μ => μ {f : Fin 1 → ℝ | f 0 ∈ S}) hinv
  simp only [Measure.map_apply hm1 hset, Measure.map_apply hm2 hset] at this
  exact this

/-- The space-time region `[s+1, t-1] × ℝ²` on which the height `𝔉_{s,t}` depends. -/
def region (s t : ℝ) : Set (ℝ × Plane) := Set.Icc (s + 1) (t - 1) ×ˢ (Set.univ : Set Plane)

/-- The height is almost surely a function of the noise in its region. -/
theorem exists_version {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 ≤ t)
    (x y : Plane) :
    ∃ f : Ω → ℝ, Measurable[noiseSigma ξ (region s t)] f ∧
      twoEndedHeight η d v ξ s t x y =ᵐ[P] f := by
  obtain ⟨f, hf, hff⟩ := KPZ.Rough.exists_measurable_log_mass (η := η) (d := d) (v := v) hd hv
    (by simp) hξ (ι := Unit) (fun _ => Set.Icc (s + 1) (t - 1)) (fun _ => measurableSet_Icc)
    (I := Set.Icc (s + 1) (t - 1)) measurableSet_Icc (fun p hp => Set.mem_iUnion.2 ⟨(), hp⟩)
    (by linarith : s < t) x y
  refine ⟨f, ?_, (KPZ.Rough.height_ae_eq_log_mass hd hv (by simp) hξ.toIsWhiteNoise hst x y).trans
    hff⟩
  rw [iSup_const] at hf
  exact hf

/-- The three regions of the heights on `[-t,0]`, `[0,t]`, `[t,2t]`. -/
def slabRegion (t : ℝ) : Fin 3 → Set (ℝ × Plane) := ![region (-t) 0, region 0 t, region t (2 * t)]

/-- The noise on the three slabs is independent. -/
theorem slabs_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {t : ℝ} (ht : 2 ≤ t) :
    iIndep (fun i => noiseSigma ξ (slabRegion t i)) P := by
  refine KPZ.Foundations.noiseIndependence ⊤ Ω P ξ hξ (slabRegion t) ?_
  have hdis : ∀ i j : Fin 3, i ≠ j → slabRegion t i ∩ slabRegion t j = ∅ := by
    intro i j hij
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    fin_cases i <;> fin_cases j <;>
      simp [slabRegion, region, Set.mem_prod, Set.mem_Icc] at hij h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  intro i j hij
  rw [hdis i j hij]
  exact measure_empty

theorem slabRegion_zero (t : ℝ) : slabRegion t 0 = region (-t) 0 := rfl

theorem slabRegion_one (t : ℝ) : slabRegion t 1 = region 0 t := rfl

theorem slabRegion_two (t : ℝ) : slabRegion t 2 = region t (2 * t) := rfl

/-- The noise on the middle slab is independent of that on the left one. -/
theorem indep_mid_left {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {t : ℝ} (ht : 2 ≤ t) :
    Indep (noiseSigma ξ (region 0 t)) (noiseSigma ξ (region (-t) 0)) P := by
  have := (slabs_indep hξ ht).indep (show (1 : Fin 3) ≠ 0 by decide)
  rwa [slabRegion_zero, slabRegion_one] at this

/-- The noise on the middle slab is independent of that on the right one. -/
theorem indep_mid_right {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {t : ℝ} (ht : 2 ≤ t) :
    Indep (noiseSigma ξ (region 0 t)) (noiseSigma ξ (region t (2 * t))) P := by
  have := (slabs_indep hξ ht).indep (show (1 : Fin 3) ≠ 2 by decide)
  rwa [slabRegion_two, slabRegion_one] at this

/-- Events almost surely equal to events of independent σ-algebras are independent. -/
theorem indep_inter {Ω : Type} [m0 : MeasurableSpace Ω] {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω}
    (hind : Indep m₁ m₂ P) {A B A' B' : Set Ω} (hA' : MeasurableSet[m₁] A')
    (hB' : MeasurableSet[m₂] B') (hA : A =ᵐ[P] A') (hB : B =ᵐ[P] B') :
    P (A ∩ B) = P A * P B := by
  rw [measure_congr (hA.inter hB), measure_congr hA, measure_congr hB]
  exact (Indep_iff _ _ _).1 hind _ _ hA' hB'

end KPZ.Box
