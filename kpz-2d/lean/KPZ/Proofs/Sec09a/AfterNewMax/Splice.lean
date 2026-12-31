module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Common.Noise

/-!
# Lemma 9.16: replacing the noise after the time `t₀` by an independent copy

From the proof of Lemma 9.16: "Replace the noise on `[t-s,t]` by an independent
copy, denoting the new heights by tildes." (and: "The two heights have the same law").

On `Ω × Ω` with `P ⊗ P`, the noise `ξ̃ = ξ ∘ fst` on `{r ≤ t₀}` and `ξ ∘ snd` elsewhere
(`spliceNoise`) is a regular white noise
(`Foundations.NoiseProduct`, `Foundations.RegularStability`). A height
`𝔉_{a,b}` computed from it is, almost surely and for all end points at once, the height of `ξ ∘ fst`
if `b - 1 ≤ t₀` and the height of `ξ ∘ snd` if `t₀ ≤ a`: the weights see the noise only through the
profiles `ξ(f_X)`, whose support is in the active time set (`height_congr`). The height `𝔉_t` of the
splice has the law of `𝔉_t` (`Foundations.TwoEndedLaw`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.AfterNewMax

variable {Ω : Type} [MeasurableSpace Ω]

/-- The noise `ξ` on the first factor of `Ω × Ω`. -/
def firstNoise (ξ : NoiseSpace ⊤ → Ω → ℝ) : NoiseSpace ⊤ → Ω × Ω → ℝ := fun h p => ξ h p.1

/-- The noise `ξ` on the second factor of `Ω × Ω`. -/
def secondNoise (ξ : NoiseSpace ⊤ → Ω → ℝ) : NoiseSpace ⊤ → Ω × Ω → ℝ := fun h p => ξ h p.2

/-- The noise of the first factor up to the time `t₀` and of the second factor after it. -/
noncomputable def spliceNoise (ξ : NoiseSpace ⊤ → Ω → ℝ) (t₀ : ℝ) : NoiseSpace ⊤ → Ω × Ω → ℝ :=
  resampleNoise (firstNoise ξ) (secondNoise ξ) (Iic t₀ ×ˢ univ)

/-- The splice of two regular white noises that are independent is a regular white noise. -/
theorem regular_splice {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (t₀ : ℝ) :
    IsRegularWhiteNoise ⊤ (spliceNoise ξ t₀) (P.prod P) := by
  obtain ⟨h₁, h₂, hind⟩ := Foundations.noiseProduct ⊤ Ω P ξ hξ Ω P ξ hξ
  have hle : noiseSigma (firstNoise ξ) univ ≤ MeasurableSpace.comap Prod.fst inferInstance := by
    unfold noiseSigma
    refine iSup₂_le fun h _ => ?_
    change MeasurableSpace.comap (ξ h ∘ (Prod.fst : Ω × Ω → Ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hξ.measurable_uncurry.of_uncurry_left (x := h)).comap_le
  exact (Foundations.regularStability ⊤ (Ω × Ω) (P.prod P) _ h₁).2.2 _ h₂
    (indep_of_indep_of_le_left hind hle) _ (measurableSet_Iic.prod MeasurableSet.univ)

theorem regular_second {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) : IsRegularWhiteNoise ⊤ (secondNoise ξ) (P.prod P) :=
  (Foundations.noiseProduct ⊤ Ω P ξ hξ Ω P ξ hξ).2.1

theorem regular_first {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) : IsRegularWhiteNoise ⊤ (firstNoise ξ) (P.prod P) :=
  (Foundations.noiseProduct ⊤ Ω P ξ hξ Ω P ξ hξ).1

/-- A white noise vanishes at the zero test function, almost surely. -/
theorem white_zero {W : Type} [MeasurableSpace W] {M : Measure W} [IsProbabilityMeasure M]
    {χ : NoiseSpace ⊤ → W → ℝ} (hχ : IsWhiteNoise ⊤ χ M) : χ 0 =ᵐ[M] (0 : W → ℝ) := by
  have h0 := Foundations.Noise.whiteNoiseToL2_ae_eval hχ 0
  rw [map_zero] at h0
  exact h0.symm.trans (Lp.coeFn_zero ℝ 2 M)

/-- The profile of a path with active set in `T` vanishes off `T × ℝ²`. -/
theorem profile_supported {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {I T : Set ℝ}
    (hI : MeasurableSet I) (hfI : volume I < ⊤) (hIT : I ⊆ T) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ T ×ˢ (univ : Set Plane) →
      pathProfile η d v ⊤ I X p = 0 := by
  have hmem := (Foundations.pathProfile η d v ⊤ hd hv ENNReal.zero_lt_top I hI hfI).1 X
  have hpp : pathProfile η d v ⊤ I X = hmem.toLp _ := by
    simp only [pathProfile, hmem, dite_true]
  filter_upwards [hmem.coeFn_toLp] with p hp hpT
  rw [hpp, hp]
  have hnot : p.1 ∉ I := fun h => hpT ⟨hIT h, trivial⟩
  simp [pathProfileFun, indicator_of_notMem hnot]

/-- The heights depend on the noise only through its values on the profiles of the paths. -/
theorem height_congr {η : Mollifier} {d v : ℝ} {W : Type} [MeasurableSpace W] {ζ ζ' : NoiseSpace ⊤ → W → ℝ} {w : W}
    {a b : ℝ} (h : ∀ X : Path, ζ (pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X) w =
      ζ' (pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X) w) (x y : Plane) :
    twoEndedHeight η d v ζ a b x y w = twoEndedHeight η d v ζ' a b x y w := by
  have hw : ∀ X : Path, weight η d v ζ (Icc (a + 1) (b - 1) ∩ Icc a b) X w =
      weight η d v ζ' (Icc (a + 1) (b - 1) ∩ Icc a b) X w := fun X => by
    simp only [weight, h X]
  have hm : ∀ x' y' : Plane, twoEndedMass η d v ζ a b x' y' w =
      twoEndedMass η d v ζ' a b x' y' w := fun x' y' => by
    simp only [twoEndedMass, mass, hw]
  unfold twoEndedHeight
  have hc : (∀ x' y' : Plane, twoEndedMass η d v ζ a b x' y' w ≠ ⊤) ↔
      (∀ x' y' : Plane, twoEndedMass η d v ζ' a b x' y' w ≠ ⊤) := by simp only [hm]
  split_ifs with h1 h2 h2
  · rw [hm]
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

private theorem volume_active (a b : ℝ) : volume (Icc (a + 1) (b - 1) ∩ Icc a b) < ⊤ :=
  (measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- The height of a piece before the time `t₀` is that of the first copy. -/
theorem height_splice_left {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {t₀ a b : ℝ} (hb : b - 1 ≤ t₀) :
    ∀ᵐ q ∂(P.prod P), ∀ x y : Plane,
      twoEndedHeight η d v (spliceNoise ξ t₀) a b x y q = twoEndedHeight η d v ξ a b x y q.1 := by
  have hz : ∀ᵐ q ∂(P.prod P), secondNoise ξ 0 q = 0 := (white_zero (regular_second hξ).toIsWhiteNoise)
  filter_upwards [hz] with q hq x y
  have hS : MeasurableSet (Iic t₀ ×ˢ (univ : Set Plane)) := measurableSet_Iic.prod MeasurableSet.univ
  refine height_congr (ζ' := firstNoise ξ) (fun X => ?_) x y
  have hsup := profile_supported (η := η) hd hv (T := Iic t₀) (measurableSet_Icc.inter measurableSet_Icc)
    (volume_active a b) (fun r hr => le_trans hr.1.2 hb) X
  have e1 : restrictTest (Iic t₀ ×ˢ (univ : Set Plane))
      (pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X) =
      pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X := KPZ.restrictTest_eq_of_supported
        hS hsup
  have e2 : restrictTest (Iic t₀ ×ˢ (univ : Set Plane))ᶜ
      (pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X) = 0 :=
    KPZ.restrictTest_eq_zero hS.compl (by simpa only [compl_compl] using hsup)
  change firstNoise ξ (restrictTest _ _) q + secondNoise ξ (restrictTest _ _) q = _
  rw [e1, e2, hq, add_zero]

/-- The height of a piece after the time `t₀` is that of the second copy. -/
theorem height_splice_right {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {t₀ a b : ℝ} (ha : t₀ ≤ a) :
    ∀ᵐ q ∂(P.prod P), ∀ x y : Plane,
      twoEndedHeight η d v (spliceNoise ξ t₀) a b x y q = twoEndedHeight η d v ξ a b x y q.2 := by
  have hz : ∀ᵐ q ∂(P.prod P), firstNoise ξ 0 q = 0 := (white_zero (regular_first hξ).toIsWhiteNoise)
  filter_upwards [hz] with q hq x y
  have hS : MeasurableSet (Iic t₀ ×ˢ (univ : Set Plane)) := measurableSet_Iic.prod MeasurableSet.univ
  refine height_congr (ζ' := secondNoise ξ) (fun X => ?_) x y
  have hsup := profile_supported (η := η) hd hv (T := Ioi t₀) (measurableSet_Icc.inter measurableSet_Icc)
    (volume_active a b) (fun r hr => by have := hr.1.1; simp only [mem_Ioi]; linarith) X
  have hsupc : ∀ᵐ p ∂spaceTimeMeasure ⊤,
      p ∉ (Iic t₀ ×ˢ (univ : Set Plane))ᶜ → pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X p = 0 := by
    filter_upwards [hsup] with p hp hpc
    refine hp fun hq' => ?_
    apply hpc
    intro hmem
    exact absurd hq'.1 (by simpa using hmem.1)
  have e1 : restrictTest (Iic t₀ ×ˢ (univ : Set Plane))ᶜ
      (pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X) =
      pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X :=
    KPZ.restrictTest_eq_of_supported hS.compl hsupc
  have e2 : restrictTest (Iic t₀ ×ˢ (univ : Set Plane))
      (pathProfile η d v ⊤ (Icc (a + 1) (b - 1) ∩ Icc a b) X) = 0 :=
    KPZ.restrictTest_eq_zero hS hsupc
  change firstNoise ξ (restrictTest _ _) q + secondNoise ξ (restrictTest _ _) q = _
  rw [e1, e2, hq, zero_add]

/-- The height `𝔉_t` of the splice has the law of `𝔉_t`. -/
theorem splice_identDistrib {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {t₀ t : ℝ} (ht : 0 + 2 ≤ t) :
    IdentDistrib (twoEndedHeight η d v (spliceNoise ξ t₀) 0 t 0 0) (twoEndedHeight η d v ξ 0 t 0 0)
      (P.prod P) P := by
  have hlaw := Foundations.twoEndedLaw η d v ⊤ hd hv le_top (Ω × Ω) (P.prod P) _
    (regular_splice hξ t₀).toIsWhiteNoise Ω P ξ hξ.toIsWhiteNoise 1 (fun _ => 0) (fun _ => t)
    (fun _ => 0) (fun _ => 0) (fun _ => ht)
  have hFt : Measurable (twoEndedHeight η d v (spliceNoise ξ t₀) 0 t 0 0) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top (Ω × Ω) (P.prod P) _
      (regular_splice hξ t₀).toIsWhiteNoise 0 t ht).2.1 0 0
  have hF0 : Measurable (twoEndedHeight η d v ξ 0 t 0 0) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 t ht).2.1 0 0
  refine ⟨hFt.aemeasurable, hF0.aemeasurable, ?_⟩
  have h := congrArg (Measure.map (fun f : Fin 1 → ℝ => f 0)) hlaw
  rwa [Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 fun _ => hFt),
    Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 fun _ => hF0)] at h

end KPZ.AfterNewMax
