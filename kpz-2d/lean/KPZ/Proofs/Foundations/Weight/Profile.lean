module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps

/-!
# The pull-back of the profile of a transformed path

Sections 8.1 and 8.3, and the proof of Lemma 8.3. For the three transformations of space-time
the pull-back `h ↦ c · h ∘ S` of the profile `f_{X'}` of the transformed path `X'` is the
profile `f_X` of `X`, as an element of `L²(ℝ × 𝕋_l)`; this gives the identity of the weights at
every sample point.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.WeightAux

/-- The pull-back of an element of `L²` that is a.e. equal to `f` is `u` when `c · f ∘ S` is a.e.
equal to `u`. -/
theorem noisePullback_eq_of_ae {l l' : ℝ≥0∞} {S : ℝ × Plane → ℝ × Plane} {c : ℝ} {k : ℝ≥0∞}
    (hS : Measurable S) (hmap : (spaceTimeMeasure l).map S = k • spaceTimeMeasure l')
    (h : NoiseSpace l') (u : NoiseSpace l) (f : ℝ × Plane → ℝ)
    (hf : (h : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l'] f)
    (hu : (fun p => c * f (S p)) =ᵐ[spaceTimeMeasure l] (u : ℝ × Plane → ℝ)) :
    noisePullback l l' S c h = u := by
  have h1 : ∀ᵐ p ∂spaceTimeMeasure l, h (S p) = f (S p) := by
    have h0 : ∀ᵐ q ∂(spaceTimeMeasure l).map S, h q = f q := by
      rw [hmap]
      exact Measure.ae_smul_measure hf _
    exact ae_of_ae_map hS.aemeasurable h0
  have h2 : (fun p => c * h (S p)) =ᵐ[spaceTimeMeasure l] (u : ℝ × Plane → ℝ) := by
    filter_upwards [h1, hu] with p hp1 hp2
    rw [hp1]
    exact hp2
  have hm : MemLp (fun p => c * h (S p)) 2 (spaceTimeMeasure l) :=
    (Lp.memLp u).ae_eq h2.symm
  simp only [noisePullback, hm, ↓reduceDIte]
  exact Lp.ext (hm.coeFn_toLp.trans h2)

/-- The profile sees the path only on the active set. -/
theorem pathProfile_congr (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) {I : Set ℝ} {X Y : Path}
    (h : ∀ r ∈ I, X r = Y r) : pathProfile η d v l I X = pathProfile η d v l I Y := by
  have : pathProfileFun η d v l I X = pathProfileFun η d v l I Y := by
    funext p
    unfold pathProfileFun
    by_cases hp : p.1 ∈ I
    · rw [h _ hp]
    · simp [hp]
  unfold pathProfile
  rw [this]

/-- The weight sees the path only on the active set. -/
theorem weight_congr (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace l → Ω → ℝ) {I : Set ℝ} {X Y : Path} (h : ∀ r ∈ I, X r = Y r) (ω : Ω) :
    weight η d v ξ I X ω = weight η d v ξ I Y ω := by
  unfold weight
  rw [pathProfile_congr η d v l h]

theorem volume_preimage_sub (s₀ : ℝ) (I : Set ℝ) :
    volume ((fun ρ : ℝ => ρ - s₀) ⁻¹' I) = volume I := by
  simp [sub_eq_add_neg]

theorem volume_preimage_neg (I : Set ℝ) : volume (Neg.neg ⁻¹' I) = volume I := by
  simp

theorem volume_preimage_mul {a : ℝ} (ha : 0 < a) (I : Set ℝ) :
    volume ((fun ρ : ℝ => a ^ 2 * ρ) ⁻¹' I) = ENNReal.ofReal (a ^ 2)⁻¹ * volume I := by
  rw [Real.volume_preimage_mul_left (by positivity), abs_of_pos (by positivity)]

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}

theorem pullback_shift (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (X : Path) (s₀ : ℝ) (g : C(ℝ, Plane)) :
    noisePullback l l (spaceTimeShift l s₀ g) 1
      (pathProfile η d v l ((fun ρ => ρ - s₀) ⁻¹' I) (X.shift s₀ g)) = pathProfile η d v l I X := by
  have hmaps := (spaceTimeMaps l hl).1 s₀ g g.continuous.measurable
  have hI' : MeasurableSet ((fun ρ : ℝ => ρ - s₀) ⁻¹' I) := measurable_sub_const s₀ hI
  have hv' : volume ((fun ρ : ℝ => ρ - s₀) ⁻¹' I) < ⊤ := by
    rw [volume_preimage_sub]
    exact hb.measure_lt_top
  refine noisePullback_eq_of_ae hmaps.1 (k := 1) (by rw [hmaps.2, one_smul]) _ _
    (pathProfileFun η d v l ((fun ρ => ρ - s₀) ⁻¹' I) (X.shift s₀ g))
    (Foundations.Profile.ae_profile_eq η hd hv hl hI' hv' _) ?_
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_)
    (Foundations.Profile.ae_profile_eq η hd hv hl hI hb.measure_lt_top X).symm
  rintro ⟨r, z⟩
  have key : X r + g r - torusRep l (z + g r) =
      (X r - z) + -(torusRep l (z + g r) - (z + g r)) := by abel
  simp only [pathProfileFun, spaceTimeShift, Path.shift, ContinuousMap.coe_mk,
    add_sub_cancel_right, one_mul]
  rw [key, periodize_add_lattice _ _ _ (neg_mem_lattice (torusRep_sub_mem _ _))]
  have hind : (((fun ρ : ℝ => ρ - s₀) ⁻¹' I).indicator (1 : ℝ → ℝ)) (r + s₀) =
      I.indicator (1 : ℝ → ℝ) r := by
    by_cases hr : r ∈ I <;> simp [Set.indicator, hr]
  rw [hind]

theorem pullback_reverse (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (X : Path) :
    noisePullback l l spaceTimeReversal 1 (pathProfile η d v l (Neg.neg ⁻¹' I) X.reverse) =
      pathProfile η d v l I X := by
  have hmaps := (spaceTimeMaps l hl).2.1
  have hI' : MeasurableSet (Neg.neg ⁻¹' I) := measurable_neg hI
  have hv' : volume (Neg.neg ⁻¹' I) < ⊤ := by
    rw [volume_preimage_neg]
    exact hb.measure_lt_top
  refine noisePullback_eq_of_ae hmaps.1 (k := 1) (by rw [hmaps.2, one_smul]) _ _
    (pathProfileFun η d v l (Neg.neg ⁻¹' I) X.reverse)
    (Foundations.Profile.ae_profile_eq η hd hv hl hI' hv' _) ?_
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_)
    (Foundations.Profile.ae_profile_eq η hd hv hl hI hb.measure_lt_top X).symm
  rintro ⟨r, z⟩
  simp only [pathProfileFun, spaceTimeReversal, Path.reverse, ContinuousMap.coe_mk, neg_neg,
    one_mul]
  have hind : ((Neg.neg ⁻¹' I).indicator (1 : ℝ → ℝ)) (-r) = I.indicator (1 : ℝ → ℝ) r := by
    by_cases hr : r ∈ I <;> simp [Set.indicator, hr]
  rw [hind]

theorem pullback_unit {a : ℝ} (ha : 0 < a) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ}
    (hI : MeasurableSet I) (hb : Bornology.IsBounded I) (X : Path) :
    noisePullback l (l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2)
      (pathProfile η (d / a) v (l / ENNReal.ofReal a) ((fun ρ => a ^ 2 * ρ) ⁻¹' I)
        (X.unitChange a)) = pathProfile η d v l I X := by
  have hmaps := (spaceTimeMaps l hl).2.2 a ha
  have hl' : 0 < l / ENNReal.ofReal a :=
    ENNReal.div_pos hl.ne' ENNReal.ofReal_ne_top
  have hI' : MeasurableSet ((fun ρ : ℝ => a ^ 2 * ρ) ⁻¹' I) := (measurable_const_mul _) hI
  have hv' : volume ((fun ρ : ℝ => a ^ 2 * ρ) ⁻¹' I) < ⊤ := by
    rw [volume_preimage_mul ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.measure_lt_top
  refine noisePullback_eq_of_ae hmaps.1 hmaps.2 _ _
    (pathProfileFun η (d / a) v (l / ENNReal.ofReal a) ((fun ρ => a ^ 2 * ρ) ⁻¹' I)
      (X.unitChange a))
    (Foundations.Profile.ae_profile_eq η (div_pos hd ha) hv hl' hI' hv' _) ?_
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_)
    (Foundations.Profile.ae_profile_eq η hd hv hl hI hb.measure_lt_top X).symm
  rintro ⟨r, z⟩
  have ha2 : a ^ 2 ≠ 0 := by positivity
  simp only [pathProfileFun, spaceTimeUnitChange, Path.unitChange, ContinuousMap.coe_mk,
    mul_div_cancel₀ _ ha2, ← smul_sub, periodize_unit η ha]
  by_cases hr : r ∈ I
  · simp only [Set.indicator_of_mem (show r / a ^ 2 ∈ (fun ρ => a ^ 2 * ρ) ⁻¹' I by
      simpa [mul_div_cancel₀ _ ha2] using hr), Set.indicator_of_mem hr]
    simp only [Pi.one_apply, mul_one]
    field_simp
  · simp only [Set.indicator_of_notMem (show r / a ^ 2 ∉ (fun ρ => a ^ 2 * ρ) ⁻¹' I by
      simpa [mul_div_cancel₀ _ ha2] using hr), Set.indicator_of_notMem hr]
    simp

theorem pairPotential_unit {a : ℝ} (ha : 0 < a) (I : Set ℝ) :
    pairPotential η (d / a) v 0 * (volume ((fun ρ : ℝ => a ^ 2 * ρ) ⁻¹' I)).toReal =
      pairPotential η d v 0 * (volume I).toReal := by
  rw [volume_preimage_mul ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  unfold pairPotential rescale
  simp only [smul_zero, div_pow, inv_div]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) (ω : Ω)

omit [MeasurableSpace Ω] in
theorem weight_shift (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (X : Path) (s₀ : ℝ) (g : C(ℝ, Plane)) :
    weight η d v (mapNoise (l' := l) (spaceTimeShift l s₀ g) 1 ξ)
      ((fun ρ => ρ - s₀) ⁻¹' I) (X.shift s₀ g) ω = weight η d v ξ I X ω := by
  unfold weight mapNoise
  rw [pullback_shift η hd hv hl hI hb, volume_preimage_sub]

omit [MeasurableSpace Ω] in
theorem weight_reverse (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (X : Path) :
    weight η d v (mapNoise (l' := l) spaceTimeReversal 1 ξ) (Neg.neg ⁻¹' I) X.reverse ω =
      weight η d v ξ I X ω := by
  unfold weight mapNoise
  rw [pullback_reverse η hd hv hl hI hb, volume_preimage_neg]

omit [MeasurableSpace Ω] in
theorem weight_unit {a : ℝ} (ha : 0 < a) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ}
    (hI : MeasurableSet I) (hb : Bornology.IsBounded I) (X : Path) :
    weight η (d / a) v (mapNoise (l' := l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ)
      ((fun ρ => a ^ 2 * ρ) ⁻¹' I) (X.unitChange a) ω = weight η d v ξ I X ω := by
  unfold weight mapNoise
  rw [pullback_unit η ha hd hv hl hI hb, pairPotential_unit η ha]

end KPZ.WeightAux
