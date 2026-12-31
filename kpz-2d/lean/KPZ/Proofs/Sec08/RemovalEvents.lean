module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.RemovalChange
import KPZ.Proofs.Sec08.RemovalEvents.Chain
import KPZ.Proofs.Sec08.RemovalEvents.Step
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.PathMass

/-!
# Lemma 8.5: probabilities of events after several removals

Source: Step 6 of the proof of Lemma 8.5.

By the change of law (8.11) (`removal_partChange`), the sampled law after one removal has
density `Ξ` with respect to the one before. Cauchy–Schwarz and the moment bound
`E[Ξ² + Ξ^{-1}] ≤ C` of `Removal.partRatio` (with `p = 1`) give
`P̄[𝒜]² ≤ C P[𝒜]` and `P[𝒜]² ≤ C P̄[𝒜]` (`RemovalEvents.step_bounds`). An event determined by the
path, `ω` and the finally retained noise is admissible at every step; the `k` steps are iterated
by `RemovalEvents.iterate_sqrt_bound`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

open RemovalEvents Foundations.Regional Foundations.Measurability

private theorem measurableSet_prod_mono {Ω X : Type} {H₁ H₂ : MeasurableSpace Ω}
    [mX : MeasurableSpace X] (hH : H₁ ≤ H₂) {A : Set (Ω × X)}
    (hA : MeasurableSet[H₁.prod mX] A) : MeasurableSet[H₂.prod mX] A :=
  sup_le_sup (MeasurableSpace.comap_mono hH) le_rfl _ hA

/-- **Lemma 8.5, event probabilities**, from the moment bound of the ratio. -/
public theorem removal_partEvents_of (h : Removal.partRatio.Stmt) : Removal.partEvents.Stmt := by
  intro η C₀ hC₀ k
  obtain ⟨C₁, hC₁, hratio⟩ := h η C₀ hC₀ 1 one_pos
  let K : ℝ≥0∞ := ENNReal.ofReal (max 1 C₁)
  have hK : 1 ≤ K := by simp [K]
  refine ⟨(max 1 C₁) ^ 2, by positivity, ?_⟩
  intro d v hw l hl8 hdl Ω mΩ P _ ξ hξ I s t hst hI hIb ν hν a b hab hind hmass A A' hA' hAA'
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let _ : MeasurableSpace Ω := mΩ
  let R : Fin k → Set ℝ := fun i => middleHalf (a i) (b i)
  let J : ℕ → Set ℝ := fun m => I \ ⋃ (i : Fin k) (_ : i.val < m), R i
  have hRm (i : Fin k) : MeasurableSet (R i) := measurableSet_Icc
  have hJm (m : ℕ) : MeasurableSet (J m) :=
    hI.diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hRm i)
  have hJb (m : ℕ) : Bornology.IsBounded (J m) := hIb.subset Set.sdiff_subset
  have hJ0 : J 0 = I := by simp [J]
  have hJk : J k = I \ ⋃ i, R i := by
    ext x
    simp [J]
  have hJs (m : ℕ) (hm : m < k) : J (m + 1) = J m \ R ⟨m, hm⟩ := by
    ext x
    simp only [J, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨hx, fun i hi => hx' i (by omega)⟩, hx' ⟨m, hm⟩ (by simp)⟩
    · rintro ⟨⟨hx, hx'⟩, hx''⟩
      refine ⟨hx, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact hx' i hi
      · have : i = ⟨m, hm⟩ := Fin.ext hi
        exact this ▸ hx''
  -- the event is the same for the two representatives
  have hsame (S : Set ℝ) : sampledLaw η d v P ξ S s t ν A = sampledLaw η d v P ξ S s t ν A' :=
    measure_congr ((withDensity_absolutelyContinuous _ _).ae_eq hAA')
  have hHfin : MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ ((⋃ i, R i)ᶜ ×ˢ Set.univ) ≤ mΩ :=
    sup_le ν.measurable.comap_le (noiseSigma_le hξ.toIsWhiteNoise)
  have hfine : MeasurableSet A' := by
    exact measurableSet_prod_mono (H₂ := mΩ) hHfin hA'
  let x : ℕ → ℝ≥0∞ := fun m => pathSampledLaw η d v P ξ (J m) s t ν 1 A'
  have hmassG (m : ℕ) (hm : m ≤ k) : ∀ᵐ ω ∂P,
      pathMass η d v ξ (J m) s t ν 1 ω ≠ 0 ∧ pathMass η d v ξ (J m) s t ν 1 ω ≠ ⊤ := by
    filter_upwards [hmass m hm] with ω hω
    simpa only [mass_eq_pathMass] using hω
  have step : ∀ m < k, x (m + 1) ^ 2 ≤ ENNReal.ofReal C₁ * x m ∧
      x m ^ 2 ≤ ENNReal.ofReal C₁ * x (m + 1) := by
    intro m hm
    let i : Fin k := ⟨m, hm⟩
    obtain ⟨hsa, hab', hbt, hb4⟩ := hab i
    have hind' := hind i
    have hM0 := hmassG m hm.le
    have hM1 := hmassG (m + 1) hm
    have hJs' := hJs m hm
    rw [hJs'] at hM1
    have hA'i : MeasurableSet[(MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
        noiseSigma ξ ((R i)ᶜ ×ˢ Set.univ)).prod inferInstance] A' := by
      refine measurableSet_prod_mono (H₁ := MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
        noiseSigma ξ ((⋃ i, R i)ᶜ ×ˢ Set.univ)) ?_ hA'
      refine sup_le_sup le_rfl (noiseSigma_mono (Set.prod_mono ?_ le_rfl))
      exact Set.compl_subset_compl.2 (Set.subset_iUnion R i)
    have hchange := removal_partChange η d v l hd hv hdl Ω P ξ hξ (J m) s t hst (hJm m) (hJb m)
      ν hν (a i) (b i) hsa hab' hbt hb4 hind' 1 measurable_one hM0 hM1 A' A' hA'i
      Filter.EventuallyEq.rfl
    let H₀ : {m : MeasurableSpace Ω // m ≤ mΩ} :=
      ⟨MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
        noiseSigma ξ ((Set.Icc (a i) (b i))ᶜ ×ˢ Set.univ),
        sup_le ν.measurable.comap_le (noiseSigma_le hξ.toIsWhiteNoise)⟩
    have hbound := hratio d v hw l hl8 hdl Ω P ξ hξ (J m) s t hst (hJm m) (hJb m) ν hν (a i) (b i)
      hsa hab' hbt hb4 H₀ (Measurable.of_comap_le le_sup_left) le_sup_right hind' 1 (Or.inl rfl)
      hM0 hM1 Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at hbound
    have hMm := measurable_pathMass η hd hv.le hl hξ.measurable_uncurry (hJm m) s t ν
      (G := 1) measurable_one
    have hNm := measurable_pathMass η hd hv.le hl hξ.measurable_uncurry
      ((hJm m).diff (hRm i)) s t ν (G := 1) measurable_one
    have hrm : Measurable fun ω => pathMass η d v ξ (J m) s t ν 1 ω /
        pathMass η d v ξ (J m \ R i) s t ν 1 ω := by
      simp only [div_eq_mul_inv]
      exact hMm.mul hNm.inv
    have hmarg := (pathMassMeasurability η d v l hd hv.le hdl Ω P ξ hξ s t hst (J m) (hJm m) ν hν 1
      measurable_one).2 hM0 |>.2.1
    have hpos : ∀ᵐ ω ∂P, pathMass η d v ξ (J m) s t ν 1 ω /
        pathMass η d v ξ (J m \ R i) s t ν 1 ω ≠ 0 ∧
        pathMass η d v ξ (J m) s t ν 1 ω / pathMass η d v ξ (J m \ R i) s t ν 1 ω ≠ ⊤ := by
      filter_upwards [hM0, hM1] with ω h0 h1
      simp only [div_eq_mul_inv]
      exact ⟨mul_ne_zero h0.1 (ENNReal.inv_ne_zero.2 h1.2),
        ENNReal.mul_ne_top h0.2 (ENNReal.inv_ne_top.2 h1.1)⟩
    have hsteps := step_bounds P (pathSampledLaw η d v P ξ (J m) s t ν 1)
      (pathSampledLaw η d v P ξ (J m \ R i) s t ν 1) hrm hfine hmarg hpos hchange hbound
    rw [← hJs'] at hsteps
    exact hsteps
  have hKC : ENNReal.ofReal C₁ ≤ K := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hone : ∀ m < k, x (m + 1) ≤ K * x m ^ (2⁻¹ : ℝ) := fun m hm =>
    le_mul_rpow_half_of_sq_le hK ((step m hm).1.trans (mul_le_mul_left hKC _))
  have hback : ∀ m < k, x m ≤ K * x (m + 1) ^ (2⁻¹ : ℝ) := fun m hm =>
    le_mul_rpow_half_of_sq_le hK ((step m hm).2.trans (mul_le_mul_left hKC _))
  have hKsq : ENNReal.ofReal ((max 1 C₁) ^ 2) = K ^ 2 := ENNReal.ofReal_pow (by positivity) 2
  have hx (m : ℕ) : sampledLaw η d v P ξ (J m) s t ν A = x m := by
    rw [hsame, sampledLaw_eq_pathSampledLaw]
  have e0 : sampledLaw η d v P ξ I s t ν A = x 0 := by rw [← hJ0]; exact hx 0
  have ek : sampledLaw η d v P ξ (I \ ⋃ i, middleHalf (a i) (b i)) s t ν A = x k := by
    rw [← hx k, hJk]
  rw [e0, ek, hKsq]
  refine ⟨iterate_sqrt_bound x hK k hone, ?_⟩
  have h := iterate_sqrt_bound (fun j => x (k - j)) hK k fun j hj => by
    have h := hback (k - (j + 1)) (by omega)
    rwa [show k - (j + 1) + 1 = k - j by omega] at h
  simpa using h

end KPZ
