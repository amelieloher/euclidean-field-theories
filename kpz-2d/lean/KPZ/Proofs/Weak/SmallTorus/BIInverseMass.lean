module

public import KPZ.Statements.Weak.SmallTorus
public import KPZ.Proofs.Sec08.BoundedInput.ProductMass
public import KPZ.Statements.Window
import KPZ.Proofs.Sec08.BoundedInput.Telescope
import KPZ.Proofs.Closed.RemovalPartRatio
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Locality.Bridge
import KPZ.Proofs.Sec08.Rough.Grid
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Sec08.StationaryRemoval
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Common.Independence
import KPZ.Proofs.Weak.SmallTorus.NoiseOneInterval
import KPZ.Proofs.Weak.SmallTorus.StationaryRemoval

/-! Removing the active interval at bounded times in the independent-start experiment
(Step 6 of the proof of Lemma 8.11). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof.SmallTorus

open Foundations

private theorem indep_exterior_product {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (μ : Measure Height) [IsProbabilityMeasure μ] (I : Set ℝ) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let H := MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance
    Indep (H ⊔ noiseSigma ζ (Iᶜ ×ˢ univ)) (noiseSigma ζ (I ×ˢ univ)) (μ.prod P) := by
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  intro ζ H
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hζ := StationaryProof.product_noise hξ μ
  have he : spaceTimeMeasure l ((Iᶜ ×ˢ (univ : Set Plane)) ∩ (I ×ˢ univ)) = 0 := by
    rw [Set.prod_inter_prod, compl_inter_self, empty_prod, measure_empty]
  apply StationaryRemovalProof.indep_join_left measurable_fst.comap_le
    (Regional.noiseSigma_le hζ.toIsWhiteNoise) (Regional.noiseSigma_le hζ.toIsWhiteNoise)
    (KPZ.indep_noiseSigma hζ.toIsWhiteNoise he)
  exact indep_of_indep_of_le_right (StationaryProof.product_indep hξ μ univ)
    (sup_le (Regional.noiseSigma_mono (subset_univ _)) (Regional.noiseSigma_mono (subset_univ _)))

private theorem ordinary_inverse_ratio (η : Mollifier) (C₀ q : ℝ)
    (hC₀ : 1 ≤ C₀) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ENNReal.ofReal d ≤ l →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ (μ : Measure Height) [IsProbabilityMeasure μ]
        (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
      ∀ {S : ℝ}, 0 < S → ∀ {J : Set ℝ}, MeasurableSet J → Bornology.IsBounded J →
      ∀ {a c : ℝ}, 0 ≤ a → a < c → c ≤ S → c - a ≤ 4 →
      let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
      let ν := κ.comap Prod.fst measurable_fst
      let M := pathMass η d v ζ J 0 S ν 1
      let N := pathMass η d v ζ (J \ middleHalf a c) 0 S ν 1
      (∫⁻ ω, (M ω / N ω) ^ (-q) ∂(μ.prod P)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hrest⟩ := KPZ.Weak.noiseOneInterval η C₀ hC₀ q hq
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl hdl Ω _ P _ ξ hξ μ _ κ _ S hS J hJ hJB a c hA hAc hcS hlen ζ ν M N
  let Q := μ.prod P
  have hζ := StationaryProof.product_noise hξ μ
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let H := MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance
  let W := noiseSigma ζ ((Icc a c)ᶜ ×ˢ univ)
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hH : H ⊔ W ≤ ambient :=
    sup_le measurable_fst.comap_le (Regional.noiseSigma_le hζ.toIsWhiteNoise)
  have hνm : Measurable[H ⊔ W] (fun q => ν q) := by
    have hm : Measurable[H ⊔ W] (Prod.fst : Height × Ω → Height) :=
      measurable_iff_comap_le.mpr le_sup_left
    exact κ.measurable.comp hm
  have hM : ∀ᵐ ω ∂Q, M ω ≠ 0 ∧ M ω ≠ ⊤ :=
    StationaryRemovalProof.mass_positive_finite_product hξ (η := η)
      hw.d_pos hw.v_pos.le hdl μ κ hJ 0 S measurable_const (fun _ => zero_lt_one) (fun _ => le_rfl)
  have hN : ∀ᵐ ω ∂Q, N ω ≠ 0 ∧ N ω ≠ ⊤ :=
    StationaryRemovalProof.mass_positive_finite_product hξ (η := η)
      hw.d_pos hw.v_pos.le hdl μ κ (hJ.diff measurableSet_Icc) 0 S measurable_const
      (fun _ => zero_lt_one) (fun _ => le_rfl)
  have hmom := hrest d v hw l hl hdl _ Q ζ hζ J 0 S hS hJ hJB ν inferInstance a c hA hAc hcS hlen
    ⟨H ⊔ W, hH⟩ hνm le_sup_right (indep_exterior_product hξ μ (Icc a c))
    1 (Or.inl rfl) hM hN univ (by exact MeasurableSet.univ)
  rw [Measure.restrict_univ, measure_univ, mul_one] at hmom
  exact (lintegral_mono fun _ => le_add_self).trans hmom

/-- The inverse normalizing mass has a uniformly bounded first moment after performing
the initial stationary removal and a bounded number of interior removals. -/
public theorem bounded_inverse_mass (η : Mollifier) (C₀ T₁ : ℝ) (hC₀ : 1 ≤ C₀) (hT₁ : 1 ≤ T₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ENNReal.ofReal d ≤ l → l < ⊤ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ → ∀ [IsProbabilityMeasure μ],
      ∀ {t b : ℝ}, t ∈ Icc 0 T₁ → 1 ≤ b → ∀ y : Plane,
      ∀ (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
        (∀ h : Height, IsPeriodic l h → κ h = (maximiser (t + b) h y).prod (Measure.dirac y)) →
      let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
      let ν := κ.comap Prod.fst measurable_fst
      (∫⁻ q, (pathMass η d v ζ (Icc 0 t) 0 (t + b) ν 1 q)⁻¹ ∂(μ.prod P)) ≤ ENNReal.ofReal B := by
  let k := ⌈T₁⌉₊
  let n := k + 1
  have hkT : T₁ ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.cast_zero] at hkT
    linarith only [hkT, hT₁]
  have hn : 0 < n := Nat.succ_pos _
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨C₁, hC₁, hfirst⟩ := KPZ.Weak.stationaryRemoval η C₀ hC₀ n hn0
  obtain ⟨C₂, hC₂, hrest⟩ := ordinary_inverse_ratio η C₀ n hC₀ hn0
  let C := 1 + C₁ + C₂
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hC₁le : C₁ ≤ C := by dsimp only [C]; linarith
  have hC₂le : C₂ ≤ C := by dsimp only [C]; linarith
  refine ⟨n * C, by positivity [zero_lt_one.trans_le hC], ?_⟩
  intro d v hw l hl hdl hlt Ω _ P _ ξ hξ μ hμ _ t b ht hb y κ _ hκ ζ ν
  let Q := μ.prod P
  have hl0 := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hζ := StationaryProof.product_noise hξ μ
  have hperMean : ∀ᵐ q ∂Q, IsPeriodic l q.1 ∧ cellMean l q.1 = 0 :=
    (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1
  have hper := hperMean.mono fun _ h => h.1
  have hcent : (fun q : Height × Ω => center l q.1) =ᵐ[Q] Prod.fst := by
    filter_upwards [hperMean] with q hq
    ext x
    change q.1 x - cellMean l q.1 = q.1 x
    rw [hq.2, sub_zero]
  have hmap : Q.map (fun q => center l q.1) = μ :=
    (Measure.map_congr hcent).trans (measurePreserving_fst (μ := μ) (ν := P)).map_eq
  have hνeq : ∀ᵐ q ∂Q, ν q = (maximiser (t + b) q.1 y).prod (Measure.dirac y) :=
    hper.mono fun q hq => hκ q.1 hq
  let S := t + b
  have hS : 0 < S := by dsimp only [S]; linarith only [ht.1, hb]
  let J := Icc (0 : ℝ) t
  by_cases ht0 : t = 0
  · have hJ0 : volume (J ∩ Icc 0 S) = 0 := by
      refine measure_mono_null inter_subset_left ?_
      simp only [J, ht0, Icc_self, measure_singleton]
    have hM : (pathMass η d v ζ J 0 S ν 1) =ᵐ[Q] (fun _ => 1) :=
      null_path_mass (η := η) (d := d) (v := v) hζ.toIsWhiteNoise hJ0 ν
    change (∫⁻ q, (pathMass η d v ζ J 0 S ν 1 q)⁻¹ ∂Q) ≤ _
    have hei : (fun q => (pathMass η d v ζ J 0 S ν 1 q)⁻¹) =ᵐ[Q] fun _ => 1 := by
      filter_upwards [hM] with q hq
      change pathMass η d v ζ J 0 S ν 1 q = 1 at hq
      rw [hq, inv_one]
    rw [lintegral_congr_ae hei, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hC)
  have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let t₀ := min t 1
  have ht₀ : 0 < t₀ := lt_min htpos one_pos
  let K := J \ Icc 0 t₀
  let active : ℕ → Set ℝ
    | 0 => J
    | j + 1 => K \ ⋃ i ∈ Finset.range j, Rough.gridCell 0 (t + 1) k i
  have hK : MeasurableSet K := measurableSet_Icc.diff measurableSet_Icc
  have hact (i : ℕ) : MeasurableSet (active i) := by
    cases i with
    | zero => exact measurableSet_Icc
    | succ i => exact hK.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)
  have hsub (i : ℕ) : active i ⊆ J := by
    cases i with
    | zero => rfl
    | succ i => exact sdiff_subset.trans sdiff_subset
  have hA1 : active 1 = K := by simp [active]
  have hAs (j : ℕ) : active (j + 1 + 1) = active (j + 1) \
      middleHalf (Rough.gridLeft 0 (t + 1) k j) (Rough.gridRight 0 (t + 1) k j) := by
    rw [Rough.middleHalf_grid]
    simp only [active, Finset.range_add_one]
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop, Finset.mem_insert, or_and_right,
      exists_or, exists_eq_left, not_or]
    tauto
  have hsmall (ht1 : t ≤ 1) : K = ∅ := by
    dsimp only [K, t₀]
    rw [min_eq_left ht1, Set.sdiff_self]
  have hKsub (ht1 : 1 < t) : K ⊆ Icc (0 + 1) (t + 1 - 1) := by
    intro x hx
    have hμ : t₀ = 1 := min_eq_right ht1.le
    change x ∈ J ∧ x ∉ Icc 0 t₀ at hx
    rw [hμ] at hx
    simp only [zero_add, add_sub_cancel_right]
    exact ⟨le_of_lt (lt_of_not_ge (fun hx1 => hx.2 ⟨hx.1.1, hx1⟩)), hx.1.2⟩
  have hAn : active n = ∅ := by
    change K \ ⋃ i ∈ Finset.range k, Rough.gridCell 0 (t + 1) k i = ∅
    by_cases ht1 : t ≤ 1
    · simp only [hsmall ht1, empty_sdiff]
    · rw [sdiff_eq_empty]
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (Rough.cover (by linarith : 0 + 2 < t + 1) hk (hKsub (lt_of_not_ge ht1) hx))
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr i.2, hi⟩
  let M (i : ℕ) (q : Height × Ω) := pathMass η d v ζ (active i) 0 S ν 1 q
  have hM (i : ℕ) : Measurable (M i) :=
    Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl0 hζ.measurable_uncurry (hact i) 0 S ν measurable_const
  have hfin (i : ℕ) : ∀ᵐ q ∂Q, M i q ≠ 0 ∧ M i q ≠ ⊤ :=
    StationaryRemovalProof.mass_positive_finite_product hξ (η := η)
      hw.d_pos hw.v_pos.le hdl μ κ (hact i) 0 S measurable_const (fun _ => zero_lt_one) (fun _ => le_rfl)
  have hlast : ∀ᵐ q ∂Q, M n q = 1 :=
    null_path_mass hζ.toIsWhiteNoise (by rw [hAn, empty_inter, measure_empty]) ν
  have hstep (i : ℕ) (hi : i < n) :
      ∫⁻ q, (M i q / M (i + 1) q) ^ (-(n : ℝ)) ∂Q ≤ ENNReal.ofReal C := by
    cases i with
    | zero =>
      have hind := StationaryProof.product_indep hξ μ (Ici 0 ×ˢ univ)
      obtain ⟨_, hmom⟩ := hfirst d v hw l hl hdl hlt _ Q ζ hζ μ hμ Prod.fst measurable_fst hper
        hmap hind t b t₀ ht₀ (min_le_left _ _) ((min_le_right _ _).trans (by norm_num)) hb
        y J measurableSet_Icc (Subset.rfl) ν inferInstance hνeq 1 (Or.inl rfl)
      change ∫⁻ q, (pathMass η d v ζ J 0 S ν 1 q / pathMass η d v ζ (active 1) 0 S ν 1 q) ^
        (-(n : ℝ)) ∂Q ≤ _
      rw [hA1]
      exact (lintegral_mono fun _ => le_add_self).trans (hmom.trans (ENNReal.ofReal_le_ofReal hC₁le))
    | succ j =>
      by_cases ht1 : t ≤ 1
      · have he (i : ℕ) : active (i + 1) = ∅ := by simp only [active, hsmall ht1, empty_sdiff]
        have h₁ := null_path_mass (η := η) (d := d) (v := v) hζ.toIsWhiteNoise
          (J := active (j + 1)) (S := S) (by rw [he, empty_inter, measure_empty]) ν
        have h₂ := null_path_mass (η := η) (d := d) (v := v) hζ.toIsWhiteNoise
          (J := active (j + 1 + 1)) (S := S) (by rw [he, empty_inter, measure_empty]) ν
        have hre : (fun q => (M (j + 1) q / M (j + 1 + 1) q) ^ (-(n : ℝ))) =ᵐ[Q] fun _ => 1 := by
          filter_upwards [h₁, h₂] with q hq₁ hq₂
          change (pathMass η d v ζ (active (j + 1)) 0 S ν 1 q /
            pathMass η d v ζ (active (j + 1 + 1)) 0 S ν 1 q) ^ (-(n : ℝ)) = _
          rw [hq₁, hq₂, div_one, ENNReal.one_rpow]
        rw [lintegral_congr_ae hre, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hC
      · have htk : t + 1 - 0 - 2 ≤ (k : ℝ) := by linarith only [ht.2, hkT]
        have hgt : 0 + 2 < t + 1 := by linarith only [lt_of_not_ge ht1]
        have hj : j < k := Nat.lt_of_succ_lt_succ hi
        let a := Rough.gridLeft 0 (t + 1) k j
        let c := Rough.gridRight 0 (t + 1) k j
        have hA : 0 ≤ a := Rough.gridLeft_ge hgt hk htk j
        have hAc : a < c := Rough.gridLeft_lt hgt hk j
        have hcS : c ≤ S := (Rough.gridRight_le hgt hk htk hj).trans (by dsimp only [S]; linarith only [hb])
        have hlen : c - a ≤ 4 := Rough.gridRight_sub_gridLeft hk htk j
        have hmid : active (j + 1 + 1) = active (j + 1) \ middleHalf a c := hAs j
        have hSub : Bornology.IsBounded (active (j + 1)) :=
          (Metric.isBounded_Icc 0 t).subset (hsub (j + 1))
        have hmom := hrest hw hl hdl hξ μ κ hS (hact (j + 1)) hSub hA hAc hcS hlen
        change ∫⁻ q, (pathMass η d v ζ (active (j + 1)) 0 S ν 1 q /
            pathMass η d v ζ (active (j + 1 + 1)) 0 S ν 1 q) ^ (-(n : ℝ)) ∂Q ≤ _
        rw [hmid]
        exact hmom.trans (ENNReal.ofReal_le_ofReal hC₂le)
  have h := inverse_telescope hM hn hfin hlast hstep
  exact h.trans_eq (by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le])

end KPZ.BoundedInputProof.SmallTorus
