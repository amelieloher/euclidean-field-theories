module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Projections
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Sec08.Rough.Region
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec09b.Centring.Sigma

/-!
# Lemma 9.21: the variance is at most the energy of the partition

The σ-algebras of the noise on the slabs `I_j = [js, (j+1)s]`, `j < n`, and on the exterior
`([0,t])ᶜ` of time are independent (`Foundations.NoiseIndependence`), and `𝔉_t` is measurable for
the join of the slab ones up to a null set (Section 8, `exists_measurable_log_mass`).
`Foundations.EfronStein` gives `Var 𝔉_t ≤ ∑ E[(𝔉_t - E[𝔉_t | 𝒢_{≠i}])²]`. The exterior term
vanishes, and for a slab `𝒢_{≠j}` and the σ-algebra `𝓗_j` of the noise off `I_j` have the same
events up to null sets (`Foundations.NoiseGeneration`), so the conditional expectations agree
almost surely.
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.Centring

/-- The regions of the Efron–Stein decomposition: the slabs `[js, (j+1)s] × ℝ²` and the exterior
`([0, t])ᶜ × ℝ²` (the index `none`). -/
private def region (s t : ℝ) (n : ℕ) : Option (Fin n) → Set (ℝ × Plane)
  | none => (Set.Icc 0 t)ᶜ ×ˢ Set.univ
  | some j => timeSlab (j * s) ((j + 1) * s)

private theorem slab_inter_null {s : ℝ} (hs : 0 < s) {i j : ℕ} (hij : i < j) :
    spaceTimeMeasure ⊤ (timeSlab (i * s) ((i + 1) * s) ∩ timeSlab (j * s) ((j + 1) * s)) = 0 := by
  unfold timeSlab
  rw [Set.prod_inter_prod, Set.inter_univ]
  refine Rough.spaceTimeMeasure_prod_univ (Set.Subsingleton.measure_zero ?_ _)
  intro x hx y hy
  have h1 : ((i : ℝ) + 1) * s ≤ j * s := by
    have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hij
    nlinarith
  linarith [hx.1.2, hx.2.1, hy.1.2, hy.2.1]

private theorem slab_cover {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc 0 ((n : ℝ) * s)) : ∃ i : Fin n, x ∈ Set.Icc (i * s) ((i + 1) * s) := by
  by_cases hk : ⌊x / s⌋₊ < n
  · refine ⟨⟨⌊x / s⌋₊, hk⟩, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg hx.1 hs.le)
      simp only
      calc (⌊x / s⌋₊ : ℝ) * s ≤ x / s * s := by gcongr
        _ = x := by field_simp
    · have := Nat.lt_floor_add_one (x / s)
      simp only
      calc x = x / s * s := by field_simp
        _ ≤ ((⌊x / s⌋₊ : ℝ) + 1) * s := by gcongr
  · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · have h1 : (n : ℝ) ≤ ⌊x / s⌋₊ := by exact_mod_cast not_lt.1 hk
      have h2 := Nat.floor_le (div_nonneg hx.1 hs.le)
      have h3 : (n : ℝ) ≤ x / s := h1.trans h2
      have h4 : (n : ℝ) * s ≤ x := by
        calc (n : ℝ) * s ≤ x / s * s := by gcongr
          _ = x := by field_simp
      have h5 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub hn]; simp
      simp only [h5]
      nlinarith
    · have h5 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub hn]; simp
      simp only [h5]
      linarith [hx.2]

/-- **Efron–Stein over the slabs.** `Var 𝔉_t ≤ ℰ_t(s)` for `t = ns`. -/
public theorem variance_height_le_partitionEnergy {η : Mollifier} {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) {s : ℝ} (hs : 4 ≤ s) {n : ℕ}
    (hn : 1 ≤ n) :
    variance (twoEndedHeight η d v ξ 0 (n * s) 0 0) P ≤
      partitionEnergy P ξ (twoEndedHeight η d v ξ 0 (n * s) 0 0) s n := by
  have hξw := hξ.toIsWhiteNoise
  have hs0 : 0 < s := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdl : ENNReal.ofReal d ≤ ⊤ := le_top
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hst : (0 : ℝ) + 2 ≤ n * s := by nlinarith
  let 𝒢 : Option (Fin n) → MeasurableSpace Ω := fun i => noiseSigma ξ (region s (n * s) n i)
  have h𝒢 : ∀ i, 𝒢 i ≤ mΩ := fun i => KPZ.Foundations.Regional.noiseSigma_le hξw
  have hind : iIndep 𝒢 P := by
    refine KPZ.Foundations.noiseIndependence ⊤ Ω P ξ hξw (region s (n * s) n) ?_
    have key : ∀ i j : Fin n, i ≠ j → i.1 < j.1 →
        spaceTimeMeasure ⊤ (region s (n * s) n (some i) ∩ region s (n * s) n (some j)) = 0 :=
      fun i j _ h => slab_inter_null hs0 h
    have none_null : ∀ j : Fin n,
        spaceTimeMeasure ⊤ (region s (n * s) n none ∩ region s (n * s) n (some j)) = 0 := by
      intro j
      have : region s (n * s) n none ∩ region s (n * s) n (some j) = ∅ := by
        ext ⟨r, y⟩
        simp only [region, timeSlab, Set.mem_inter_iff, Set.mem_prod, Set.mem_compl_iff,
          Set.mem_Icc, Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        apply h1
        have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.2
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
      rw [this]; exact measure_empty
    intro i j hij
    match i, j, hij with
    | none, none, h => exact absurd rfl h
    | none, some j, _ => exact none_null j
    | some i, none, _ => rw [Set.inter_comm]; exact none_null i
    | some i, some j, h =>
      have hij' : i ≠ j := fun e => h (by rw [e])
      rcases lt_or_gt_of_ne (fun e : i.1 = j.1 => hij' (Fin.ext e)) with h1 | h1
      · exact key i j hij' h1
      · rw [Set.inter_comm]; exact key j i hij'.symm h1
  set F := twoEndedHeight η d v ξ 0 (n * s) 0 0 with hFdef
  have hF2 : MemLp F 2 P :=
    KPZ.Foundations.twoEndedIntegrable η d v ⊤ hd hv hdl Ω P ξ hξw 0 (n * s) hst 0 0 2 (by simp)
  have hFlog := Rough.height_ae_eq_log_mass (η := η) hd hv hdl hξw hst (0 : Plane) (0 : Plane)
  have hcover : Set.Icc (0 + 1 : ℝ) (n * s - 1) ⊆ ⋃ i : Fin n, Set.Icc ((i : ℝ) * s) ((i + 1) * s) := by
    intro x hx
    obtain ⟨i, hi⟩ := slab_cover hs0 hn (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  -- `𝔉` is measurable for the join of the slabs
  have hFmeas : AEStronglyMeasurable[⨆ i : Fin n, 𝒢 (some i)] F P := by
    obtain ⟨f, hf, hff⟩ := Rough.exists_measurable_log_mass (η := η) hd hv hdl hξ
      (fun i : Fin n => Set.Icc ((i : ℝ) * s) ((i + 1) * s)) (fun i => measurableSet_Icc)
      (I := Set.Icc (0 + 1 : ℝ) (n * s - 1)) measurableSet_Icc hcover (by linarith : (0 : ℝ) < n * s)
      (0 : Plane) (0 : Plane)
    exact ⟨f, hf.stronglyMeasurable, hFlog.trans hff⟩
  have hFmeas' : AEStronglyMeasurable[⨆ i, 𝒢 i] F P :=
    hFmeas.mono (iSup_le fun i => le_iSup 𝒢 (some i))
  have hES := KPZ.Foundations.efronStein Ω (Option (Fin n)) P F hF2 𝒢 h𝒢 hind hFmeas'
  refine hES.trans ?_
  rw [Fintype.sum_option]
  -- the exterior term vanishes
  have hnone : ∫ ω, (F ω - condExp (⨆ i ≠ (none : Option (Fin n)), 𝒢 i) P F ω) ^ 2 ∂P = 0 := by
    have hle : (⨆ i ≠ (none : Option (Fin n)), 𝒢 i) ≤ mΩ := iSup₂_le fun i _ => h𝒢 i
    have hmeas : AEStronglyMeasurable[⨆ i ≠ (none : Option (Fin n)), 𝒢 i] F P :=
      hFmeas.mono (iSup_le fun i => le_iSup₂_of_le (some i) (by simp) le_rfl)
    have := condExp_of_aestronglyMeasurable' hle hmeas (hF2.integrable (by norm_num))
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [this] with ω hω
      simp [hω]
  rw [hnone, zero_add, partitionEnergy, Finset.sum_range]
  refine Finset.sum_le_sum fun j _ => le_of_eq ?_
  -- the σ-algebra of the other slabs and the exterior, and that of the noise off the slab
  have hjle : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hslab_sub : timeSlab (j * s) ((j + 1) * s) ⊆ (Set.Icc 0 (n * s)) ×ˢ Set.univ := by
    intro p hp
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · nlinarith [hp.1.1, Nat.cast_nonneg (α := ℝ) j.1]
    · nlinarith [hp.1.2]
  have hnull : ∀ i : Option (Fin n), i ≠ some j →
      ∀ᵐ p ∂spaceTimeMeasure ⊤, p ∈ region s (n * s) n i → p ∈ (timeSlab (j * s) ((j + 1) * s))ᶜ := by
    intro i hi
    have h0 : spaceTimeMeasure ⊤ (region s (n * s) n i ∩ timeSlab (j * s) ((j + 1) * s)) = 0 := by
      match i, hi with
      | none, _ =>
        have : region s (n * s) n none ∩ timeSlab (j * s) ((j + 1) * s) = ∅ := by
          ext p
          simp only [region, Set.mem_inter_iff, Set.mem_prod, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          exact h1.1 (hslab_sub h2).1
        rw [this]; exact measure_empty
      | some i, h =>
        have hij : i ≠ j := fun e => h (by rw [e])
        rcases lt_or_gt_of_ne (fun e : i.1 = j.1 => hij (Fin.ext e)) with h1 | h1
        · exact slab_inter_null hs0 h1
        · rw [Set.inter_comm]; exact slab_inter_null hs0 h1
    filter_upwards [(measure_eq_zero_iff_ae_notMem.1 h0)] with p hp hR hS
    exact hp ⟨hR, hS⟩
  have h𝒜𝒪 : (⨆ i ≠ some j, 𝒢 i) ≤ offSlabSigma ξ (j * s) ((j + 1) * s) :=
    iSup₂_le fun i hi => noiseSigma_mono_ae (hnull i hi)
  have hmeasR : ∀ i : {i : Option (Fin n) // i ≠ some j}, MeasurableSet (region s (n * s) n i.1) := by
    intro i
    match i with
    | ⟨none, _⟩ => exact measurableSet_Icc.compl.prod MeasurableSet.univ
    | ⟨some k, _⟩ => exact measurableSet_Icc.prod MeasurableSet.univ
  have hcov : (timeSlab (j * s) ((j + 1) * s))ᶜ ⊆ ⋃ i : {i : Option (Fin n) // i ≠ some j},
      region s (n * s) n i.1 := by
    rintro ⟨r, y⟩ hp
    have hr : r ∉ Set.Icc ((j : ℝ) * s) ((j + 1) * s) := fun h => hp ⟨h, Set.mem_univ _⟩
    by_cases hr0 : r ∈ Set.Icc 0 ((n : ℝ) * s)
    · obtain ⟨i, hi⟩ := slab_cover hs0 hn hr0
      have hij : some i ≠ some j := fun e => hr (by rw [← Option.some.inj e]; exact hi)
      exact Set.mem_iUnion.2 ⟨⟨some i, hij⟩, hi, Set.mem_univ _⟩
    · exact Set.mem_iUnion.2 ⟨⟨none, by simp⟩, hr0, Set.mem_univ _⟩
  have hev : ∀ A, MeasurableSet[offSlabSigma ξ (j * s) ((j + 1) * s)] A →
      ∃ A', MeasurableSet[⨆ i ≠ some j, 𝒢 i] A' ∧ A =ᵐ[P] A' := by
    intro A hA
    have hA' : MeasurableSet[noiseSigma ξ (⋃ i : {i : Option (Fin n) // i ≠ some j},
        region s (n * s) n i.1)] A :=
      KPZ.Foundations.Regional.noiseSigma_mono hcov A hA
    have : Nonempty {i : Option (Fin n) // i ≠ some j} := ⟨⟨none, by simp⟩⟩
    obtain ⟨A', hA'1, hA'2⟩ := KPZ.exists_event_of_noiseSigma_iUnion hξw
      (fun i : {i : Option (Fin n) // i ≠ some j} => region s (n * s) n i.1) hmeasR A hA'
    refine ⟨A', ?_, hA'2⟩
    have hsup : (⨆ i : {i : Option (Fin n) // i ≠ some j}, noiseSigma ξ (region s (n * s) n i.1)) =
        ⨆ i ≠ some j, 𝒢 i := (iSup_subtype' (p := fun i => i ≠ some j) (f := fun i _ => 𝒢 i)).symm
    rwa [hsup] at hA'1
  have hcond := condExp_ae_eq_of_events h𝒜𝒪 (KPZ.Foundations.Regional.noiseSigma_le hξw) hev
    (hF2.integrable (by norm_num))
  refine integral_congr_ae ?_
  filter_upwards [hcond] with ω hω
  simp only [slabEffect, integrateSlab, Pi.sub_apply]
  rw [hω]

end KPZ.Centring
