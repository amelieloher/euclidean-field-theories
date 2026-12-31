module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.Projections
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Sec08.Rough.Region
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec09b.Centring.Sigma
import Mathlib.Order.Interval.Set.Union

/-!
# Grouping independent intervals

Step 2 of the proof of Lemma 9.24. Use half-open time intervals to form a partition and identify
the conditional expectations with those for the closed intervals used in `partitionEnergy`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Grouping

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The noise retained by the projection that averages out other members of the group. -/
@[expose] public def retained (u a b w : ℝ) : Set ℝ :=
  (Set.Ico u w)ᶜ ∪ Set.Ico a b

omit mΩ in
private theorem noiseSigma_Ico_compl (a b : ℝ) :
    noiseSigma ξ ((Set.Ico a b)ᶜ ×ˢ Set.univ) = offSlabSigma ξ a b := by
  apply le_antisymm
  · apply Centring.noiseSigma_mono_ae
    have hz : spaceTimeMeasure ⊤ (({b} : Set ℝ) ×ˢ (Set.univ : Set Plane)) = 0 :=
      Rough.spaceTimeMeasure_prod_univ (measure_singleton b)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with p hp h
    intro hp'
    have hpb : p.1 ≠ b := fun he => hp ⟨he, Set.mem_univ _⟩
    exact h.1 ⟨hp'.1.1, lt_of_le_of_ne hp'.1.2 hpb⟩
  · exact Foundations.Regional.noiseSigma_mono fun p hp =>
      ⟨fun h => hp ⟨⟨h.1, h.2.le⟩, Set.mem_univ _⟩, Set.mem_univ _⟩

private theorem condExp_union {ι : Type} [Finite ι] [Nonempty ι]
    (hξ : IsWhiteNoise ⊤ ξ P) (K : ι → Set ℝ)
    (hK : ∀ i, MeasurableSet (K i)) {X : Ω → ℝ} (hX : Integrable X P) :
    P[X | noiseSigma ξ ((⋃ i, K i) ×ˢ Set.univ)] =ᵐ[P]
      P[X | ⨆ i, noiseSigma ξ (K i ×ˢ Set.univ)] := by
  have he : (⋃ i, K i) ×ˢ (Set.univ : Set Plane) = ⋃ i, K i ×ˢ Set.univ := by
    ext p
    simp
  rw [he]
  refine Centring.condExp_ae_eq_of_events (iSup_le fun i =>
    Foundations.Regional.noiseSigma_mono (Set.subset_iUnion _ i))
    (Foundations.Regional.noiseSigma_le hξ) ?_ hX
  exact KPZ.exists_event_of_noiseSigma_iUnion hξ _ (fun i => (hK i).prod MeasurableSet.univ)

/-- A finite family of consecutive half-open intervals covers its total interval. -/
private theorem mem_iUnion_block {J : ℕ} {u s r : ℝ} (hs : 0 ≤ s) :
    (∃ j : Fin J, r ∈ Set.Ico (u + j * s) (u + (j + 1) * s)) ↔
      r ∈ Set.Ico u (u + J * s) := by
  constructor
  · rintro ⟨j, h⟩
    have hj : (j : ℝ) + 1 ≤ J := by exact_mod_cast j.isLt
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.1) hs, h.1],
      h.2.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hj hs) _)⟩
  · intro h
    have h' : r ∈ Set.Ico (u + (0 : ℕ) * s) (u + J * s) := by simpa only [Nat.cast_zero, zero_mul, add_zero] using h
    have hh := Ico_subset_biUnion_Ico J (fun j => u + j * s) h'
    simp only [Set.mem_iUnion] at hh
    obtain ⟨j, hj, hr⟩ := hh
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa only [Nat.cast_add, Nat.cast_one] using hr⟩

/-- The left endpoint of the slab indexed by group `k` and member `j`. -/
@[expose] public def start (s : ℝ) (J k j : ℕ) : ℝ := ((k * J + j : ℕ) : ℝ) * s

private theorem start_eq (s : ℝ) (J k j : ℕ) :
    start s J k j = k * (J * s) + j * s := by
  unfold start
  push_cast
  ring

private def interval (s : ℝ) (J m : ℕ) : Option (Fin m × Fin J) → Set ℝ
  | none => (Set.Ico 0 (m * (J * s)))ᶜ
  | some (k, j) => Set.Ico (start s J k j) (start s J k j + s)

private theorem measurable_interval {s : ℝ} {J m : ℕ} (i : Option (Fin m × Fin J)) :
    MeasurableSet (interval s J m i) := by
  cases i with
  | none => exact measurableSet_Ico.compl
  | some i => exact measurableSet_Ico

private theorem interval_pairwise (s : ℝ) (hs : 0 ≤ s) (J m : ℕ) :
    Pairwise (fun i j : Option (Fin m × Fin J) => Disjoint (interval s J m i) (interval s J m j)) := by
  have hsub (i : Fin m × Fin J) : interval s J m (some i) ⊆ Set.Ico 0 (m * (J * s)) := by
    intro r hr
    change r ∈ Set.Ico (start s J i.1 i.2) (start s J i.1 i.2 + s) at hr
    rw [start_eq] at hr
    have h := (mem_iUnion_block (u := (i.1 : ℝ) * (J * s)) hs).1
      ⟨i.2, ⟨hr.1, by linarith [hr.2]⟩⟩
    simpa only [zero_add] using
      (mem_iUnion_block (u := 0) (mul_nonneg (Nat.cast_nonneg _) hs)).1
        ⟨i.1, by simpa only [zero_add, add_mul, one_mul] using h⟩
  intro i j hij
  cases i with
  | none =>
    rcases j with _ | j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ h h' => h (hsub j h')
  | some i =>
    rcases j with _ | j
    · exact Set.disjoint_left.mpr fun _ h h' => h' (hsub i h)
    · have hne : finProdFinEquiv i ≠ finProdFinEquiv j :=
        fun he => hij (congrArg some (finProdFinEquiv.injective he))
      have hordered (i j : Fin m × Fin J) (hij : finProdFinEquiv i < finProdFinEquiv j) :
          Disjoint (interval s J m (some i)) (interval s J m (some j)) := by
        have hnat : i.1.1 * J + i.2.1 + 1 ≤ j.1.1 * J + j.2.1 := by
          have h := Nat.succ_le_of_lt hij
          change (i.2.1 + J * i.1.1) + 1 ≤ j.2.1 + J * j.1.1 at h
          rwa [mul_comm J, mul_comm J, add_comm i.2.1, add_comm j.2.1] at h
        have hreal : ((i.1.1 * J + i.2.1 : ℕ) : ℝ) + 1 ≤ (j.1.1 * J + j.2.1 : ℕ) := by
          exact_mod_cast hnat
        have hle := mul_le_mul_of_nonneg_right hreal hs
        exact Set.disjoint_left.mpr fun r hr hr' => by
          change r ∈ Set.Ico (start s J i.1 i.2) (start s J i.1 i.2 + s) at hr
          change r ∈ Set.Ico (start s J j.1 j.2) (start s J j.1 j.2 + s) at hr'
          linarith [hr.2, hr'.1, show start s J i.1 i.2 + s ≤ start s J j.1 j.2 by
            simpa only [start, add_mul, one_mul] using hle]
      rcases lt_or_gt_of_ne hne with h | h
      · exact hordered i j h
      · exact (hordered j i h).symm

private theorem interval_cover (s : ℝ) (hs : 0 ≤ s) (J m : ℕ) (r : ℝ) :
    ∃ i, r ∈ interval s J m i := by
  by_cases hr : r ∈ Set.Ico 0 (m * (J * s))
  · obtain ⟨k, hk⟩ := (mem_iUnion_block (u := 0)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hs)).2 (by simpa only [zero_add] using hr)
    obtain ⟨j, hj⟩ := (mem_iUnion_block (u := (k : ℝ) * (J * s)) hs).2
      (by simpa only [zero_add, add_mul, one_mul] using hk)
    exact ⟨some (k, j), by simpa only [interval, start_eq, add_mul, one_mul, add_assoc] using hj⟩
  · exact ⟨none, hr⟩

private theorem group_union (s : ℝ) (hs : 0 ≤ s) {J m : ℕ} (k : Fin m) (r : ℝ) :
    (∃ j : Fin J, r ∈ interval s J m (some (k, j))) ↔
      r ∈ Set.Ico (k * (J * s)) ((k + 1) * (J * s)) := by
  simpa only [interval, start_eq, add_mul, one_mul, add_assoc] using
    (mem_iUnion_block (J := J) (r := r) (u := (k : ℝ) * (J * s)) hs)

private theorem selected_union (s : ℝ) (hs : 0 ≤ s) {J m : ℕ}
    (keep : Option (Fin m × Fin J) → Prop) :
    (⋃ i : {i // keep i}, interval s J m i.1) = (⋃ i : {i // ¬ keep i}, interval s J m i.1)ᶜ := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Subtype.exists]
  constructor
  · rintro ⟨i, hi, hr⟩ ⟨j, hj, hr'⟩
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    exact Set.disjoint_left.mp (interval_pairwise s hs J m hij) hr hr'
  · intro hn
    obtain ⟨i, hi⟩ := interval_cover s hs J m r
    exact ⟨i, Classical.byContradiction fun h => hn ⟨i, h, hi⟩, hi⟩

private theorem condExp_selected {s : ℝ} {J m : ℕ}
    (hξ : IsWhiteNoise ⊤ ξ P) {X : Ω → ℝ} (hX : Integrable X P)
    (keep : Option (Fin m × Fin J) → Prop) (hnone : keep none) (K : Set ℝ)
    (hK : (⋃ i : {i // keep i}, interval s J m i.1) = K) :
    P[X | noiseSigma ξ (K ×ˢ Set.univ)] =ᵐ[P]
      P[X | ⨆ i, ⨆ _ : keep i, noiseSigma ξ (interval s J m i ×ˢ Set.univ)] := by
  have : Nonempty {i // keep i} := ⟨⟨none, hnone⟩⟩
  rw [← hK, (iSup_subtype' (p := keep)
    (f := fun i _ => noiseSigma ξ (interval s J m i ×ˢ Set.univ)))]
  exact condExp_union (ι := {i // keep i}) hξ
    (fun i => interval s J m i.1) (fun i => measurable_interval i.1) hX

/-- The squared norm of the within-group part of a slab effect. -/
@[expose] public noncomputable def interaction (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (s : ℝ) {J m : ℕ}
    (X : Ω → ℝ) (k : Fin m) (j : Fin J) : ℝ :=
  let u := k * (J * s)
  let a := start s J k j
  let D := slabEffect P ξ a (a + s) X
  ∫ ω, (D ω - P[D | noiseSigma ξ (retained u a (a + s) ((k + 1) * (J * s)) ×ˢ Set.univ)] ω) ^ 2 ∂P

private theorem sum_block {m J : ℕ} (f : Fin m × Fin J → ℝ) :
    ∑ i : Fin m × Fin J, f i = ∑ k : Fin m, ∑ j : Fin J, f (k, j) :=
  Fintype.sum_prod_type f

private theorem energy_block {s : ℝ} (hs : 0 ≤ s) {m J : ℕ}
    (hξ : IsWhiteNoise ⊤ ξ P) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hXm : AEStronglyMeasurable[⨆ i, noiseSigma ξ (interval s J m i ×ˢ Set.univ)] X P)
    (k : Fin m) :
    ∑ j : Fin J, interaction P ξ s X k j ≤
      2 * ((∑ j : Fin J, ∫ ω, slabEffect P ξ (start s J k j) (start s J k j + s) X ω ^ 2 ∂P) -
        ∫ ω, slabEffect P ξ (k * (J * s)) ((k + 1) * (J * s)) X ω ^ 2 ∂P) := by
  classical
  let G : Option (Fin m × Fin J) → MeasurableSpace Ω :=
    fun i => noiseSigma ξ (interval s J m i ×ˢ Set.univ)
  let e : Fin J ↪ Option (Fin m × Fin J) :=
    ⟨fun j => some (k, j), fun _ _ h => congrArg Prod.snd (Option.some.inj h)⟩
  let B := Finset.univ.map e
  have hB (i : Option (Fin m × Fin J)) : i ∈ B ↔ ∃ j : Fin J, i = some (k, j) := by
    simp only [B, Finset.mem_map, Finset.mem_univ, true_and, e]
    exact exists_congr fun _ => eq_comm
  have hnone : none ∉ B := by simp [hB]
  have hspan : (⋃ i : {i // i ∈ B}, interval s J m i.1) =
      Set.Ico (k * (J * s)) ((k + 1) * (J * s)) := by
    ext r
    simp only [Set.mem_iUnion, Subtype.exists, hB]
    constructor
    · rintro ⟨i, ⟨j, rfl⟩, hr⟩
      exact (group_union s hs k r).1 ⟨j, hr⟩
    · obtain eq := (group_union s hs k r).2
      rintro hr
      obtain ⟨j, hj⟩ := eq hr
      exact ⟨some (k, j), ⟨j, rfl⟩, hj⟩
  have hcompl : (⋃ i : {i // i ∉ B}, interval s J m i.1) =
      (Set.Ico (k * (J * s)) ((k + 1) * (J * s)))ᶜ := by
    have he := selected_union s hs (fun i => i ∈ B)
    rw [hspan] at he
    rw [he, compl_compl]
  have hsingle (j : Fin J) : (⋃ i : {i // i ≠ e j}, interval s J m i.1) =
      (Set.Ico (start s J k j) (start s J k j + s))ᶜ := by
    rw [selected_union s hs (fun i => i ≠ e j)]
    congr 1
    ext r
    simp only [Set.mem_iUnion, Subtype.exists, not_not]
    constructor
    · rintro ⟨i, hi, hr⟩
      subst i
      exact hr
    · exact fun hr => ⟨e j, rfl, hr⟩
  have hretain (j : Fin J) :
      (⋃ i : {i // i ∉ B ∨ i = e j}, interval s J m i.1) =
        retained (k * (J * s)) (start s J k j) (start s J k j + s) ((k + 1) * (J * s)) := by
    rw [retained, ← hcompl]
    ext r
    simp only [Set.mem_iUnion, Subtype.exists, Set.mem_union]
    constructor
    · rintro ⟨i, hn | he, hr⟩
      · exact Or.inl ⟨i, hn, hr⟩
      · subst i
        exact Or.inr hr
    · rintro (⟨i, hn, hr⟩ | hr)
      · exact ⟨i, Or.inl hn, hr⟩
      · exact ⟨e j, Or.inr rfl, hr⟩
  have hIndep : iIndep G P := by
    apply Foundations.noiseIndependence ⊤ Ω P ξ hξ
    intro i j hij
    have hz : (interval s J m i ×ˢ (Set.univ : Set Plane)) ∩
        (interval s J m j ×ˢ Set.univ) = ∅ := by
      rw [Set.prod_inter_prod, (interval_pairwise s hs J m hij).inter_eq, Set.empty_prod]
    rw [hz, measure_empty]
  let D := fun i => X - P[X | ⨆ j ≠ i, G j]
  have hD (j : Fin J) : D (e j) =ᵐ[P] slabEffect P ξ (start s J k j) (start s J k j + s) X := by
    have h := condExp_selected hξ (hX.integrable one_le_two) (fun i => i ≠ e j)
      (by simp [e]) _ (hsingle j)
    rw [noiseSigma_Ico_compl] at h
    filter_upwards [h] with ω hω
    exact congrArg (X ω - ·) hω.symm
  have hDb : X - P[X | ⨆ i ∉ B, G i] =ᵐ[P]
      slabEffect P ξ (k * (J * s)) ((k + 1) * (J * s)) X := by
    have h := condExp_selected hξ (hX.integrable one_le_two) (fun i => i ∉ B) hnone _ hcompl
    rw [noiseSigma_Ico_compl] at h
    filter_upwards [h] with ω hω
    exact congrArg (X ω - ·) hω.symm
  have hInt (j : Fin J) : Integrable
      (slabEffect P ξ (start s J k j) (start s J k j + s) X) P :=
    (hX.integrable one_le_two).sub integrable_condExp
  have hDj (j : Fin J) :
      P[D (e j) | ⨆ i, ⨆ _ : i ∉ B ∨ i = e j, G i] =ᵐ[P]
        P[slabEffect P ξ (start s J k j) (start s J k j + s) X |
          noiseSigma ξ (retained (k * (J * s)) (start s J k j) (start s J k j + s)
            ((k + 1) * (J * s)) ×ˢ Set.univ)] :=
    (condExp_congr_ae (hD j)).trans
      (condExp_selected hξ (hInt j) (fun i => i ∉ B ∨ i = e j) (Or.inl hnone) _ (hretain j)).symm
  have hEG := Foundations.energyGrouping Ω (Option (Fin m × Fin J)) P X hX G
    (fun _ => Foundations.Regional.noiseSigma_le hξ) hIndep hXm B
  change (∑ i ∈ B, ∫ ω, (D i ω - P[D i | ⨆ l, ⨆ _ : l ∉ B ∨ l = i, G l] ω) ^ 2 ∂P) ≤
    2 * ((∑ i ∈ B, ∫ ω, D i ω ^ 2 ∂P) - ∫ ω, (X - P[X | ⨆ i ∉ B, G i]) ω ^ 2 ∂P) at hEG
  have hsum (f : Option (Fin m × Fin J) → ℝ) :
      ∑ i ∈ B, f i = ∑ j : Fin J, f (e j) := Finset.sum_map _ _ _
  rw [hsum, hsum] at hEG
  have e1 (j : Fin J) :
      ∫ ω, (D (e j) ω - P[D (e j) | ⨆ i, ⨆ _ : i ∉ B ∨ i = e j, G i] ω) ^ 2 ∂P =
        interaction P ξ s X k j := by
    apply integral_congr_ae
    filter_upwards [hD j, hDj j] with ω hω hω'
    rw [hω, hω']
  have e2 (j : Fin J) :
      ∫ ω, D (e j) ω ^ 2 ∂P =
        ∫ ω, slabEffect P ξ (start s J k j) (start s J k j + s) X ω ^ 2 ∂P :=
    integral_congr_ae ((hD j).fun_comp (· ^ 2))
  have e3 :
      ∫ ω, (X - P[X | ⨆ i ∉ B, G i]) ω ^ 2 ∂P =
        ∫ ω, slabEffect P ξ (k * (J * s)) ((k + 1) * (J * s)) X ω ^ 2 ∂P :=
    integral_congr_ae (hDb.fun_comp (· ^ 2))
  simpa only [e1, e2, e3] using hEG

/-- Reindex the sum over the fine partition as a sum over groups and their members. -/
public theorem sum_partition {m J : ℕ} (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (m * J), f j =
      ∑ k : Fin m, ∑ j : Fin J, f (k.1 * J + j.1) := by
  rw [Finset.sum_range, ← sum_block (fun i : Fin m × Fin J => f (i.1.1 * J + i.2.1))]
  have h := finProdFinEquiv.sum_comp (fun j : Fin (m * J) => f j.1)
  exact h.symm.trans (Finset.sum_congr rfl fun ⟨k, j⟩ _ =>
    congrArg f (by change j.1 + J * k.1 = k.1 * J + j.1; ring))

/-- The sum of within-group interactions is at most twice the decrease in energy. -/
public theorem interaction_sum_le {η : Mollifier} {d v s : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (hξ : IsRegularWhiteNoise ⊤ ξ P) (m J : ℕ) (ht : 2 ≤ m * (J * s)) :
    let X := twoEndedHeight η d v ξ 0 (m * (J * s)) 0 0
    ∑ k : Fin m, ∑ j : Fin J, interaction P ξ s X k j ≤
      2 * (partitionEnergy P ξ X s (m * J) - partitionEnergy P ξ X (J * s) m) := by
  intro X
  have hX : MemLp X 2 P := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ
    hξ.toIsWhiteNoise 0 _ (by simpa only [zero_add] using ht) 0 0 2 (by norm_num)
  have hc : Set.Icc (0 + 1 : ℝ) (m * (J * s) - 1) ⊆ ⋃ i, interval s J m i := by
    intro r _
    exact Set.mem_iUnion.2 (interval_cover s hs J m r)
  have hXm : AEStronglyMeasurable[⨆ i, noiseSigma ξ (interval s J m i ×ˢ Set.univ)] X P := by
    obtain ⟨f, hf, he⟩ := Rough.exists_measurable_log_mass (η := η) hd hv le_top hξ
      (interval s J m) measurable_interval measurableSet_Icc hc (by linarith : 0 < m * (J * s))
      (0 : Plane) (0 : Plane)
    refine ⟨f, hf.stronglyMeasurable, ?_⟩
    exact (Rough.height_ae_eq_log_mass hd hv le_top hξ.toIsWhiteNoise
      (by simpa only [zero_add] using ht) 0 0).trans he
  have step k := energy_block hs hξ.toIsWhiteNoise hX hXm k
  have hfine : partitionEnergy P ξ X s (m * J) =
      ∑ k : Fin m, ∑ j : Fin J, ∫ ω, slabEffect P ξ (start s J k j) (start s J k j + s) X ω ^ 2 ∂P := by
    rw [partitionEnergy, sum_partition]
    simp only [start, add_mul, one_mul]
  have hcoarse : partitionEnergy P ξ X (J * s) m =
      ∑ k : Fin m, ∫ ω, slabEffect P ξ (k * (J * s)) ((k + 1) * (J * s)) X ω ^ 2 ∂P := by
    rw [partitionEnergy, Finset.sum_range]
  rw [hfine, hcoarse, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => step k

end KPZ.Grouping
