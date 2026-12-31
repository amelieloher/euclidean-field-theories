module

public import SigmaModel.Statements.Loc.CoverAssembly
import SigmaModel.Proofs.Loc.Difference.ComponentWeights

/-!
# LocRegionDifference, logarithms and deletion ratios (L2939–L2955, L2969–L2974)

The logarithm telescopes over successive deletions, and each positive ratio
charges the cardinality of its deleted region.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators
attribute [local instance 10000] Classical.propDecidable

theorem abs_log_sub_le_ratio {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |Real.log s - Real.log t| ≤ |s - t| / min s t := by
  have ordered {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      |Real.log s - Real.log t| ≤ |s - t| / min s t := by
    have ht := hs.trans_le hst
    rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hs hst)), neg_sub, neg_sub,
      ← Real.log_div ht.ne' hs.ne']
    convert Real.log_le_sub_one_of_pos (div_pos ht hs) using 1
    rw [sub_div, div_self hs.ne']
  rcases le_total s t with h | h
  · exact ordered hs h
  · simpa only [abs_sub_comm (Real.log t), abs_sub_comm t s, min_comm t s] using ordered ht h

theorem abs_log_sub_le_erase_sum {G : Type} (Z : Finset (Finset G) → ℝ)
    {S : Finset (Finset G)} (hZ : ∀ R ⊆ S, 0 < Z R) {B : ℝ}
    (hB : ∀ R ⊆ S, ∀ a ∈ R, |Real.log (Z R / Z (R.erase a))| ≤ B * a.card)
    {R : Finset (Finset G)} (hR : R ⊆ S) :
    |Real.log (Z S) - Real.log (Z R)| ≤ B * ∑ a ∈ S \ R, (a.card : ℝ) := by
  induction S using Finset.induction_on generalizing R Z with
  | empty =>
      have : R = ∅ := Finset.subset_empty.mp hR
      simp [this]
  | insert a S ha ih =>
      by_cases har : a ∈ R
      · have hR' : R.erase a ⊆ S := by
          intro b hb
          exact (Finset.mem_insert.mp (hR (Finset.mem_of_mem_erase hb))).resolve_left
            (Finset.ne_of_mem_erase hb)
        have he : insert a (R.erase a) = R := Finset.insert_erase har
        have hh (T : Finset (Finset G)) (h : T ⊆ S) :
            0 < Z (insert a T) := hZ _ (Finset.insert_subset_insert a h)
        have htel := ih (Z := fun T => Z (insert a T)) hh (fun T hT b hb => by
          have hba : b ≠ a := fun h => ha (h ▸ hT hb)
          rw [← Finset.erase_insert_of_ne hba.symm]
          exact hB _ (Finset.insert_subset_insert a hT) b (Finset.mem_insert_of_mem hb)) hR'
        rw [he] at htel
        have hsets : insert a S \ R = S \ R.erase a := by
          ext b
          by_cases hb : b = a
          · subst b
            simp [ha, har]
          · simp [hb]
        rwa [hsets]
      · have hR' : R ⊆ S := by
          intro b hb
          exact (Finset.mem_insert.mp (hR hb)).resolve_left (fun h => har (h ▸ hb))
        have hss : S ⊆ insert a S := Finset.subset_insert _ _
        have hab := hB _ (subset_refl _) a (Finset.mem_insert_self _ _)
        rw [Finset.erase_insert ha, Real.log_div (hZ _ (subset_refl _)).ne'
          (hZ _ hss).ne'] at hab
        have hSB := ih Z (fun T hT => hZ T (hT.trans hss))
          (fun T hT => hB T (hT.trans hss)) hR'
        rw [Finset.insert_sdiff_of_notMem _ har,
          Finset.sum_insert (fun h => ha (Finset.mem_sdiff.mp h).1), mul_add]
        calc
          |Real.log (Z (insert a S)) - Real.log (Z R)| =
              |(Real.log (Z (insert a S)) - Real.log (Z S)) +
                (Real.log (Z S) - Real.log (Z R))| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add hab hSB)

private theorem quotient_log_le {G : Type} {S : Finset (Finset G)}
    {a : Finset G} {B : ℝ} (Z : Finset (Finset G) → ℝ) (p : ∀ R, 0 < Z R)
      (h : ∀ R ⊆ S, ∀ r ∈ R, |Real.log (Z R / Z (R.erase r))| ≤ B * r.card)
      (U : Finset (Finset G)) (hu : U ⊆ S) (hau : a ∈ U) :
      Z (S \ U) / Z (S.erase a) ≤ Real.exp (B * ∑ r ∈ U.erase a, (r.card : ℝ)) := by
  let S' := S.erase a
  have hsub : S \ U ⊆ S' := by
    intro r hr
    obtain ⟨hrS, hrU⟩ := Finset.mem_sdiff.mp hr
    exact Finset.mem_erase.mpr ⟨fun he => hrU (he.symm ▸ hau), hrS⟩
  have he : S' \ (S \ U) = U.erase a := by
    ext r
    simp only [S', Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hrS⟩, h⟩
      exact ⟨hne, not_not.mp fun hrU => h ⟨hrS, hrU⟩⟩
    · rintro ⟨hne, hrU⟩
      exact ⟨⟨hne, hu hrU⟩, fun h => h.2 hrU⟩
  have hb' := abs_log_sub_le_erase_sum Z (S := S') (fun R _ => p R)
    (fun R hR => h R (hR.trans (Finset.erase_subset _ _))) hsub
  rw [he] at hb'
  rw [← Real.exp_log (div_pos (p _) (p _)), Real.log_div (p _).ne' (p _).ne']
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |Real.log (Z (S \ U)) - Real.log (Z S')| := le_abs_self _
    _ = |Real.log (Z S') - Real.log (Z (S \ U))| := abs_sub_comm _ _
    _ ≤ _ := hb'

private theorem switching_numerator (switch : LocSwitching.Stmt) {G : Type} [Fintype G]
    (Z₀ Z₁ C₀ C₁ : Finset (Finset G) → ℝ) (S : Finset (Finset G)) (a : Finset G)
    (ha : a ∈ S) (p₀ : ∀ R, 0 < Z₀ R) (p₁ : ∀ R, 0 < Z₁ R)
    (e₀ : ∀ R ⊆ S, Z₀ R = locPartitionSum C₀ R)
    (e₁ : ∀ R ⊆ S, Z₁ R = locPartitionSum C₁ R) :
    let S' := S.erase a
    let term (π : Finset (Finset (Finset G)) × Finset (Finset (Finset G))) :=
      (∏ U ∈ π.1, C₁ U) * (∏ U ∈ π.2, C₀ U) -
        (∏ U ∈ π.1, C₀ U) * (∏ U ∈ π.2, C₁ U)
    Z₁ S / Z₁ S' - Z₀ S / Z₀ S' = (∑ π ∈ locSwitchComponents S a,
      Z₁ (S \ π.1.biUnion id) * Z₀ (S \ π.1.biUnion id) * term π) / (Z₁ S' * Z₀ S') := by
  intro S' term
  let den := Z₁ S' * Z₀ S'
  have hs' : S' ⊆ S := Finset.erase_subset _ _
  have he' : (∑ π ∈ locSwitchComponents S a,
      locPartitionSum C₁ (S \ π.1.biUnion id) * locPartitionSum C₀ (S \ π.1.biUnion id) *
        term π) = ∑ π ∈ locSwitchComponents S a,
      Z₁ (S \ π.1.biUnion id) * Z₀ (S \ π.1.biUnion id) * term π := by
    refine Finset.sum_congr rfl fun π _ => ?_
    exact congrArg (fun z => z * term π)
      (congrArg₂ (· * ·) (e₁ _ Finset.sdiff_subset).symm (e₀ _ Finset.sdiff_subset).symm)
  have he : Z₁ S * Z₀ S' - Z₀ S * Z₁ S' = _ := calc
    _ = locPartitionSum C₁ S * locPartitionSum C₀ S' -
        locPartitionSum C₀ S * locPartitionSum C₁ S' :=
      congrArg₂ (· - ·)
        (congrArg₂ (· * ·) (e₁ S (subset_refl _)) (e₀ S' hs'))
        (congrArg₂ (· * ·) (e₀ S (subset_refl _)) (e₁ S' hs'))
    _ = (∑ π ∈ locSwitchComponents S a,
        locPartitionSum C₁ (S \ π.1.biUnion id) * locPartitionSum C₀ (S \ π.1.biUnion id) *
          term π) := by
      have hsw := switch C₀ C₁ S a ha
      dsimp only at hsw
      simpa only [S', term] using hsw
    _ = _ := he'
  calc
    _ = (Z₁ S * Z₀ S' - Z₀ S * Z₁ S') / den :=
      by
        have hdiv := div_sub_div (Z₁ S) (Z₀ S) (p₁ S').ne' (p₀ S').ne'
        simpa only [mul_comm (Z₁ S') (Z₀ S)] using hdiv
    _ = _ := congrArg (fun z => z / den) he

private theorem switching_factor_bound {G : Type} (Z₀ Z₁ : Finset (Finset G) → ℝ)
    (S U : Finset (Finset G)) (a : Finset G)
    (hu : U ⊆ S) (hau : a ∈ U) (B term : ℝ) (hB : 0 ≤ B)
    (p₀ : ∀ R, 0 < Z₀ R) (p₁ : ∀ R, 0 < Z₁ R)
    (b₀ : ∀ R ⊆ S, ∀ r ∈ R, |Real.log (Z₀ R / Z₀ (R.erase r))| ≤ B * r.card)
    (b₁ : ∀ R ⊆ S, ∀ r ∈ R, |Real.log (Z₁ R / Z₁ (R.erase r))| ≤ B * r.card) :
    let S' := S.erase a
    let R₁ := Z₁ S / Z₁ S'
    let R₀ := Z₀ S / Z₀ S'
    let den := Z₁ S' * Z₀ S'
    |Z₁ (S \ U) * Z₀ (S \ U) * term| / den / min R₁ R₀ ≤
      Real.exp (2 * B * ∑ r ∈ U, (r.card : ℝ)) * |term| := by
  intro S' R₁ R₀ den
  have hm : 0 < min R₁ R₀ := lt_min (div_pos (p₁ _) (p₁ _)) (div_pos (p₀ _) (p₀ _))
  have ha : a ∈ S := hu hau
  have hmin : (min R₁ R₀)⁻¹ ≤ Real.exp (B * a.card) := by
    rw [← Real.exp_log (inv_pos.mpr hm), Real.log_inv]
    apply Real.exp_le_exp.mpr
    rcases le_total R₁ R₀ with h | h
    · rw [min_eq_left h]
      exact (neg_le_abs _).trans (b₁ S (subset_refl _) a ha)
    · rw [min_eq_right h]
      exact (neg_le_abs _).trans (b₀ S (subset_refl _) a ha)
  have hq₁ := quotient_log_le Z₁ p₁ b₁ U hu hau
  have hq₀ := quotient_log_le Z₀ p₀ b₀ U hu hau
  rw [abs_mul, abs_of_pos (mul_pos (p₁ _) (p₀ _))]
  calc
    _ = ((Z₁ (S \ U) / Z₁ S') * (Z₀ (S \ U) / Z₀ S') * (min R₁ R₀)⁻¹) * |term| := by
      dsimp only [den]
      ring
    _ ≤ (Real.exp (B * ∑ r ∈ U.erase a, (r.card : ℝ)) *
        Real.exp (B * ∑ r ∈ U.erase a, (r.card : ℝ)) * Real.exp (B * a.card)) * |term| := by
      have hq₀' := (div_pos (p₀ (S \ U)) (p₀ S')).le
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      gcongr
      have hadd := Finset.sum_erase_add U (fun r => (r.card : ℝ)) hau
      linarith only [congrArg (fun x : ℝ => B * x) hadd,
        mul_nonneg hB (Nat.cast_nonneg (α := ℝ) a.card)]

private theorem sum_division_bound {P : Type} (W : Finset P) (F H : P → ℝ) {d m n : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hn : n = (∑ p ∈ W, F p) / d)
    (hF : ∀ p ∈ W, |F p| / d / m ≤ H p) :
    |n| / m ≤ ∑ p ∈ W, H p := by
  rw [hn, abs_div, abs_of_pos hd]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Finset.abs_sum_le_sum_abs _ _) hd.le) hm.le).trans ?_
  rw [Finset.sum_div, Finset.sum_div]
  exact Finset.sum_le_sum hF

theorem switching_log_bound (switch : LocSwitching.Stmt) {G : Type} [Fintype G]
    (Z₀ Z₁ : Finset (Finset G) → ℝ) (C₀ C₁ : Finset (Finset G) → ℝ)
    (S : Finset (Finset G)) (a : Finset G) (ha : a ∈ S) (B : ℝ) (hB : 0 ≤ B)
    (p₀ : ∀ R, 0 < Z₀ R) (p₁ : ∀ R, 0 < Z₁ R)
    (e₀ : ∀ R ⊆ S, Z₀ R = locPartitionSum C₀ R)
    (e₁ : ∀ R ⊆ S, Z₁ R = locPartitionSum C₁ R)
    (b₀ : ∀ R ⊆ S, ∀ r ∈ R, |Real.log (Z₀ R / Z₀ (R.erase r))| ≤ B * r.card)
    (b₁ : ∀ R ⊆ S, ∀ r ∈ R, |Real.log (Z₁ R / Z₁ (R.erase r))| ≤ B * r.card) :
    |Real.log (Z₁ S / Z₁ (S.erase a)) - Real.log (Z₀ S / Z₀ (S.erase a))| ≤
      ∑ π ∈ locSwitchComponents S a,
        Real.exp (2 * B * ∑ r ∈ π.1.biUnion id, (r.card : ℝ)) *
          |(∏ U ∈ π.1, C₁ U) * (∏ U ∈ π.2, C₀ U) -
            (∏ U ∈ π.1, C₀ U) * (∏ U ∈ π.2, C₁ U)| := by
  let S' := S.erase a
  let R₁ := Z₁ S / Z₁ S'
  let R₀ := Z₀ S / Z₀ S'
  let den := Z₁ S' * Z₀ S'
  let term (π : Finset (Finset (Finset G)) × Finset (Finset (Finset G))) :=
    (∏ U ∈ π.1, C₁ U) * (∏ U ∈ π.2, C₀ U) -
      (∏ U ∈ π.1, C₀ U) * (∏ U ∈ π.2, C₁ U)
  have hd : 0 < den := mul_pos (p₁ _) (p₀ _)
  have hR₁ : 0 < R₁ := div_pos (p₁ _) (p₁ _)
  have hR₀ : 0 < R₀ := div_pos (p₀ _) (p₀ _)
  have hm : 0 < min R₁ R₀ := lt_min hR₁ hR₀
  let W := locSwitchComponents S a
  let F (π : Finset (Finset (Finset G)) × Finset (Finset (Finset G))) :=
    Z₁ (S \ π.1.biUnion id) * Z₀ (S \ π.1.biUnion id) * term π
  let H (π : Finset (Finset (Finset G)) × Finset (Finset (Finset G))) :=
    Real.exp (2 * B * ∑ r ∈ π.1.biUnion id, (r.card : ℝ)) * |term π|
  have hnum : R₁ - R₀ = (∑ π ∈ W, F π) / den :=
    switching_numerator switch Z₀ Z₁ C₀ C₁ S a ha p₀ p₁ e₀ e₁
  have hF (π) (hπ : π ∈ W) : |F π| / den / min R₁ R₀ ≤ H π := by
    have hp : π ∈ locSwitchComponents S a := hπ
    obtain ⟨hau, hu⟩ := switch_component_union hp
    exact switching_factor_bound Z₀ Z₁ S (π.1.biUnion id) a hu hau B (term π) hB p₀ p₁ b₀ b₁
  exact (abs_log_sub_le_ratio hR₁ hR₀).trans (sum_division_bound W F H hd hm hnum hF)

end SigmaModel.LocRegionDifference
