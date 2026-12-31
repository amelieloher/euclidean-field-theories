module

public import SigmaModel.Proofs.Step.InitialHalf.Weight
import SigmaModel.Proofs.Bg.Polymer.Gas.ConnectedSelections

/-!
# InitialDensityHalf: exact cover identity

Disjoint supports force the component cover, and each deleted square is
charged once (L1096–L1098).
-/

@[expose] public section

namespace SigmaModel.InitialHalf

open Bg.Polymer ObsLoads
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) {n : ℕ}

private def partition (M : ℕ) (D : Finset (EdgeOf G)) (F : Finset (Finset (EdgeOf G))) : Prop :=
  pairwiseDisjoint (support T M) F ∧
    (∀ J ∈ F, connected (neighbourhood T (M - 1)) J) ∧ F.biUnion id = D

private theorem partition_unique (M : ℕ) (D : Finset (EdgeOf G)) :
    ∃! F, partition T M D F := by
  classical
  let A := (Finset.univ : Finset (Finset (Finset (EdgeOf G)))).filter (partition T M D)
  have h := Bg.ConnectedSelections.proof (R := ℕ) (neighbourhood T (M - 1))
    (fun _ => True) (fun E => E = D) (fun _ => 1)
    (fun e => ⟨e.1, neighbourhood_base T _ e⟩) (by simp) (by simp)
  have hcard : A.card = 1 := by
    have hsupport : support T M = supportUnion (neighbourhood T (M - 1)) := by
      funext J
      ext x
      simp [support, supportUnion]
    simp [Finset.filter_eq'] at h
    convert h.symm using 1
    congr 1
    ext F
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, partition, hsupport]
    simp only [Finset.ext_iff, Finset.mem_biUnion]
  obtain ⟨F, hF⟩ := Finset.card_eq_one.mp hcard
  refine ⟨F, ?_, ?_⟩
  · have : F ∈ A := by rw [hF]; simp
    exact (Finset.mem_filter.mp this).2
  · intro F' hF'
    have : F' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'⟩
    rwa [hF, Finset.mem_singleton] at this

private def goodCover (M : ℕ) (D : Finset (EdgeOf G))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) : Prop :=
  IsSignedCover D Γ ∧ ∀ α ∈ Γ, label T M α.1 α.2

private noncomputable def keys (M : ℕ) (F : Finset (Finset (EdgeOf G))) :
    Finset (Finset G × Finset (EdgeOf G)) :=
  F.image fun J => (support T M J, J)

omit [Fintype G] in
private theorem partition_to_cover {M : ℕ} {D : Finset (EdgeOf G)}
    {F : Finset (Finset (EdgeOf G))} (hF : partition T M D F) :
    goodCover T M D (keys T M F) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro α hα α' hα' hne
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hα'
    exact hF.1 J hJ J' hJ' (fun he => hne (by rw [he]))
  · intro α hα
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨e, he⟩ := (hF.2.1 J hJ).nonempty
    exact ⟨e, he⟩
  · intro e
    rw [← hF.2.2, Finset.mem_biUnion]
    constructor
    · rintro ⟨J, hJ, he⟩
      exact ⟨(support T M J, J), Finset.mem_image.mpr ⟨J, hJ, rfl⟩, he⟩
    · rintro ⟨α, hα, he⟩
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hα
      exact ⟨J, hJ, he⟩
  · intro α hα
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨rfl, hF.2.1 J hJ⟩

omit [Fintype G] in
private theorem cover_to_partition {M : ℕ} {D : Finset (EdgeOf G)}
    {Γ : Finset (Finset G × Finset (EdgeOf G))} (hΓ : goodCover T M D Γ) :
    partition T M D (Γ.image Prod.snd) := by
  refine ⟨?_, ?_, ?_⟩
  · intro J hJ J' hJ' hne
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨α', hα', rfl⟩ := Finset.mem_image.mp hJ'
    rw [← (hΓ.2 α hα).1, ← (hΓ.2 α' hα').1]
    exact hΓ.1.1 hα hα' (fun he => hne (congrArg Prod.snd he))
  · intro J hJ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hJ
    exact (hΓ.2 α hα).2
  · ext e
    rw [Finset.mem_biUnion, hΓ.1.2.2]
    constructor
    · rintro ⟨J, hJ, he⟩
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hJ
      exact ⟨α, hα, he⟩
    · rintro ⟨α, hα, he⟩
      exact ⟨α.2, Finset.mem_image.mpr ⟨α, hα, rfl⟩, he⟩

omit [Fintype G] in
private theorem keys_inverse {M : ℕ} {D : Finset (EdgeOf G)}
    {Γ : Finset (Finset G × Finset (EdgeOf G))} (hΓ : goodCover T M D Γ) :
    keys T M (Γ.image Prod.snd) = Γ := by
  ext α
  constructor
  · intro hα
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hJ
    rw [← (hΓ.2 γ hγ).1]
    exact hγ
  · intro hα
    refine Finset.mem_image.mpr ⟨α.2, Finset.mem_image.mpr ⟨α, hα, rfl⟩, ?_⟩
    rw [← (hΓ.2 α hα).1]

omit [Fintype G] in
private theorem hit_inside (S : StepGeometry) {M : ℕ} {u : ℝ}
    (hR : 0 < S.rStar) (hu : 0 < u)
    (hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ))
    {q : Config G n} {e f : EdgeOf G} {J : Finset (EdgeOf G)}
    (hf : f ∈ J) (hh : hit T S.rStar u q e f) :
    e ∈ insideEdges T (support T M J) := by
  obtain ⟨z, hz, hz'⟩ := hh
  have hd := hit_dist T hR hu hz'
  have hn : stepNorm z + 2 ≤ M := by
    exact_mod_cast (show (stepNorm z : ℝ) + 2 ≤ M by linarith)
  have hbase := graphDist_le T hz
  rw [graphDist_symm T e.1 f.1] at hbase
  have htip := graphDist_tip T e
  have ht := graphDist_triangle T f.1 e.1 (T.tip e)
  refine (mem_insideEdges T).mpr ⟨?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_union_left _
      ((mem_ball T).mpr (by omega))⟩
  · exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_union_left _
      ((mem_ball T).mpr (by omega))⟩

omit [Fintype G] in
private theorem partition_disjoint_bonds {M : ℕ} {D : Finset (EdgeOf G)}
    {F : Finset (Finset (EdgeOf G))} (hF : partition T M D F) :
    Set.PairwiseDisjoint (F : Set (Finset (EdgeOf G))) id := by
  intro J hJ J' hJ' hne
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact Finset.disjoint_left.mp (hF.1 J hJ J' hJ' hne)
    (Finset.mem_biUnion.mpr ⟨e, he, neighbourhood_base T _ e⟩)
    (Finset.mem_biUnion.mpr ⟨e, he', neighbourhood_base T _ e⟩)

private theorem second_sum (S : StepGeometry) {M : ℕ} {u : ℝ}
    (hR : 0 < S.rStar) (hu : 0 < u)
    (hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ))
    (q : Config G n) {D : Finset (EdgeOf G)} {F : Finset (Finset (EdgeOf G))}
    (hF : partition T M D F) :
    (∑ J ∈ F, ∑ e ∈ insideEdges T (support T M J), secondLoss T S u J e q) =
      ∑ e : EdgeOf G, secondLoss T S u D e q := by
  have hs (J : Finset (EdgeOf G)) :
      ∑ e ∈ insideEdges T (support T M J), secondLoss T S u J e q =
        ∑ e : EdgeOf G, secondLoss T S u J e q := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    unfold secondLoss
    rw [ite_eq_right]
    rintro ⟨f, hf, hh⟩
    exact he (hit_inside T S hR hu hm hf hh)
  simp only [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : ∃ f ∈ D, hit T S.rStar u q e f
  · obtain ⟨f, hf, hhit⟩ := h
    obtain ⟨J, hJ, hfJ⟩ := Finset.mem_biUnion.mp (hF.2.2.symm ▸ hf)
    have hJhit : ∃ f ∈ J, hit T S.rStar u q e f := ⟨f, hfJ, hhit⟩
    rw [Finset.sum_eq_single J]
    · have hDhit : ∃ f ∈ D, hit T S.rStar u q e f := ⟨f, hf, hhit⟩
      unfold secondLoss
      rw [ite_eq_left hJhit, ite_eq_left hDhit]
    · intro J' hJ' hne
      unfold secondLoss
      rw [ite_eq_right]
      rintro ⟨f', hf', hh'⟩
      have he := (mem_insideEdges T).mp (hit_inside T S hR hu hm hfJ hhit)
      have he' := (mem_insideEdges T).mp (hit_inside T S hR hu hm hf' hh')
      exact Finset.disjoint_left.mp (hF.1 J' hJ' J hJ hne) he'.1 he.1
    · exact fun hn => (hn hJ).elim
  · have h0 (J : Finset (EdgeOf G)) (hJ : J ∈ F) : secondLoss T S u J e q = 0 := by
      unfold secondLoss
      rw [ite_eq_right]
      rintro ⟨f, hf, hh⟩
      exact h ⟨f, hF.2.2 ▸ Finset.mem_biUnion.mpr ⟨J, hJ, hf⟩, hh⟩
    rw [Finset.sum_eq_zero h0, secondLoss, ite_eq_right h]

private theorem removed_sum (S : StepGeometry) {M : ℕ} {u : ℝ}
    (hR : 0 < S.rStar) (hu : 0 < u)
    (hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ))
    (q : Config G n) {D : Finset (EdgeOf G)} {F : Finset (Finset (EdgeOf G))}
    (hF : partition T M D F) :
    (∑ J ∈ F, removed T S M u J q) =
      (∑ e ∈ D, firstLoss S u ‖T.diff q e‖) + ∑ e : EdgeOf G, secondLoss T S u D e q := by
  simp only [removed, Finset.sum_add_distrib]
  rw [second_sum T S hR hu hm q hF]
  have h := Finset.sum_biUnion (f := fun e => firstLoss S u ‖T.diff q e‖)
    (partition_disjoint_bonds T hF)
  simp only [id_eq, hF.2.2] at h
  rw [← h]

private theorem cover_factor (S : StepGeometry) {M : ℕ} {u β : ℝ}
    (hR : 0 < S.rStar) (hu : 0 < u)
    (hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ)) (q : Config G n) :
    let D := Finset.univ.filter (fun e : EdgeOf G => u < ‖T.diff q e‖)
    T.coverSum (weight T S M u β) u q =
      Real.exp (-β * ((∑ e ∈ D, firstLoss S u ‖T.diff q e‖) +
        ∑ e : EdgeOf G, secondLoss T S u D e q)) := by
  dsimp only
  let D := Finset.univ.filter (fun e : EdgeOf G => u < ‖T.diff q e‖)
  obtain ⟨F, hF, huniq⟩ := partition_unique T M D
  let A := (Finset.univ : Finset (Finset (Finset G × Finset (EdgeOf G)))).filter
    (IsSignedCover D)
  let B := (Finset.univ : Finset (Finset (Finset G × Finset (EdgeOf G)))).filter
    (goodCover T M D)
  have hB : B = {keys T M F} := by
    ext Γ
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      rw [← keys_inverse T h, huniq _ (cover_to_partition T h)]
    · rintro rfl
      exact partition_to_cover T hF
  have hsub : B ⊆ A := by
    intro Γ hΓ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hΓ).2.1⟩
  have hzero : ∀ Γ ∈ A, Γ ∉ B → ∏ α ∈ Γ, weight T S M u β α.1 α.2 q = 0 := by
    intro Γ hΓ hn
    have hbad : ¬ ∀ α ∈ Γ, label T M α.1 α.2 := fun hh =>
      hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hΓ).2, hh⟩)
    push Not at hbad
    obtain ⟨α, hα, hlabel⟩ := hbad
    apply Finset.prod_eq_zero hα
    unfold weight
    rw [ite_eq_right (fun h => hlabel h.1)]
  change (∑ Γ ∈ A, ∏ α ∈ Γ, weight T S M u β α.1 α.2 q) = _
  rw [← Finset.sum_subset hsub hzero, hB, Finset.sum_singleton]
  unfold keys
  rw [Finset.prod_image (fun a _ b _ h => congrArg Prod.snd h)]
  have hlong (J : Finset (EdgeOf G)) (hJ : J ∈ F) :
      ∀ e ∈ J, u < ‖T.diff q e‖ := by
    intro e he
    have hmem : e ∈ D := hF.2.2 ▸ Finset.mem_biUnion.mpr ⟨J, hJ, he⟩
    exact (Finset.mem_filter.mp hmem).2
  calc
    _ = ∏ J ∈ F, Real.exp (-β * removed T S M u J q) := by
      apply Finset.prod_congr rfl
      intro J hJ
      unfold weight
      rw [ite_eq_left ⟨⟨rfl, hF.2.1 J hJ⟩, hlong J hJ⟩]
    _ = Real.exp (-β * ∑ J ∈ F, removed T S M u J q) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ = _ := by rw [removed_sum T S hR hu hm q hF]

private theorem energy_gap (S : StepGeometry)
    (hS : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0)
    (hc : S.c₀ ≤ 1) (hR : 0 < S.rStar) {u : ℝ} (hu : 0 < u) (q : Config G n) :
    let D := Finset.univ.filter (fun e : EdgeOf G => u < ‖T.diff q e‖)
    (∑ e : EdgeOf G, ‖T.diff q e‖ ^ 2 / 2) - T.energy S 0 u q =
      (∑ e ∈ D, firstLoss S u ‖T.diff q e‖) + ∑ e : EdgeOf G, secondLoss T S u D e q := by
  dsimp only
  let D := Finset.univ.filter (fun e : EdgeOf G => u < ‖T.diff q e‖)
  have hh (e : EdgeOf G) : (∃ f : EdgeOf G, hit T S.rStar u q e f) ↔
      ∃ f ∈ D, hit T S.rStar u q e f := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit_long T hR hu.le hf⟩, hf⟩
    · rintro ⟨f, _, hf⟩
      exact ⟨f, hf⟩
  unfold Periods.energy
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [base_square T S hS hc, mask_iff_hit]
  unfold secondLoss surrogate firstLoss
  by_cases hl : u < ‖T.diff q e‖
  · by_cases ht : ∃ f, hit T S.rStar u q e f
    · rw [ite_eq_left hl, ite_eq_right (not_le.mpr hl), ite_eq_left ht,
        ite_eq_left ((hh e).mp ht)]
      ring
    · rw [ite_eq_left hl, ite_eq_right (not_le.mpr hl), ite_eq_right ht,
        ite_eq_right (fun h => ht ((hh e).mpr h))]
      ring
  · by_cases ht : ∃ f, hit T S.rStar u q e f
    · rw [ite_eq_right hl, ite_eq_left (le_of_not_gt hl), ite_eq_left ht,
        ite_eq_left ((hh e).mp ht)]
      ring
    · rw [ite_eq_right hl, ite_eq_left (le_of_not_gt hl), ite_eq_right ht,
        ite_eq_right (fun h => ht ((hh e).mpr h))]
      ring

theorem density_identity (S : StepGeometry)
    (hS : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0)
    (hc : S.c₀ ≤ 1) (hR : 0 < S.rStar) {M : ℕ} {u β : ℝ} (hu : 0 < u)
    (hm : S.rStar * Real.log (2 / u) + 3 ≤ (M : ℝ))
    (sym : Finset (Bool × Bool × Bool)) (q : Config G n) :
    Real.exp (-∑ e : EdgeOf G, β / 2 * ‖T.diff q e‖ ^ 2) =
      T.densityForm S 0 sym β u 0 0 0 (weight T S M u β) q := by
  unfold Periods.densityForm
  have hp : T.polySum sym 0 β u q = 0 := by
    simp [Periods.polySum]
  simp only [hp, sub_zero, RCLike.ofReal_real_eq_id, id_eq, Pi.zero_apply,
    ite_self, Finset.sum_const_zero, zero_mul, NormedSpace.exp_zero, mul_one]
  rw [cover_factor T S hR hu hm q]
  rw [← energy_gap T S hS hc hR hu q, ← Real.exp_add]
  congr 1
  have hsum : (∑ e : EdgeOf G, β / 2 * ‖T.diff q e‖ ^ 2) =
      β * ∑ e : EdgeOf G, ‖T.diff q e‖ ^ 2 / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsum]
  ring

end SigmaModel.InitialHalf

