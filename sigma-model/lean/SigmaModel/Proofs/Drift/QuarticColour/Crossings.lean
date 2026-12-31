module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Ordered
import SigmaModel.Proofs.Bg.Gauss2.Wick.PartitionSum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Quartic Wick crossings for `DriftQuarticColour`

The four occurrences in each factor are labelled separately, as at L2548–L2553.
-/

public section

open Finset Matrix MeasureTheory
open SigmaModel.Bg SigmaModel.Bg.WickPairings

namespace SigmaModel.DriftQuarticColour

noncomputable section

private theorem pairing_relabel {ι ι' κ : Type*} [LinearOrder ι] [LinearOrder ι']
    (S : Matrix κ κ ℝ) (hS : S.IsSymm) (a : ι' → κ) (e : ι ↪ ι') (s : Finset ι) :
    sumWeights (blockWeight S a) (s.map e) = sumWeights (blockWeight S (a ∘ e)) s := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  rw [sumWeights_step _ (mem_map_of_mem e hi), sumWeights_step _ hi, ← map_erase, sum_map]
  refine sum_congr rfl fun j hj => ?_
  rw [blockWeight_pair S hS, blockWeight_pair S hS]
  have hpair : ({e i, e j} : Finset ι') = ({i, j} : Finset ι).map e := by simp
  rw [hpair, ← Finset.map_sdiff]
  have hsub : ({i, j} : Finset ι) ⊆ s := by simp [insert_subset_iff, hi, mem_of_mem_erase hj]
  rw [ih _ (sdiff_ssubset hsub (insert_nonempty _ _))]
  rfl

private theorem wick_relabel {ι ι' κ : Type*} [LinearOrder ι] [LinearOrder ι']
    (S : Matrix κ κ ℝ) (hS : S.IsSymm) (a : ι' → κ) (e : ι ↪ ι') (s : Finset ι)
    (u : κ → ℝ) :
    wickMonomial S a (s.map e) u = wickMonomial S (a ∘ e) s u := by
  classical
  change (∑ t ∈ (s.map e).powerset,
      (-1 : ℝ) ^ (t.card / 2) * sumWeights (blockWeight S a) t *
        ∏ i ∈ s.map e \ t, u (a i)) = _
  have hp : (s.map e).powerset = s.powerset.map (mapEmbedding e).toEmbedding := by
    simp only [map_eq_image, powerset_image]
    congr 1
    funext t
    change t.image e = t.map e
    exact (map_eq_image e t).symm
  rw [hp, sum_map]
  change _ = ∑ t ∈ s.powerset, (-1 : ℝ) ^ (t.card / 2) *
    sumWeights (blockWeight S (a ∘ e)) t * ∏ i ∈ s \ t, u ((a ∘ e) i)
  refine sum_congr rfl fun t _ => ?_
  change (-1 : ℝ) ^ ((t.map e).card / 2) * sumWeights (blockWeight S a) (t.map e) *
    (∏ i ∈ s.map e \ t.map e, u (a i)) = _
  simp only [card_map, pairing_relabel S hS, ← Finset.map_sdiff, prod_map,
    Function.comp_apply]

private def side (i : Fin 8) : Fin 2 := if i.val < 4 then 0 else 1

private def crosses (b : Finset (Fin 8)) : Prop :=
  ∀ i ∈ b, ∀ j ∈ b, i ≠ j → side i ≠ side j

private noncomputable def crossWeight {κ : Type*} (S : Matrix κ κ ℝ) (a : Fin 8 → κ)
    (b : Finset (Fin 8)) : ℝ :=
  open Classical in
  if b.card = 2 ∧ crosses b then blockWeight S a b else 0

private theorem cross_pair {κ : Type*} (S : Matrix κ κ ℝ) (hS : S.IsSymm)
    (a : Fin 8 → κ) (i j : Fin 8) :
    crossWeight S a {i, j} = if side i = side j then 0 else S (a i) (a j) := by
  by_cases hij : side i = side j
  · by_cases he : i = j
    · subst j
      simp [crossWeight]
    · have hb : ¬ crosses {i, j} := fun h => h i (by simp) j (by simp) he hij
      simp [crossWeight, hb, hij]
  · have he : i ≠ j := fun h => hij (congrArg side h)
    have hb : crosses {i, j} := by
      intro l hl r hr hne
      simp only [mem_insert, mem_singleton] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
      · exact (hne rfl).elim
      · exact hij
      · exact Ne.symm hij
      · exact (hne rfl).elim
    simp [crossWeight, pair_card he, hb, hij, blockWeight_pair S hS]

private theorem sumWeights_insert {ι : Type*} [DecidableEq ι] (w : Finset ι → ℝ)
    {s : Finset ι} {i : ι} (hi : i ∉ s) :
    sumWeights w (insert i s) = ∑ j ∈ s, w {i, j} * sumWeights w (s.erase j) := by
  rw [sumWeights_step w (mem_insert_self i s), erase_insert hi]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [sdiff_insert, sdiff_singleton_eq_erase, erase_insert_of_ne hij,
    erase_insert (fun h => hi (mem_of_mem_erase h))]

private theorem finEight : (univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide

private def labels {κ : Type*} (a b c d : κ) : Fin 8 → κ := ![a, a, b, b, c, c, d, d]

private theorem count_crossings {κ : Type*} (S : Matrix κ κ ℝ) (hS : S.IsSymm)
    (a b c d : κ) :
    sumWeights (crossWeight S (labels a b c d)) univ =
      4 * S a c ^ 2 * S b d ^ 2 + 4 * S a d ^ 2 * S b c ^ 2 +
        16 * (S a c * S a d * S b c * S b d) := by
  rw [finEight]
  simp (disch := decide) [sumWeights_insert, cross_pair S hS, side, labels,
    erase_insert_of_ne]
  ring

private theorem filter_mem {ι : Type*} {p : ι → Prop} {dp : DecidablePred p}
    {s : Finset ι} {a : ι} :
    a ∈ @Finset.filter ι p dp s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter ι p dp s a

open Classical in
private theorem ordered_sum {κ : Type*} (S : Matrix κ κ ℝ) (a : Fin 8 → κ) :
    (∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin 8)))).filter
      (fun π => IsPairing π ∧
        ∀ b ∈ π.parts, ∀ i ∈ b, ∀ j ∈ b, i ≠ j → side i ≠ side j), pairingWeight S a π) =
      sumWeights (crossWeight S a) univ := by
  classical
  calc
    _ = partitionSum (crossWeight S a) univ := by
      unfold crossWeight
      rw [partitionSum_filter]
      refine sum_congr (Finset.ext fun π => ?_) fun _ _ => rfl
      rw [filter_mem, filter_mem]
      constructor
      · rintro ⟨hm, hp, hc⟩
        exact ⟨hm, fun b hb => ⟨hp b hb, hc b hb⟩⟩
      · rintro ⟨hm, h⟩
        exact ⟨hm, fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩
    _ = _ := by
      rw [← partitionSum_pairs]
      apply partitionSum_congr
      intro b _ _
      by_cases h : b.card = 2 <;> simp [crossWeight, h]

private def leftLabels : Fin 4 ↪ Fin 8 := Fin.castLEEmb (by decide)

private def rightLabels : Fin 4 ↪ Fin 8 := Fin.natAddEmb 4

private theorem left_fiber :
    (univ.filter (fun i => side i = 0)) = (univ : Finset (Fin 4)).map leftLabels := by decide

private theorem right_fiber :
    (univ.filter (fun i => side i = 1)) = (univ : Finset (Fin 4)).map rightLabels := by decide

private theorem left_relabel {κ : Type*} (a b c d : κ) :
    labels a b c d ∘ leftLabels = ![a, a, b, b] := by
  funext i
  fin_cases i <;> rfl

private theorem right_relabel {κ : Type*} (a b c d : κ) :
    labels a b c d ∘ rightLabels = ![c, c, d, d] := by
  funext i
  fin_cases i <;> rfl

/-- The integrated product of two quartic Wick factors with doubled coordinates. -/
theorem quartic_pair {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (a b c d : κ) :
    let μ := gaussianCoords 0 S
    let W := fun u => wickMonomial S (![a, a, b, b] : Fin 4 → κ) univ u *
      wickMonomial S (![c, c, d, d] : Fin 4 → κ) univ u
    Integrable W μ ∧
      (∫ u, W u ∂μ) = 4 * S a c ^ 2 * S b d ^ 2 + 4 * S a d ^ 2 * S b c ^ 2 +
        16 * (S a c * S a d * S b c * S b d) := by
  have hSymm := hS.isHermitian.isSymm
  obtain ⟨_, hi, he⟩ := WickOrdered.proof S hS 8 2 (labels a b c d) side
  simp only [Fin.prod_univ_two, left_fiber, right_fiber, wick_relabel S hSymm,
    left_relabel, right_relabel] at hi he
  refine ⟨hi, he.trans ?_⟩
  rw [ordered_sum S (labels a b c d)]
  exact count_crossings S hSymm a b c d

end

end SigmaModel.DriftQuarticColour
