module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable versions of the test list

The finite list in Lemma 9.10 is measurable up to null sets. A version with exactly
measurable fibres can be chosen to keep all deterministic admissibility conditions,
using the empty list on the exceptional part.
-/

open Filter MeasureTheory Set

namespace KPZ.LocalTest

/-- Replace a random list by an almost surely equal version with measurable fibres,
preserving any deterministic test that holds for the empty list. -/
public theorem randomList_version {Ω α : Type*} [mΩ : MeasurableSpace Ω] [Countable α]
    {P : Measure Ω} {H : MeasurableSpace Ω} {K : Ω → Finset α}
    (hK : IsRandomFinsetIn P H K) (good : Finset α → Prop) (hempty : good ∅)
    (hgood : ∀ ω, good (K ω)) :
    ∃ L : Ω → Finset α, K =ᵐ[P] L ∧ (∀ F, MeasurableSet[H] {ω | L ω = F}) ∧
      ∀ ω, good (L ω) := by
  classical
  choose B hB hBeq using hK
  let D := fun F : Finset α => B F ∩ ⋂ G : Finset α, ⋂ _ : G ≠ F, (B G)ᶜ
  let A := fun F => if good F then D F else (∅ : Set Ω)
  have hD (F : Finset α) : MeasurableSet[H] (D F) :=
    (hB F).inter (.iInter fun G => .iInter fun _ => (hB G).compl)
  have hA (F : Finset α) : MeasurableSet[H] (A F) := by
    unfold A
    split_ifs
    · exact hD F
    · exact MeasurableSet.empty
  have hmem {ω F} (h : ω ∈ A F) : ω ∈ D F ∧ good F := by
    unfold A at h
    split_ifs at h with hg
    · exact ⟨h, hg⟩
    · exact (Set.notMem_empty ω h).elim
  have hunique {ω F G} (hF : ω ∈ A F) (hG : ω ∈ A G) : F = G := by
    by_contra hne
    exact (mem_iInter.1 (mem_iInter.1 (hmem hF).1.2 G) (Ne.symm hne)) (hmem hG).1.1
  let L : Ω → Finset α := fun ω => if h : ∃ F, ω ∈ A F then h.choose else ∅
  have hchoose {ω F} (h : ω ∈ A F) : L ω = F := by
    have hex : ∃ F, ω ∈ A F := ⟨F, h⟩
    dsimp only [L]
    rw [dite_eq_left hex]
    exact hunique hex.choose_spec h
  refine ⟨L, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ ω ∂P, ∀ F, (K ω = F) ↔ ω ∈ B F :=
      ae_all_iff.2 fun F => (hBeq F).mono fun _ e => e.to_iff
    filter_upwards [hae] with ω hω
    symm
    apply hchoose
    rw [show A (K ω) = D (K ω) from ite_eq_left (hgood ω)]
    refine ⟨(hω _).mp rfl, mem_iInter.2 fun G => mem_iInter.2 fun hG => ?_⟩
    exact fun h => hG ((hω G).mpr h).symm
  · intro F
    have he : {ω | L ω = F} = A F ∪ (if F = ∅ then (⋃ G, A G)ᶜ else ∅) := by
      ext ω
      by_cases hw : ∃ G, ω ∈ A G
      · obtain ⟨G, hG⟩ := hw
        have hn : ω ∉ (⋃ G, A G)ᶜ := fun h => h (mem_iUnion.2 ⟨G, hG⟩)
        rw [mem_ofPred_eq, hchoose hG, mem_union]
        have hI : ω ∈ (if F = ∅ then (⋃ H, A H)ᶜ else ∅) ↔ False := by
          split_ifs <;> simp only [hn, notMem_empty]
        rw [hI, or_false]
        exact ⟨fun h => h ▸ hG, fun h => hunique hG h⟩
      · have hn : ω ∉ A F := fun h => hw ⟨F, h⟩
        have hnot : ω ∈ (⋃ G, A G)ᶜ := fun h => hw (mem_iUnion.1 h)
        simp only [L, dite_eq_right hw, mem_ofPred_eq, mem_union, hn, false_or]
        by_cases h : F = ∅
        · rw [ite_eq_left h, h]
          exact ⟨fun _ => hnot, fun _ => rfl⟩
        · rw [ite_eq_right h]
          exact ⟨fun e => (h e.symm).elim, fun e => (notMem_empty _ e).elim⟩
    rw [he]
    refine (hA F).union ?_
    split_ifs
    · exact (MeasurableSet.iUnion hA).compl
    · exact MeasurableSet.empty
  · intro ω
    by_cases h : ∃ F, ω ∈ A F
    · simp only [L, dite_eq_left h]
      exact (hmem h.choose_spec).2
    · simp only [L, dite_eq_right h]
      exact hempty

end KPZ.LocalTest
