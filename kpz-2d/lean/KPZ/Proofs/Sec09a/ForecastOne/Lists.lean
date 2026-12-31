module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable versions of the forecast lists

A countable family of almost surely measurable fibers admits a measurable
list with the same cardinality bound. This lets the local tests and their
matching events use one version of the list.
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.ForecastOne

/-- A forecast list can be replaced almost surely by a list with measurable fibers. -/
public theorem list_version {Ω α : Type*} [Countable α] [MeasurableSpace Ω]
    {P : Measure Ω} {m : MeasurableSpace Ω} {K : Ω → Finset α} {n' : ℝ} (hn' : 0 ≤ n')
    (hK : IsRandomFinsetIn P m K) (hcard : ∀ ω, ((K ω).card : ℝ) ≤ n') :
    ∃ L : Ω → Finset α, K =ᵐ[P] L ∧
      (∀ F : Finset α, MeasurableSet[m] {ω | L ω = F}) ∧
      ∀ ω, ((L ω).card : ℝ) ≤ n' := by
  classical
  choose B hB hEq using hK
  let G (F : Finset α) := B F ∩ ⋂ F' : Finset α, ⋂ _ : F' ≠ F, (B F')ᶜ
  have hG (F : Finset α) : MeasurableSet[m] (G F) :=
    (hB F).inter (.iInter fun F' => .iInter fun _ => (hB F').compl)
  let A (F : Finset α) := if (F.card : ℝ) ≤ n' then G F else ∅
  have hA (F : Finset α) : MeasurableSet[m] (A F) := by
    dsimp only [A]
    split_ifs
    · exact hG F
    · exact MeasurableSet.empty
  have hmem {ω F} (h : ω ∈ A F) : ω ∈ G F ∧ (F.card : ℝ) ≤ n' := by
    unfold A at h
    split_ifs at h with hc
    · exact ⟨h, hc⟩
    · exact (Set.notMem_empty ω h).elim
  have hunique {ω F H} (hF : ω ∈ A F) (hH : ω ∈ A H) : F = H := by
    by_contra hne
    have hz := Set.mem_iInter.1 (Set.mem_iInter.1 (hmem hF).1.2 H) (fun h => hne h.symm)
    exact hz (hmem hH).1.1
  let L : Ω → Finset α := fun ω => if h : ∃ F, ω ∈ A F then h.choose else ∅
  have hchoose {ω F} (h : ω ∈ A F) : L ω = F := by
    have he : ∃ F, ω ∈ A F := ⟨F, h⟩
    dsimp only [L]
    rw [dite_eq_left he]
    exact hunique he.choose_spec h
  refine ⟨L, ?_, ?_, ?_⟩
  · have hh : ∀ᵐ ω ∂P, ∀ F : Finset α, K ω = F ↔ ω ∈ B F := by
      exact ae_all_iff.2 fun F => (hEq F).mono fun _ e => e.to_iff
    filter_upwards [hh] with ω hω
    symm
    apply hchoose
    change ω ∈ (if ((K ω).card : ℝ) ≤ n' then G (K ω) else ∅)
    rw [ite_eq_left (hcard ω)]
    refine ⟨(hω (K ω)).1 rfl, Set.mem_iInter.2 fun H => Set.mem_iInter.2 fun hn => ?_⟩
    exact fun h => hn ((hω H).2 h).symm
  · intro F
    have hset : {ω | L ω = F} = A F ∪
        (if F = ∅ then (⋃ H : Finset α, A H)ᶜ else ∅) := by
      ext ω
      by_cases hw : ∃ H, ω ∈ A H
      · have hu : ω ∈ ⋃ H : Finset α, A H := Set.mem_iUnion.2 hw
        have hLF : L ω = hw.choose := hchoose hw.choose_spec
        have he : L ω = F ↔ ω ∈ A F := ⟨fun h => by rw [← h, hLF]; exact hw.choose_spec,
          hchoose⟩
        simp only [Set.mem_ofPred_eq, he, Set.mem_union]
        split_ifs with h
        · exact (or_iff_left (fun hm => hm hu)).symm
        · exact (or_iff_left (Set.notMem_empty _)).symm
      · have hnot (H : Finset α) : ω ∉ A H := fun h => hw ⟨H, h⟩
        have hu : ω ∉ ⋃ H : Finset α, A H := fun hm => hw (Set.mem_iUnion.1 hm)
        simp only [Set.mem_ofPred_eq, L, dite_eq_right hw, Set.mem_union, hnot F, false_or]
        split_ifs with h
        · exact iff_of_true h.symm hu
        · exact ⟨fun he => (h he.symm).elim, fun he => (Set.notMem_empty _ he).elim⟩
    rw [hset]
    apply (hA F).union
    split_ifs
    · exact (MeasurableSet.iUnion hA).compl
    · exact MeasurableSet.empty
  · intro ω
    dsimp only [L]
    split_ifs with h
    · exact (hmem h.choose_spec).2
    · simpa only [Finset.card_empty, Nat.cast_zero] using hn'

public theorem measurable_list_sum {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {K : Ω → Finset α} (hK : ∀ F, MeasurableSet {ω | K ω = F}) {g : α → Ω → ℝ}
    (hg : ∀ i, Measurable (g i)) :
    Measurable (fun ω => ∑ i ∈ K ω, g i ω) := by
  intro s hs
  have he : (fun ω => ∑ i ∈ K ω, g i ω) ⁻¹' s =
      ⋃ F : Finset α, {ω | K ω = F} ∩ (fun ω => ∑ i ∈ F, g i ω) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨K ω, rfl, h⟩, fun ⟨F, he, h⟩ => he ▸ h⟩
  rw [he]
  exact .iUnion fun F => (hK F).inter ((Finset.measurable_sum _ fun i _ => hg i) hs)

end KPZ.ForecastOne
