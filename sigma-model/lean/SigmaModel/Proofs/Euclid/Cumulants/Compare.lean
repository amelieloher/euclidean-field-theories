module

public import SigmaModel.Statements.Euclid.Coupling
import SigmaModel.Proofs.Euclid.Cumulants.FiniteMomentCumulants
import Mathlib.Tactic.Ring

/-! Proof of EuclidCumulantCompare, P2:L2670–2677. -/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

namespace EuclidCumulants

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0}

private theorem cumulant_hybrid_bound (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f g : J → Ω → ℝ) (A ε : ℝ) (hA : 0 ≤ A)
    (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (f j) ≤ A)
    (hg : ∀ j, MemLp (g j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (g j) ≤ A)
    (hd : ∀ j, MemLp (fun x => g j x - f j x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun x => g j x - f j x) ≤ ε) (s : Finset J) :
    |Bg.jointCumulant μ (fun j => if j ∈ s then g j else f j) - Bg.jointCumulant μ f| ≤
      (s.card : ℝ) *
        ((∑ P : Finpartition (univ : Finset J), ((P.parts.card - 1).factorial : ℝ)) *
          (A^(Fintype.card J-1) * ε)) := by
  classical
  let C := ∑ P : Finpartition (univ : Finset J), ((P.parts.card - 1).factorial : ℝ)
  let H (t : Finset J) (j : J) := if j ∈ t then g j else f j
  have hH (t : Finset J) (j : J) :
      MemLp (H t j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (H t j) ≤ A := by
    by_cases hj : j ∈ t
    · simpa [H, hj] using hg j
    · simpa [H, hj] using hf j
  change |Bg.jointCumulant μ (H s) - Bg.jointCumulant μ f| ≤ _
  induction s using Finset.induction_on with
  | empty => simp [H]
  | insert i s hi ih =>
    have he : H (insert i s) = Function.update (H s) i (g i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [H]
      · simp [H, hj]
    have he' : H s = Function.update (H s) i (f i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [H, hi]
      · simp [Function.update_of_ne hj]
    have hm (j : J) :
        MemLp (Function.update (H s) i (fun x => g i x - f i x) j) (p : ℝ≥0∞) μ := by
      by_cases hj : j = i
      · subst j
        simpa using (hd i).1
      · simpa [Function.update_of_ne hj] using (hH s j).1
    have hb := cumulant_bound hp _ hm
    have hp' : (∏ j, euclidLp μ p
        (Function.update (H s) i (fun x => g i x - f i x) j)) ≤
        A^(Fintype.card J-1) * ε := by
      rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self, mul_comm]
      apply mul_le_mul _ (hd i).2 ENNReal.toReal_nonneg (by positivity)
      rw [← card_univ, ← card_erase_of_mem (mem_univ i), ← prod_const]
      exact prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj)]
        exact (hH s j).2)
    have hstep : |Bg.jointCumulant μ (H (insert i s)) - Bg.jointCumulant μ (H s)| ≤
        C * (A^(Fintype.card J-1) * ε) := by
      rw [he, he', Function.update_idem, cumulant_update_sub hp (H s) (fun j => (hH s j).1) i
        (g i) (f i) (hg i).1 (hf i).1]
      exact hb.trans (mul_le_mul_of_nonneg_left hp' (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    calc
      _ ≤ |Bg.jointCumulant μ (H (insert i s)) - Bg.jointCumulant μ (H s)| +
          |Bg.jointCumulant μ (H s) - Bg.jointCumulant μ f| := by
        have h := abs_add_le (Bg.jointCumulant μ (H (insert i s)) -
          Bg.jointCumulant μ (H s)) (Bg.jointCumulant μ (H s) - Bg.jointCumulant μ f)
        convert h using 2
        all_goals ring
      _ ≤ _ := by
        rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (add_le_add hstep ih).trans_eq (add_comm _ _)

private theorem compare_on_one_law (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f g : J → Ω → ℝ) (A ε : ℝ) (hA : 0 ≤ A)
    (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (f j) ≤ A)
    (hg : ∀ j, MemLp (g j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (g j) ≤ A)
    (hd : ∀ j, MemLp (fun x => g j x - f j x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun x => g j x - f j x) ≤ ε) :
    |Bg.jointCumulant μ g - Bg.jointCumulant μ f| ≤
      (∑ P : Finpartition (univ : Finset J), ((P.parts.card - 1).factorial : ℝ)) *
        Fintype.card J * A^(Fintype.card J-1) * ε := by
  have h := cumulant_hybrid_bound hp f g A ε hA hf hg hd univ
  simp only [mem_univ, ite_true, card_univ] at h
  convert h using 1
  ring

end EuclidCumulants

theorem EuclidCumulantCompare.proof : EuclidCumulantCompare.Stmt := by
  classical
  intro X Y J _ _ _ _ _ μ ν π hπ hc f g p A ε hp hA _ h
  let _ := hπ
  have hf j : MemLp (f j) (p : ℝ≥0∞) (π.map Prod.fst) := hc.1 ▸ (h j).1
  have hg j : MemLp (g j) (p : ℝ≥0∞) (π.map Prod.snd) := hc.2 ▸ (h j).2.1
  have hfm := EuclidCumulants.cumulant_map (μ := π) Prod.fst measurable_fst f hp hf
  have hgm := EuclidCumulants.cumulant_map (μ := π) Prod.snd measurable_snd g hp hg
  rw [hc.1] at hfm
  rw [hc.2] at hgm
  rw [hfm, hgm]
  apply EuclidCumulants.compare_on_one_law hp _ _ A ε hA
  · intro j
    refine ⟨(hf j).comp_of_map measurable_fst.aemeasurable, ?_⟩
    have he := eLpNorm_map_measure (hf j).aestronglyMeasurable
      measurable_fst.aemeasurable (p := (p : ℝ≥0∞))
    rw [hc.1] at he
    change eLpNorm (f j) _ μ = eLpNorm (fun x => f j x.1) _ π at he
    unfold euclidLp
    rw [← he]
    exact (h j).2.2.1
  · intro j
    refine ⟨(hg j).comp_of_map measurable_snd.aemeasurable, ?_⟩
    have he := eLpNorm_map_measure (hg j).aestronglyMeasurable
      measurable_snd.aemeasurable (p := (p : ℝ≥0∞))
    rw [hc.2] at he
    change eLpNorm (g j) _ ν = eLpNorm (fun x => g j x.2) _ π at he
    unfold euclidLp
    rw [← he]
    exact (h j).2.2.2.1
  · exact fun j => (h j).2.2.2.2


end SigmaModel

