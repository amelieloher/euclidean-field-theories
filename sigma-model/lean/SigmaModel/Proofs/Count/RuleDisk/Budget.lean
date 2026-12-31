module

public import SigmaModel.Proofs.Count.Contract.JetReadout
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Attained jet budgets and their weighted finite sums (L6953–L6957, L7034–L7037). -/

public section

open scoped ENNReal

namespace SigmaModel.CountRuleDiskAux

open CountRemainder CountContractReadout

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The infimum of rotation-jet budgets is itself a budget when all test orders are nonempty. -/
theorem attained_jet [Nonempty (Sph n)] {T : Periods G} {r : ℕ} {u : ℝ}
    (hu : 0 < u) (o : G) (E : Finset (EdgeOf G)) (f : Config G n → ℂ)
    (hfin : jet T r u o E f < ∞) :
    T.JetLe r u o E f (jet T r u o E f).toReal := by
  classical
  let q : Config G n := fun _ => Classical.choice inferInstance
  have ht (m : Fin (r + 1)) : Nonempty (JetTest (n := n) T u o E m.val) := by
    refine ⟨⟨(q, fun _ _ => 0), ?_, ?_⟩⟩
    · intro e he
      simp [q, Periods.diff, hu]
    · intro j x v
      simp
      positivity
  let S (m : Fin (r + 1)) := ⨆ y, ‖jetRead T r u o E f m y‖ₑ
  have hs : (∑ m, S m) ≤ jet T r u o E f := jetRead_sum_le_jet T r u o E f
  have hS (m : Fin (r + 1)) : S m < ∞ :=
    ((Finset.single_le_sum (f := S) (fun _ _ => bot_le) (Finset.mem_univ m)).trans hs).trans_lt hfin
  let a (m : ℕ) := if hm : m < r + 1 then (S ⟨m, hm⟩).toReal else 0
  refine ⟨a, ?_, ?_⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    have he : (∑ m : Fin (r + 1), a m.val) = ∑ m : Fin (r + 1), (S m).toReal :=
      Finset.sum_congr rfl fun m _ => by simp [a, Nat.le_of_lt_succ m.isLt]
    rw [he, ← ENNReal.toReal_sum (fun m _ => (hS m).ne)]
    exact ENNReal.toReal_mono hfin.ne hs
  · intro m hm p hp A hA
    let j : Fin (r + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    let y : JetTest (n := n) T u o E m := ⟨(p, A), hp, hA⟩
    have hv : ‖jetValue f y‖ₑ ≤ S j := by
      have h := le_iSup (fun y => ‖jetRead T r u o E f j y‖ₑ) (some y)
      simpa [jetRead, ht, S] using h
    have := ENNReal.toReal_mono (hS j).ne hv
    simpa [a, j, hm, jetValue, y] using this

/-- A finite weighted extended-nonnegative sum supplies real majorants for its finite subsums. -/
theorem weighted_subsum {ι : Type} (w : ι → ℝ) (b : ι → ℝ≥0∞) {B : ℝ}
    (hw : ∀ k, 0 < w k) (hB : 0 ≤ B)
    (h : (∑' k, ENNReal.ofReal (w k) * b k) ≤ ENNReal.ofReal B) :
    (∀ k, b k < ∞) ∧ ∀ S : Finset ι, ∑ k ∈ S, w k * (b k).toReal ≤ B := by
  have hf (k : ι) : b k < ∞ := by
    have hk := (ENNReal.le_tsum k (f := fun k => ENNReal.ofReal (w k) * b k)).trans h
    by_contra! hn
    rw [top_le_iff.mp hn, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (hw k)))] at hk
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hk)
  refine ⟨hf, fun S => ?_⟩
  have hs : (∑ k ∈ S, ENNReal.ofReal (w k) * b k) ≤ ENNReal.ofReal B := by
    apply le_trans _ h
    rw [ENNReal.tsum_eq_iSup_sum]
    exact le_iSup (fun S : Finset ι => ∑ k ∈ S, ENNReal.ofReal (w k) * b k) S
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_sum_of_nonneg
    (fun k _ => mul_nonneg (hw k).le ENNReal.toReal_nonneg)]
  refine le_trans (le_of_eq ?_) hs
  exact Finset.sum_congr rfl fun k _ => by
    rw [ENNReal.ofReal_mul (hw k).le, ENNReal.ofReal_toReal (hf k).ne]

end SigmaModel.CountRuleDiskAux
