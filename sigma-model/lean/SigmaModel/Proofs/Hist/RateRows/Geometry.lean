module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Finite support geometry for HistoryRateRows (P2:L2072–2077)
-/

public section

namespace SigmaModel.HistoryRateRows

open Hist

/-- Nonempty finite supports attain their set distance. -/
theorem exists_siteDist_eq_setDistance {R : ℕ} {S T : Finset (Site R R)}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ z ∈ S, ∃ y ∈ T, setDistance S T = siteDist z y := by
  classical
  obtain ⟨⟨z, y⟩, hzy, he⟩ :=
    Finset.exists_mem_eq_inf' (hS.product hT) (fun p => siteDist p.1 p.2)
  obtain ⟨hz, hy⟩ := Finset.mem_product.mp hzy
  exact ⟨z, hz, y, hy, by simpa only [setDistance, dite_eq_left (hS.product hT)] using he⟩

/-- The diameter bounds the distance between any two members. -/
theorem siteDist_le_setDiameter {R : ℕ} {S : Finset (Site R R)} {z y : Site R R}
    (hz : z ∈ S) (hy : y ∈ S) : siteDist z y ≤ setDiameter S := by
  unfold setDiameter
  exact (Finset.le_sup (f := siteDist z) hy).trans
    (Finset.le_sup (f := fun x => S.sup (siteDist x)) hz)

/-- Moving the singleton endpoint costs at most its displacement. -/
theorem singleton_setDistance_le {R : ℕ} {A : Finset (Site R R)} (hA : A.Nonempty)
    (y q : Site R R) : setDistance {y} A ≤ siteDist y q + setDistance {q} A := by
  classical
  obtain ⟨q', hq', a, ha, he⟩ :=
    exists_siteDist_eq_setDistance (Finset.singleton_nonempty q) hA
  rw [Finset.mem_singleton.mp hq'] at he
  rw [he]
  have hya : (y, a) ∈ ({y} : Finset (Site R R)) ×ˢ A := by
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self y, ha⟩
  refine le_trans ?_ (CompactLocalCentres.siteDist_triangle y q a)
  rw [setDistance, dite_eq_left ⟨(y, a), hya⟩]
  exact Finset.inf'_le (fun p => siteDist p.1 p.2) hya

/-- A radial exponential sum at a member bounds the cardinality by the diameter. -/
theorem card_le_exp_diameter {R : ℕ} [NeZero R] {S : Finset (Site R R)}
    {z : Site R R} (hz : z ∈ S) {a B : ℝ} (ha : 0 ≤ a)
    (hB : ∑ v : Site R R, Real.exp (-a * siteDist z v) ≤ B) :
    (S.card : ℝ) ≤ B * Real.exp (a * setDiameter S) := by
  calc
    (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ S, Real.exp (a * setDiameter S) * Real.exp (-a * siteDist z v) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      have hd : (siteDist z v : ℝ) ≤ setDiameter S :=
        Nat.cast_le.mpr (siteDist_le_setDiameter hz hv)
      nlinarith
    _ ≤ B * Real.exp (a * setDiameter S) := by
      rw [← Finset.mul_sum, mul_comm B]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => (Real.exp_pos _).le)).trans hB

end SigmaModel.HistoryRateRows
