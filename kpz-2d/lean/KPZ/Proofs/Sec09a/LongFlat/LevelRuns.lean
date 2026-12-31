module

public import KPZ.Defs.Sec09a.Level
public import KPZ.Proofs.Sec09a.LongFlat.SplitDeficit

/-!
# The short run and its translates

Integer forms of the interval comparisons in Step 6 of the proof of Lemma 9.13.
-/

public section

namespace KPZ.LongFlat

/-- The number of integers in the short run `[N/3,N/2]`. -/
@[expose] def shortLength (N : ℕ) : ℕ := N / 2 + 1 - centralStart N

theorem levelRun_eq_Ico (N : ℕ) :
    levelRun N = Finset.Ico (centralStart N) (centralStart N + shortLength N) := by
  ext k
  simp only [levelRun, Finset.mem_filter, Finset.mem_range, shortLength, centralStart, Finset.mem_Ico]
  omega

theorem shortLength_pos {N : ℕ} (hN : 64 ≤ N) : 0 < shortLength N := by
  simp only [shortLength, centralStart]
  omega

theorem centralLength_le_short {N : ℕ} (hN : 64 ≤ N) : centralLength N ≤ 3 * shortLength N := by
  simp only [centralLength, shortLength, centralStart]
  omega

theorem shortCutRun {N u : ℕ} (hN : 64 ≤ N) (hu : 16 * u ≤ N) :
    IsCutRun N (centralStart N) (shortLength N) ∧
    IsCutRun N (centralStart N - u) (shortLength N) ∧
    IsCutRun N (centralStart N + u) (shortLength N) := by
  simp only [IsCutRun, centralStart, shortLength]
  omega

theorem shortRun_shift_subset {N u k : ℕ} (hu : 16 * u ≤ N)
    (hk : k ∈ Finset.Ico (centralStart N + u) (centralStart N + u + shortLength N)) :
    k ∈ Finset.Ico (centralStart N) (centralStart N + centralLength N) := by
  rw [mem_centralRun]
  simp only [Finset.mem_Ico, centralStart, shortLength] at hk
  omega

theorem shortRun_endpoints {N s u k : ℕ} (hN : 64 ≤ N) (hu : 16 * u ≤ N) (hs : s ≤ u)
    (hk : k ∈ Finset.Ico (centralStart N) (centralStart N + shortLength N)) :
    u ≤ centralStart N ∧ u ≤ k ∧ k + s + u ≤ N := by
  simp only [Finset.mem_Ico, centralStart, shortLength] at hk ⊢
  omega

end KPZ.LongFlat
