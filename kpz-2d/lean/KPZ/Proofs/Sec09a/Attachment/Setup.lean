module

public import KPZ.Defs.Sec09a.Setting

/-!
# Short attachments: the size `N = s⁴` and the run

Auxiliary lemma of the proof of Lemma 9.7: with `r = s - 2a`, the integer `N = s⁴` satisfies
`N ≥ 256`, `16 r ≤ N`, and the run of `⌊N/4⌋` integers from `⌈N/8⌉` is an `IsCutRun`.
(The paper takes `k` uniform on the integers of `[N/3, N/2]`; any
`IsCutRun` serves, since only Lemma 9.5 and Lemma 9.6 are applied.)
-/

namespace KPZ

namespace AttachSetup

/-- The size `N = s⁴`, the crossing length `r = s - 2a` and the run. -/
public lemma exists_size (a s r : ℕ) (ha : 4 ≤ a) (has : 4 * a ≤ s) (hr : r + 2 * a = s) :
    ∃ N : ℕ, N = s ^ 4 ∧ 4 ≤ r ∧ r ≤ s ∧ 256 ≤ N ∧ 16 * r ≤ N ∧
      IsCutRun N ((N + 7) / 8) (N / 4) := by
  have hs4 : 4 ≤ s := by omega
  have h64 : 64 ≤ s ^ 3 := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left hs4 3
  have hNs' : s ^ 4 = s * s ^ 3 := by ring
  have hN256 : 256 ≤ s ^ 4 := by nlinarith
  have hrs : r ≤ s := by omega
  have hrN : 16 * r ≤ s ^ 4 := by nlinarith
  refine ⟨s ^ 4, rfl, by omega, hrs, hN256, hrN, ?_⟩
  generalize s ^ 4 = N at hN256 hrN ⊢
  unfold IsCutRun; omega

end AttachSetup

end KPZ
