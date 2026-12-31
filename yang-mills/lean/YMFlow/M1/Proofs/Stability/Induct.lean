module

public import YMFlow.M1.Proofs.Stability.Conj
import YMFlow.Lib.Haar.Haar01

/-!
# Stability: the induction `C̃_m - C_m = Σ_{i<m} Π conj_{m-1-i}(C̃_{i+1} - C_{(K̃_i)'}) Π`
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix

/-- The abstract induction of the note: from the one-step relations (e.covstep) of the two sequences. -/
theorem induct_transInv (b r : ℕ) (hb : Odd b) (hP : Symbols.Proj b r 1)
    (Ct Cs Dd : ℕ → (Dir → ℝ) → Matrix Dir Dir ℂ) (n : ℕ)
    (h0 : Ct 0 = Cs 0)
    (hcT : ∀ i < n, ∀ k ∈ kbox, k ≠ 0 →
      Dd i k = piK k * (1 + conjSymbol b r 1 (Ct i) k) * piK k)
    (hcS : ∀ i < n, ∀ k ∈ kbox, k ≠ 0 →
      Cs (i + 1) k = piK k * (1 + conjSymbol b r 1 (Cs i) k) * piK k)
    (hperp : ∀ i < n, ∀ k ∈ kbox, k ≠ 0 →
      piK k * (Ct (i + 1) k - Dd i k) * piK k = Ct (i + 1) k - Dd i k) :
    ∀ m ≤ n, ∀ k ∈ kbox, k ≠ 0 →
      Ct m k - Cs m k = ∑ i ∈ Finset.range m,
        piK k * conjSymbol b r (m - 1 - i) (fun u => Ct (i + 1) u - Dd i u) k * piK k := by
  intro m
  induction m with
  | zero => intro _ k _ _; simp [h0]
  | succ m ih =>
    intro hm k hk hk0
    have hmn : m < n := hm
    set δ : ℕ → (Dir → ℝ) → Matrix Dir Dir ℂ := fun i u => Ct (i + 1) u - Dd i u with hδ
    -- the step
    have h1 : Ct (m + 1) k - Cs (m + 1) k = δ m k + piK k * conjSymbol b r 1
        (fun u => Ct m u - Cs m u) k * piK k := by
      rw [hcS m hmn k hk hk0, conj_sub]
      have := hcT m hmn k hk hk0
      have e : Ct (m + 1) k = δ m k + Dd m k := by simp [hδ]
      rw [e, this]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    -- the inner sum
    set R : (Dir → ℝ) → Matrix Dir Dir ℂ := fun u =>
      ∑ i ∈ Finset.range m, piK u * conjSymbol b r (m - 1 - i) (δ i) u * piK u with hR
    have h2 : conjSymbol b r 1 (fun u => Ct m u - Cs m u) k = conjSymbol b r 1 R k := by
      refine Lib.Haar.conjSymbol_congr b r 1 _ _ k fun z hz => ?_
      rw [pow_one] at hz
      exact ih hmn.le _ (fineMom_mem_kbox b 1 hb hk (by rwa [pow_one])) (fineMom_ne_zero b 1 hb hk hk0 z)
    have h3 : piK k * conjSymbol b r 1 R k * piK k =
        ∑ i ∈ Finset.range m, piK k * conjSymbol b r (m - i) (δ i) k * piK k := by
      rw [hR, conj_finset_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sandwich b r hP _ k hb.pos, ← conj_succ b r _ hb]
      have : m - 1 - i + 1 = m - i := by
        have := Finset.mem_range.1 hi
        omega
      rw [this]
    rw [h1, h2, h3, Finset.sum_range_succ]
    have e0 : m + 1 - 1 - m = 0 := by omega
    rw [e0, conj_zero_scale]
    have e1 : ∀ i ∈ Finset.range m, m + 1 - 1 - i = m - i := fun i hi => by
      have := Finset.mem_range.1 hi
      omega
    have e2 : ∑ i ∈ Finset.range m,
        piK k * conjSymbol b r (m + 1 - 1 - i) (fun u => Ct (i + 1) u - Dd i u) k * piK k =
        ∑ i ∈ Finset.range m, piK k * conjSymbol b r (m - i) (δ i) k * piK k :=
      Finset.sum_congr rfl fun i hi => by rw [e1 i hi]
    rw [e2]
    rw [hperp m hmn k hk hk0, add_comm]

end YMFlow.M1.Stability
