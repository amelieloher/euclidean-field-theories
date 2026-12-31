module

public import YMFlow.M2.Statements.Common

/-!
# c.exit, Step 2: the induction down to the level `h_m ≥ h_*`

Step 2 of the proof of Corollary 4.8 (04:302-313): for a flow with `n = n(β)`, `β_0 = β` and
`Φ(β) ≤ h_0 < Φ(β) + κ log b`, every level `m` with `h_m ≥ h_*` is defined, `h_m/2 ≤ β_m ≤ 2h_m`, and the
clock (e.clock) holds in the telescoped form `|Φ(y_m) - Φ(β) + mκ log b| ≤ A (1/y_m - 1/β)`.
-/

public section

namespace YMFlow.M2.Proofs.Exit

variable {N : ℕ} {ε : ℝ}

/-- `h_k = β_* + (n - k) κ log b`. -/
theorem hseq_eq (N b : ℕ) (βstar : ℝ) (n k : ℕ) :
    hseq N b βstar n k = βstar + ((n : ℝ) - k) * (kappa N * Real.log b) := by
  unfold hseq; ring

/-- `y_0 = β_0`. -/
theorem ySeqTh_zero {K : Construction N ε} (F : Flow K) (θ : ℝ) (a : ℕ → ℕ → ℝ) :
    F.ySeqTh θ a 0 = F.βs 0 := by
  simp [Flow.ySeqTh, sSeq, sSeq'Th]

/-- **Step 2** (04:307-313), by induction on `m`. -/
theorem induct (K : Construction N ε) (θ : ℝ) (a : ℕ → ℕ → ℝ) (CY B A Y0 c hs : ℝ)
    (hK : 0 < kappa N * Real.log K.b)
    (hYF : ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → CY ≤ F.βs m →
      F.βs m / 2 ≤ F.ySeqTh θ a m ∧ F.ySeqTh θ a m ≤ 2 * F.βs m ∧
      |F.ySeqTh θ a (m + 1) - F.ySeqTh θ a m + kappa N * Real.log K.b +
          θ * kappa N ^ 2 * Real.log K.b / F.ySeqTh θ a m| ≤ CY / F.ySeqTh θ a m ^ 2)
    (hB : ∀ (F : Flow K) (m : ℕ), 1 ≤ F.βs m → |F.ySeqTh θ a m - F.βs m| ≤ B)
    (hstep : ∀ y y' : ℝ, Y0 ≤ y →
      |y' - y + kappa N * Real.log K.b + θ * kappa N * (kappa N * Real.log K.b) / y| ≤ CY / y ^ 2 →
      y / 2 ≤ y' ∧ y' ≤ y ∧
        |(y' - θ * kappa N * Real.log y') - (y - θ * kappa N * Real.log y) +
          kappa N * Real.log K.b| ≤ A * (1 / y' - 1 / y))
    (hY0 : 2 ≤ Y0) (hA : 0 ≤ A)
    (hc : ∀ y : ℝ, 0 < y → |θ * kappa N| * Real.log y ≤ 1 / 16 * y + c)
    (hs1 : K.βstar < hs) (hs2 : 2 * CY ≤ hs) (hs3 : 4 * Y0 ≤ hs)
    (hs4 : 4 * (kappa N * Real.log K.b) + 2 ≤ hs)
    (hs5 : 6 * (B + A + kappa N * Real.log K.b + c) ≤ hs)
    (F : Flow K) (β : ℝ) (hβ : 0 < β) (hF0 : F.βs 0 = β)
    (hh0 : exitPhiTh N θ β ≤ hseq N K.b K.βstar F.n 0)
    (hh0' : hseq N K.b K.βstar F.n 0 < exitPhiTh N θ β + kappa N * Real.log K.b) :
    ∀ m : ℕ, hs ≤ hseq N K.b K.βstar F.n m →
      F.Def m ∧ hseq N K.b K.βstar F.n m / 2 ≤ F.βs m ∧ F.βs m ≤ 2 * hseq N K.b K.βstar F.n m ∧
        0 < F.ySeqTh θ a m ∧
        |exitPhiTh N θ (F.ySeqTh θ a m) - exitPhiTh N θ β + m * (kappa N * Real.log K.b)| ≤
          A * (1 / F.ySeqTh θ a m - 1 / β) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, F.lo, F.hi, ?_, ?_⟩
    · rw [ySeqTh_zero, hF0]; exact hβ
    · rw [ySeqTh_zero, hF0]; simp
  | succ m ih =>
    intro hm1
    have e1 := hseq_eq N K.b K.βstar F.n (m + 1)
    have e0 := hseq_eq N K.b K.βstar F.n m
    have e00 := hseq_eq N K.b K.βstar F.n 0
    push_cast at e1 e00
    have hm : hs ≤ hseq N K.b K.βstar F.n m := by
      have : ((F.n : ℝ) - (m + 1)) * (kappa N * Real.log K.b) ≤
          ((F.n : ℝ) - m) * (kappa N * Real.log K.b) :=
        mul_le_mul_of_nonneg_right (by linarith) hK.le
      linarith
    obtain ⟨hD, hlo, hhi, hy0, hclk⟩ := ih hm
    -- `m + 1 ≤ n`, since `h_{m+1} > β_*`
    have hn : m + 1 ≤ F.n := by
      by_contra hcon
      have : (F.n : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp hcon)
      have : ((F.n : ℝ) - (m + 1)) * (kappa N * Real.log K.b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le
      linarith
    have hD1 : F.Def (m + 1) := by
      refine ⟨hn, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hD.2 k hk
      · exact ⟨hlo, hhi⟩
    have hCY : CY ≤ F.βs m := by linarith
    obtain ⟨hyl, hyu, hyst⟩ := hYF F m hD1 hCY
    have hYy : Y0 ≤ F.ySeqTh θ a m := by linarith
    have hyst' : |F.ySeqTh θ a (m + 1) - F.ySeqTh θ a m + kappa N * Real.log K.b +
        θ * kappa N * (kappa N * Real.log K.b) / F.ySeqTh θ a m| ≤
          CY / F.ySeqTh θ a m ^ 2 := by
      have e : θ * kappa N * (kappa N * Real.log K.b) / F.ySeqTh θ a m =
          θ * kappa N ^ 2 * Real.log K.b / F.ySeqTh θ a m := by ring
      rw [e]; exact hyst
    obtain ⟨hy'lo, hy'le, hinc⟩ := hstep _ _ hYy hyst'
    have hy'1 : 1 ≤ F.ySeqTh θ a (m + 1) := by linarith
    have hy'0 : 0 < F.ySeqTh θ a (m + 1) := by linarith
    -- the clock at `m + 1`
    have hclk1 : |exitPhiTh N θ (F.ySeqTh θ a (m + 1)) - exitPhiTh N θ β +
        ((m + 1 : ℕ) : ℝ) * (kappa N * Real.log K.b)| ≤
          A * (1 / F.ySeqTh θ a (m + 1) - 1 / β) := by
      unfold exitPhiTh at hclk ⊢
      push_cast
      have a1 := abs_le.mp hclk
      have a2 := abs_le.mp hinc
      rw [abs_le]; constructor <;> linarith
    -- `β_{m+1}` is at least `1`, so `|y_{m+1} - β_{m+1}| ≤ B`
    have hrough := abs_le.mp (F.rough m hD1)
    have hεK : ε * kappa N * Real.log K.b ≤ 1 / 4 * (kappa N * Real.log K.b) := by
      have := mul_le_mul_of_nonneg_right K.ε_le hK.le
      calc ε * kappa N * Real.log K.b = ε * (kappa N * Real.log K.b) := by ring
        _ ≤ 1 / 4 * (kappa N * Real.log K.b) := this
    have hβ1 : 1 ≤ F.βs (m + 1) := by linarith
    have hyb := abs_le.mp (hB F (m + 1) hβ1)
    -- `|Φ(y_{m+1}) - h_{m+1}| ≤ A + κ log b`
    have hAy : A * (1 / F.ySeqTh θ a (m + 1) - 1 / β) ≤ A := by
      have : 1 / F.ySeqTh θ a (m + 1) ≤ 1 := by rw [div_le_one hy'0]; exact hy'1
      have : 0 < 1 / β := by positivity
      calc A * (1 / F.ySeqTh θ a (m + 1) - 1 / β) ≤ A * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hA
        _ = A := mul_one A
    have hc1 := abs_le.mp hclk1
    push_cast at hc1
    unfold exitPhiTh at hc1 hh0 hh0'
    -- the logarithm
    have hlog0 : 0 ≤ Real.log (F.ySeqTh θ a (m + 1)) := Real.log_nonneg hy'1
    have hlog : |θ * kappa N * Real.log (F.ySeqTh θ a (m + 1))| ≤
        1 / 16 * F.ySeqTh θ a (m + 1) + c := by
      rw [abs_mul, abs_of_nonneg hlog0]; exact hc _ hy'0
    have hl := abs_le.mp hlog
    have hy5 : F.ySeqTh θ a (m + 1) ≤ 5 * hseq N K.b K.βstar F.n (m + 1) := by linarith
    refine ⟨hD1, ?_, ?_, hy'0, hclk1⟩ <;> linarith

end YMFlow.M2.Proofs.Exit
