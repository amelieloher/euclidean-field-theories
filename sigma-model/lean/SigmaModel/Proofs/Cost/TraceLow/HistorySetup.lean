module

public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! Admitting a square history above the cutoff of L5109–L5113. -/

public section

namespace SigmaModel.CostTraceLow

/-- Positive square sides, with microscopic side definitionally equal to the input period. -/
@[expose] def traceSides (R L : ℕ) : ℕ → ℕ
  | 0 => R
  | i + 1 => max 1 (R / L ^ (i + 1))

/-- Every side is positive, including the unused levels beyond the finite history. -/
theorem traceSides_neZero (R L : ℕ) [NeZero R] (i : ℕ) :
    NeZero (traceSides R L i) := by
  cases i with
  | zero => exact inferInstanceAs (NeZero R)
  | succ i => exact ⟨by simp [traceSides]⟩

theorem traceSides_eq_div {R L i : ℕ} [NeZero R] (h : L ^ i ∣ R) :
    traceSides R L i = R / L ^ i := by
  cases i with
  | zero => simp [traceSides]
  | succ i =>
    have hp : 0 < L ^ (i + 1) := Nat.pos_of_dvd_of_pos h (NeZero.pos R)
    have hle : L ^ (i + 1) ≤ R := Nat.le_of_dvd (NeZero.pos R) h
    exact max_eq_right (Nat.div_pos hle hp)

private theorem traceSides_step {R L j : ℕ} [NeZero R]
    (hL : 0 < L) (hd : L ^ j ∣ R) {i : ℕ} (hi : i < j) :
    traceSides R L i = L * traceSides R L (i + 1) := by
  have h₁ : L ^ i ∣ R := (pow_dvd_pow L hi.le).trans hd
  have h₂ : L ^ (i + 1) ∣ R := (pow_dvd_pow L hi).trans hd
  rw [traceSides_eq_div h₁, traceSides_eq_div h₂]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hL i)
  calc
    _ = R := Nat.mul_div_cancel' h₁
    _ = L ^ (i + 1) * (R / L ^ (i + 1)) := (Nat.mul_div_cancel' h₂).symm
    _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- A valid margin supplies a compatible square history past the cutoff. -/
theorem history_from_margin {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A P D M₀ H Pper : ℝ) (hA : 3 ≤ A) (hM : 0 ≤ M₀)
    (hH : 2 ≤ H) (hPper : 4 < Pper) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ β ≥ H, ∀ B b : ℕ → ℝ,
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, P, D, N⟩
      (∀ k ≤ N, IsRemaining n β ((L : ℝ) ^ k) (B k) ∧ |b k - B k| ≤ M₀) →
      ∀ (i j R : ℕ) [NeZero R], 3 ≤ R → B₀ ≤ B i →
        LocMarginAt L N i j R R (B i) Pper →
        letI : ∀ k, NeZero (traceSides R L k) := traceSides_neZero R L
        ∃ J, i < J ∧ J ≤ j ∧
          (rectChain (traceSides R L) (traceSides R L)).IsAdmitted
            (fun _ => ordinaryGrid φ L) s A J := by
  obtain ⟨B₀, hB₀, ext⟩ := LocPrefixExtension.proof n L hn hL A hA P D M₀ H hM hH
    1 1 zero_lt_one zero_lt_one Pper (by linarith)
  refine ⟨B₀, hB₀, ?_⟩
  intro β hβ B b N s hb i j R _ hR hBi margin
  let : ∀ k, NeZero (traceSides R L k) := traceSides_neZero R L
  obtain ⟨J, hJ, hlag, hlong⟩ := ext β hβ B b hb i j R R hR hR hBi margin
  have hiJ : i < J := by have := hlag i le_rfl; omega
  have hd := margin.2.2.1
  refine ⟨J, hiJ, hJ, ⟨hJ.trans margin.2.1, ?_, ?_⟩⟩
  · exact rectChain_isCompatible φ L _ _ J
      (fun k hk => traceSides_step (by omega) hd (hk.trans_le hJ))
      (fun k hk => traceSides_step (by omega) hd (hk.trans_le hJ))
  · intro k hk
    have ht := traceSides_eq_div ((pow_dvd_pow L (hk.trans hJ)).trans hd)
    have hp : L ^ k ∣ R := (pow_dvd_pow L (hk.trans hJ)).trans hd
    have hcast : (traceSides R L k : ℝ) = (R : ℝ) / (L : ℝ) ^ k := by
      rw [ht, Nat.cast_div hp (by exact_mod_cast (pow_ne_zero k (by omega : L ≠ 0))), Nat.cast_pow]
    refine Periods.long_square _ _ _ ?_ ?_ <;> rw [hcast] <;> exact (hlong k hk).2.2.2.1

end SigmaModel.CostTraceLow
