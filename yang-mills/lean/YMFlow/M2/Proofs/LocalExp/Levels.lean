module

public import YMFlow.M2.Statements.Main

/-!
# p.local, Step 1 (12:333-336): the levels `m + i`, `i ≤ i_*`

By (e.rough) every step lowers `β` by at least `0` and at most `2κ log b` (`ε ≤ 1/4`). If `U_{m+i_*}` is
not below the exit level `M`, then `β_M ≥ β_m - 2κ i_* log b ≥ β_m/2`, and c.exit defines `U_{m'}` for
`m' ≤ M + β_M/C_x`, which contains `m + i_*` when `i_* ≤ β_m/(2C_x)`.
-/

public section

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The levels below a defined level are defined. -/
theorem def_mono (Fl : Flow K) {a b : ℕ} (h : Fl.Def a) (hb : b ≤ a) : Fl.Def b :=
  ⟨le_trans hb h.1, fun k hk => h.2 k (lt_of_lt_of_le hk hb)⟩

/-- (e.rough) over `i` steps: `β_m - 2iκ log b ≤ β_{m+i} ≤ β_m`. -/
theorem rough_steps (Fl : Flow K) (hκ : 0 ≤ kappa N * Real.log K.b) (m : ℕ) :
    ∀ i, Fl.Def (m + i) →
      Fl.βs m - i * (2 * kappa N * Real.log K.b) ≤ Fl.βs (m + i) ∧ Fl.βs (m + i) ≤ Fl.βs m := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have h1 : Fl.Def (m + i + 1) := by rwa [← add_assoc] at h
    obtain ⟨a, b⟩ := ih (def_mono Fl h1 (by omega))
    have hr := Fl.rough (m + i) h1
    have hε0 := K.ε_pos
    have hε1 := K.ε_le
    have hεκ : ε * kappa N * Real.log K.b ≤ kappa N * Real.log K.b := by
      rw [mul_assoc]; nlinarith
    have hεκ0 : 0 ≤ ε * kappa N * Real.log K.b := by rw [mul_assoc]; positivity
    obtain ⟨r1, r2⟩ := abs_le.1 hr
    rw [← add_assoc]
    push_cast
    constructor <;> nlinarith

/-- **Step 1.** -/
theorem step1 (Fl : Flow K) (hκ : 0 ≤ kappa N * Real.log K.b) (M : ℕ) (Cx : ℝ) (hCx : 0 < Cx)
    (hβM : 0 ≤ Fl.βs M) (hdef : ∀ m' : ℕ, (m' : ℝ) ≤ M + Fl.βs M / Cx → Fl.Def m') (m : ℕ)
    (hmM : m ≤ M) (I : ℕ) (hI1 : (I : ℝ) * (2 * kappa N * Real.log K.b) ≤ Fl.βs m / 2)
    (hI2 : (I : ℝ) ≤ Fl.βs m / (2 * Cx)) :
    Fl.Def (m + I) ∧ ∀ i ≤ I, Fl.βs m / 2 ≤ Fl.βs (m + i) ∧ Fl.βs (m + i) ≤ Fl.βs m := by
  have hDM : Fl.Def M := hdef M (by have := div_nonneg hβM hCx.le; linarith)
  have hD : Fl.Def (m + I) := by
    by_cases hle : m + I ≤ M
    · exact def_mono Fl hDM hle
    · have hk : M = m + (M - m) := by omega
      have hr := rough_steps Fl hκ m (M - m) (by rw [← hk]; exact hDM)
      rw [← hk] at hr
      have hMm : ((M - m : ℕ) : ℝ) ≤ I := by exact_mod_cast (by omega : M - m ≤ I)
      have h1 : Fl.βs m / 2 ≤ Fl.βs M := by nlinarith [hr.1]
      have h2 : (I : ℝ) ≤ Fl.βs M / Cx := by
        refine hI2.trans ?_
        rw [div_le_div_iff₀ (by positivity) hCx]
        nlinarith
      refine hdef (m + I) ?_
      have : ((m + I : ℕ) : ℝ) ≤ M + I := by exact_mod_cast (by omega : m + I ≤ M + I)
      linarith
  refine ⟨hD, fun i hi => ?_⟩
  have hr := rough_steps Fl hκ m i (def_mono Fl hD (by omega))
  have : (i : ℝ) ≤ I := by exact_mod_cast hi
  constructor
  · nlinarith [hr.1]
  · exact hr.2

end YMFlow.M2.Proofs.LocalExp
