module

public import YMFlow.M2.Proofs.PertStep.Unique
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# x.pertstep, helper: tools for Step 2

* `G'_{0,2} = K' ⊗ ⟨,⟩` (`toForm_prime_apply`), and its norm is at most that of `K'` (`wnorm_toForm_prime_le`).
* The class (e.class) at a smaller constant and rate (`inClass_mono`); the domain `SecondDerivBounds` from
  (e.class) and Maxwell coefficient one (`secondDerivBounds_of`, with `|k| ≤ 2‖k‖_∞`).
* `GaugeInvUpTo` reads the forms of degrees `1, …, n` only (`gaugeInvUpTo_congr`); smaller rate and larger
  constants of a local action (`lowerLA`); the recursion of the forms `F_h = G'_h - Σ a^{(h-i)}_i F_{h-i}`
  (`recF`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

/-! ## The form `K' ⊗ ⟨,⟩` -/

/-! ## The class and the domain -/

/-- The domain of the block average from (e.class) and Maxwell coefficient one. -/
theorem secondDerivBounds_of {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {K1 : Kern}
    (hk : W.kernel = K1) {η ν : ℝ} (hcl : InClass η ν K1) (hc : c ≤ η) (hM : K1.HasMaxwell 1) :
    ∃ C : ℝ, SecondDerivBounds W C := by
  obtain ⟨-, C₁, hC₁⟩ := hM
  refine ⟨max η⁻¹ (8 * |C₁|), fun A => ?_, fun k => ?_⟩
  · obtain ⟨a, b⟩ := hcl.quad_bounds A
    have hcs := Lib.Resolvent.curlSq_nonneg A
    rw [hk]
    have h1 : η⁻¹ ≤ max η⁻¹ (8 * |C₁|) := le_max_left _ _
    constructor <;> nlinarith
  · rw [LocalTerms.symbol_eq_symbolK, hk]
    have e : K1.symbolK k - symbolK0 k = K1.symbolK k - ((1 : ℝ) : ℂ) • symbolK0 k := by
      rw [Complex.ofReal_one, one_smul]
    rw [e]
    refine (hC₁ k).trans ?_
    have h0 := Lib.Misc.kEuc_nonneg k
    have h1 := Lib.Misc.kEuc_le_two_norm k
    have h2 : kEuc k ^ 3 ≤ (2 * ‖k‖) ^ 3 := pow_le_pow_left₀ h0 h1 3
    have h3 : 0 ≤ ‖k‖ ^ 3 := by positivity
    have h4 : 8 * |C₁| ≤ max η⁻¹ (8 * |C₁|) := le_max_right _ _
    have h5 : 0 ≤ kEuc k ^ 3 := by positivity
    calc C₁ * kEuc k ^ 3 ≤ |C₁| * kEuc k ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) h5
      _ ≤ |C₁| * (2 * ‖k‖) ^ 3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (8 * |C₁|) * ‖k‖ ^ 3 := by ring
      _ ≤ max η⁻¹ (8 * |C₁|) * ‖k‖ ^ 3 := mul_le_mul_of_nonneg_right h4 h3

/-! ## Gauge invariance, lowered local actions, the recursion -/

/-- The table of the forms `F_0, …, F_n` (structural recursion on `n`): `recT n k = F_k` for `k ≤ n`. -/
def recT (Gp : ℕ → (l : ℕ) → Form N l) (r : ℕ → ℕ → ℝ) : ℕ → ℕ → (l : ℕ) → Form N l
  | 0 => fun k l => Gp k l
  | n + 1 => fun k l => if k ≤ n then recT Gp r n k l else
      Gp k l - ∑ i ∈ Finset.range k, r (k - (i + 1)) (i + 1) • recT Gp r n (k - (i + 1)) l

/-- The forms `F_h = G'_h - Σ_{i<h} r(h-i-1, i+1) F_{h-i-1}`. -/
def recF (Gp : ℕ → (l : ℕ) → Form N l) (r : ℕ → ℕ → ℝ) (h : ℕ) (l : ℕ) : Form N l := recT Gp r h h l

theorem recT_stable (Gp : ℕ → (l : ℕ) → Form N l) (r : ℕ → ℕ → ℝ) (n : ℕ) :
    ∀ k ≤ n, recT Gp r n k = recT Gp r k k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    intro k hk
    by_cases h : k ≤ n
    · funext l
      simp only [recT, if_pos h]
      exact congrFun (ih k h) l
    · obtain rfl : k = n + 1 := by omega
      rfl

theorem recF_eq (Gp : ℕ → (l : ℕ) → Form N l) (r : ℕ → ℕ → ℝ) (h l : ℕ) :
    recF Gp r h l = Gp h l - ∑ i ∈ Finset.range h, r (h - (i + 1)) (i + 1) • recF Gp r (h - (i + 1)) l := by
  cases h with
  | zero =>
    rw [Finset.sum_range_zero, sub_zero]
    rfl
  | succ n =>
    show recT Gp r (n + 1) (n + 1) l = _
    simp only [recT, if_neg (show ¬ n + 1 ≤ n by omega)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [recT_stable Gp r n (n + 1 - (i + 1)) (by omega)]
    rfl

/-- The recursion inverted: (e.change) for the forms `F`. -/
theorem recF_change (Gp : ℕ → (l : ℕ) → Form N l) (r : ℕ → ℕ → ℝ) (hr : ∀ h, r h 0 = 1) (h l : ℕ) :
    Gp h l = ∑ i ∈ Finset.range (h + 1), r (h - i) i • recF Gp r (h - i) l := by
  rw [Finset.sum_range_succ', Nat.sub_zero, hr h, one_smul, recF_eq Gp r h l]
  abel

end YMFlow.M2.Proofs.PertStep
