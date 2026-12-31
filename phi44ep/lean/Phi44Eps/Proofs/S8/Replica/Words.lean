module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Statements.S8.Replica
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of `φ₊` and `φ₋`, and their means

Paper `paper/phi44eps.tex`, lines 2393–2423. A *word* is a list of pairs `(τ, x)`, with the letter `φ₊(x)` for `τ = true` and `φ₋(x)` for `τ = false`; `word w` is the product of the letters. The mean of a word for
two independent copies is a finite sum of products of two moments of one copy ("we expand `X` in `φ` and `φ̃`", line 2421). This sum is `twoCopy M w A B`, by recursion in `w`, for the function `M` of the moments; `A` and
`B` are the spins of the first and of the second copy that have already been read. So limits, invariance and bounds of the moments pass to the words by induction.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.ReplicaWords

variable {X Y : Type*}

/-- The sign of a letter. -/
@[expose] def sgn (τ : Bool) : ℝ := if τ then 1 else -1

theorem sgn_mul_self (τ : Bool) : sgn τ * sgn τ = 1 := by cases τ <;> simp [sgn]

theorem abs_sgn (τ : Bool) : |sgn τ| = 1 := by cases τ <;> simp [sgn]

/-- The letter `φ₊(x)` or `φ₋(x)`. -/
@[expose] noncomputable def letter (u : Bool × X) (ψ : (X → ℝ) × (X → ℝ)) : ℝ := (ψ.1 u.2 + sgn u.1 * ψ.2 u.2) / √2

theorem letter_true (x : X) (ψ : (X → ℝ) × (X → ℝ)) : letter (true, x) ψ = plusField ψ x := by simp [letter, sgn, plusField]

theorem letter_false (x : X) (ψ : (X → ℝ) × (X → ℝ)) : letter (false, x) ψ = minusField ψ x := by simp [letter, sgn, minusField, sub_eq_add_neg]

/-- The product of the letters. -/
@[expose] noncomputable def word (w : List (Bool × X)) (ψ : (X → ℝ) × (X → ℝ)) : ℝ := (w.map fun u => letter u ψ).prod

theorem word_nil (ψ : (X → ℝ) × (X → ℝ)) : word [] ψ = 1 := rfl

theorem word_cons (u : Bool × X) (w : List (Bool × X)) (ψ : (X → ℝ) × (X → ℝ)) : word (u :: w) ψ = letter u ψ * word w ψ := by simp [word]

theorem word_append (w v : List (Bool × X)) (ψ : (X → ℝ) × (X → ℝ)) : word (w ++ v) ψ = word w ψ * word v ψ := by simp [word]

theorem word_replicate (n : ℕ) (u : Bool × X) (ψ : (X → ℝ) × (X → ℝ)) : word (List.replicate n u) ψ = letter u ψ ^ n := by simp [word]

/-- The moment of a list of spins. -/
@[expose] noncomputable def moment (μ : Measure (X → ℝ)) (A : List X) : ℝ := ∫ φ, (A.map φ).prod ∂μ

theorem moment_eq_spinMoment (μ : Measure (X → ℝ)) (A : List X) : moment μ A = spinMoment μ Finset.univ fun i : Fin A.length => A[i.1] := by
  simp only [moment, spinMoment, Fin.prod_univ_fun_getElem]

theorem integrable_list {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (A : List X) : Integrable (fun φ : X → ℝ => (A.map φ).prod) μ := by
  have h := Convergence.integrable_monomial hμ fun i : Fin A.length => A[i.1]
  simpa only [Fin.prod_univ_fun_getElem] using h

/-- The mean of a word for two copies, from the moments `M` of one copy. The spins `A` of the first and `B` of the second copy have been read. -/
@[expose] noncomputable def twoCopy (M : List X → ℝ) : List (Bool × X) → List X → List X → ℝ
  | [], A, B => M A * M B
  | u :: w, A, B => (twoCopy M w (u.2 :: A) B + sgn u.1 * twoCopy M w A (u.2 :: B)) / √2

private theorem word_step (u : Bool × X) (w : List (Bool × X)) (A B : List X) (ψ : (X → ℝ) × (X → ℝ)) :
    (A.map ψ.1).prod * (B.map ψ.2).prod * word (u :: w) ψ =
      (((u.2 :: A).map ψ.1).prod * (B.map ψ.2).prod * word w ψ + sgn u.1 * ((A.map ψ.1).prod * ((u.2 :: B).map ψ.2).prod * word w ψ)) / √2 := by
  simp only [word_cons, letter, List.map_cons, List.prod_cons]
  ring

private theorem integral_word_aux {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (w : List (Bool × X)) : ∀ A B : List X,
    Integrable (fun ψ : (X → ℝ) × (X → ℝ) => (A.map ψ.1).prod * (B.map ψ.2).prod * word w ψ) (μ.prod μ) ∧
      ∫ ψ, (A.map ψ.1).prod * (B.map ψ.2).prod * word w ψ ∂μ.prod μ = twoCopy (moment μ) w A B := by
  have := hμ.1
  induction w with
  | nil =>
    intro A B
    simp only [word_nil, mul_one, twoCopy, moment]
    exact ⟨(integrable_list hμ A).mul_prod (integrable_list hμ B), integral_prod_mul (fun φ : X → ℝ => (A.map φ).prod) fun φ : X → ℝ => (B.map φ).prod⟩
  | cons u w ih =>
    intro A B
    obtain ⟨h1, h2⟩ := ih (u.2 :: A) B
    obtain ⟨h3, h4⟩ := ih A (u.2 :: B)
    simp only [word_step]
    refine ⟨(h1.add (h3.const_mul _)).div_const _, ?_⟩
    rw [integral_div, integral_add h1 (h3.const_mul _), integral_const_mul, h2, h4, twoCopy]

theorem integrable_word {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (w : List (Bool × X)) : Integrable (word w) (μ.prod μ) := by
  simpa using (integral_word_aux hμ w [] []).1

/-- The mean of a word. -/
@[expose] noncomputable def mean (μ : Measure (X → ℝ)) (w : List (Bool × X)) : ℝ := ∫ ψ, word w ψ ∂μ.prod μ

theorem mean_eq {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (w : List (Bool × X)) : mean μ w = twoCopy (moment μ) w [] [] := by
  simpa [mean] using (integral_word_aux hμ w [] []).2

/-! ### Limits, bounds and invariance -/

theorem tendsto_twoCopy {ι : Type*} {l : Filter ι} {M : ι → List X → ℝ} {M' : List X → ℝ} (h : ∀ A, Tendsto (fun i => M i A) l (𝓝 (M' A)))
    (w : List (Bool × X)) : ∀ A B, Tendsto (fun i => twoCopy (M i) w A B) l (𝓝 (twoCopy M' w A B)) := by
  induction w with
  | nil => exact fun A B => (h A).mul (h B)
  | cons u w ih => exact fun A B => ((ih _ _).add ((ih _ _).const_mul _)).div_const _

theorem one_le_sqrt_two : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)

private theorem abs_step_le {a b c : ℝ} (τ : Bool) (ha : |a| ≤ c) (hb : |b| ≤ c) : |(a + sgn τ * b) / √2| ≤ 2 * c := by
  rw [abs_div, abs_of_pos (one_pos.trans_le one_le_sqrt_two)]
  refine (div_le_self (abs_nonneg _) one_le_sqrt_two).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_sgn, one_mul]
  linarith

theorem abs_twoCopy_le {M : List X → ℝ} {N : ℕ} {D : ℝ} (hD : 0 ≤ D) (hM : ∀ A : List X, A.length ≤ N → |M A| ≤ D) (w : List (Bool × X)) :
    ∀ A B : List X, A.length + w.length ≤ N → B.length + w.length ≤ N → |twoCopy M w A B| ≤ 2 ^ w.length * (D * D) := by
  induction w with
  | nil =>
    intro A B hA hB
    simp only [twoCopy, List.length_nil, pow_zero, one_mul, abs_mul]
    exact mul_le_mul (hM A (by simpa using hA)) (hM B (by simpa using hB)) (abs_nonneg _) hD
  | cons u w ih =>
    intro A B hA hB
    simp only [List.length_cons] at hA hB
    refine (abs_step_le u.1 (ih (u.2 :: A) B (by simp only [List.length_cons]; omega) (by omega))
      (ih A (u.2 :: B) (by omega) (by simp only [List.length_cons]; omega))).trans_eq ?_
    rw [List.length_cons, pow_succ]
    ring

theorem twoCopy_map (f : X → Y) {M : List X → ℝ} {M' : List Y → ℝ} (h : ∀ A, M' (A.map f) = M A) (w : List (Bool × X)) :
    ∀ A B, twoCopy M' (w.map fun u => (u.1, f u.2)) (A.map f) (B.map f) = twoCopy M w A B := by
  induction w with
  | nil => exact fun A B => by simp only [List.map_nil, twoCopy, h]
  | cons u w ih =>
    intro A B
    have h1 := ih (u.2 :: A) B
    have h2 := ih A (u.2 :: B)
    simp only [List.map_cons] at h1 h2
    simp only [List.map_cons, twoCopy, h1, h2]

/-- The sign of a word under the exchange of the two copies. -/
@[expose] noncomputable def wordSign (w : List (Bool × X)) : ℝ := (w.map fun u => sgn u.1).prod

/-- "It changes its sign if `φ` and `φ̃` are exchanged" (line 2417). -/
theorem twoCopy_swap (M : List X → ℝ) (w : List (Bool × X)) : ∀ A B, twoCopy M w B A = wordSign w * twoCopy M w A B := by
  induction w with
  | nil => exact fun A B => by simp [twoCopy, wordSign, mul_comm]
  | cons u w ih =>
    intro A B
    have h := sgn_mul_self u.1
    simp only [twoCopy]
    rw [ih A (u.2 :: B), ih (u.2 :: A) B]
    simp only [wordSign, List.map_cons, List.prod_cons]
    linear_combination (- (List.map (fun u : Bool × X => sgn u.1) w).prod * twoCopy M w A (u.2 :: B) / √2) * h

/-- `φ₊` and `φ₋` are exchanged by `φ̃ ↦ -φ̃` (line 2427), if the odd moments vanish. -/
theorem twoCopy_flip {M : List X → ℝ} (h : ∀ A : List X, Odd A.length → M A = 0) (w : List (Bool × X)) :
    ∀ A B, twoCopy M (w.map fun u => (!u.1, u.2)) A B = (-1) ^ B.length * twoCopy M w A B := by
  induction w with
  | nil =>
    intro A B
    simp only [List.map_nil, twoCopy]
    rcases Nat.even_or_odd B.length with hB | hB
    · rw [hB.neg_one_pow, one_mul]
    · rw [h B hB, mul_zero, mul_zero]
  | cons u w ih =>
    intro A B
    have e : sgn (!u.1) = -sgn u.1 := by cases u.1 <;> simp [sgn]
    simp only [List.map_cons, twoCopy, ih, e, List.length_cons, pow_succ]
    ring

end Phi44Eps.Proofs.ReplicaWords
