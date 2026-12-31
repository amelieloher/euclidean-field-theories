module

public import Phi44Eps.Defs.S6.Colourings
public import Mathlib.Basic.Real.Basic
import Phi44Eps.Proofs.S6.Colours.Proof
import Phi44Eps.Proofs.S6.Lower.Families
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The inequality at a fixed current (paper, lines 1331–1348)

Let `k` be a current and `x₀, …, x₃` sites. `ell` is the number `ℓ` of line 1336, `star` the number `n_*` for the colours `0` and `2`, and `moment` the number `ℳ₁` of
line 1343 for the groups `{0,1}` and `{2,3}` of colours. The number `ℳ₂` is `ℳ₁` with `x₁` and `x₂` exchanged. By the switching lemma, the Cauchy–Schwarz inequality and
Lemma 6.5, `ℓ² ≤ n_*(ℳ₁ + ℳ₂)` (first part of (e.bubble.CS)). It is used in the form `2aℓ ≤ a²n_* + ℳ₁ + ℳ₂`, which is linear and can be averaged.
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.SignsLower

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `ℓ` (line 1336): the pairs of a site `w` and a colouring such that the edges of the colour `i` have the sources `{x_i, w}`. -/
noncomputable def ell (k : Current V) (x : Fin 4 → V) : ℝ :=
  ∑ w, ∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, w] ∧ (c.current 1).sources = oddSites ![x 1, w] ∧
    (c.current 2).sources = oddSites ![x 2, w] ∧ (c.current 3).sources = oddSites ![x 3, w] then 1 else 0

/-- `ℳ₁` (line 1343): the sum of `|𝒞₁₂ ∩ 𝒞₃₄|²` over the colourings for which the colours `0` and `2` have the sources `{x₀,x₁}` and `{x₂,x₃}`, and the others none. -/
noncomputable def moment (k : Current V) (x : Fin 4 → V) : ℝ :=
  ∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
      (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅
    then (∑ w, (if w ∈ (c.current 0 + c.current 1).cluster (x 0) then (1 : ℝ) else 0) *
      if w ∈ (c.current 2 + c.current 3).cluster (x 2) then 1 else 0) ^ 2 else 0

/-- `n_*` (line 1260) for the colours `0` and `2`. -/
noncomputable def star (k : Current V) (x : Fin 4 → V) : ℝ :=
  ∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 2).sources = oddSites ![x 2, x 3] ∧
      (c.current 1).sources = ∅ ∧ (c.current 3).sources = ∅
    then (if x 1 ∈ (c.current 0 + c.current 2).cluster (x 0) ∧ x 2 ∈ (c.current 0 + c.current 2).cluster (x 0) ∧
      x 3 ∈ (c.current 0 + c.current 2).cluster (x 0) then (1 : ℝ) else 0) else 0

/-- The sites with `x₁` and `x₂` exchanged. -/
abbrev flip (x : Fin 4 → V) : Fin 4 → V := ![x 0, x 2, x 1, x 3]

/-! ### The numbers of Lemma 6.5 -/

omit [Fintype V] in
private theorem eq_of_cast_mem {A B : Finset V} (h : ∀ x, (if x ∈ A then (1 : ZMod 2) else 0) = if x ∈ B then 1 else 0) : A = B := by
  ext x
  have hx := h x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb] at hx ⊢

private theorem cast_prescribed (v : Fin 4 → V) (p : Fin 4 → Fin 4) (t : Fin 4) (x : V) :
    (if x ∈ oddSites (fun i : {i // p i = t} => v i) then (1 : ZMod 2) else 0) = ∑ i, if p i = t ∧ v i = x then 1 else 0 := by
  rw [TwoCurrents.cast_oddSites, ← sum_subtype ({i : Fin 4 | p i = t}) (fun i => mem_filter_univ i)
    (fun i => if v i = x then (1 : ZMod 2) else 0), sum_filter]
  exact sum_congr rfl fun i _ => by by_cases hi : p i = t <;> simp [hi]

private theorem hasSources_one {k : Current V} (c : Colouring k (Fin 4)) (x : Fin 4 → V) :
    c.HasSources x ![0, 0, 2, 2] ↔ (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
      (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅ := by
  have h0 : oddSites (fun i : {i // (![0, 0, 2, 2] : Fin 4 → Fin 4) i = 0} => x i) = oddSites ![x 0, x 1] := eq_of_cast_mem fun y => by
    rw [cast_prescribed, TwoCurrents.cast_oddSites]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    simp
    rfl
  have h1 : oddSites (fun i : {i // (![0, 0, 2, 2] : Fin 4 → Fin 4) i = 1} => x i) = ∅ := eq_of_cast_mem fun y => by
    rw [cast_prescribed]
    simp only [Fin.sum_univ_four]
    simp
  have h2 : oddSites (fun i : {i // (![0, 0, 2, 2] : Fin 4 → Fin 4) i = 2} => x i) = oddSites ![x 2, x 3] := eq_of_cast_mem fun y => by
    rw [cast_prescribed, TwoCurrents.cast_oddSites]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    simp
    rfl
  have h3 : oddSites (fun i : {i // (![0, 0, 2, 2] : Fin 4 → Fin 4) i = 3} => x i) = ∅ := eq_of_cast_mem fun y => by
    rw [cast_prescribed]
    simp only [Fin.sum_univ_four]
    simp
  rw [Colouring.HasSources, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact and_congr (by rw [← h0]) (and_congr (by rw [← h1]; rfl) (and_congr (by rw [← h2]; rfl) (by rw [← h3]; rfl)))

private theorem hasSources_two {k : Current V} (c : Colouring k (Fin 4)) (x : Fin 4 → V) :
    c.HasSources x ![0, 2, 0, 2] ↔ c.HasSources (flip x) ![0, 0, 2, 2] := by
  refine forall_congr' fun s => ?_
  rw [show oddSites (fun i : {i // (![0, 2, 0, 2] : Fin 4 → Fin 4) i = s} => x i) =
    oddSites (fun i : {i // (![0, 0, 2, 2] : Fin 4 → Fin 4) i = s} => flip x i) from eq_of_cast_mem fun y => by
      rw [cast_prescribed, cast_prescribed]
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      exact congrArg (· + _) (add_right_comm _ _ _)]

/-- `n₁` as a sum of indicators. -/
private noncomputable def paired (k : Current V) (x : Fin 4 → V) : ℝ :=
  ∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
    (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅ then 1 else 0

private theorem colourCount_one (k : Current V) (x : Fin 4 → V) : (colourCount k x ![0, 0, 2, 2] : ℝ) = paired k x := by
  classical
  rw [colourCount, natCast_card_filter, paired]
  exact sum_congr rfl fun c _ => if_congr (hasSources_one c x) rfl rfl

private theorem colourCount_two (k : Current V) (x : Fin 4 → V) : (colourCount k x ![0, 2, 0, 2] : ℝ) = paired k (flip x) := by
  classical
  rw [← colourCount_one, colourCount, colourCount, natCast_card_filter, natCast_card_filter]
  exact sum_congr rfl fun c _ => if_congr (hasSources_two c x) rfl rfl

private theorem connectedColourCount_eq (k : Current V) (x : Fin 4 → V) : (connectedColourCount k x 0 2 : ℝ) = star k x := by
  classical
  rw [connectedColourCount, natCast_card_filter, star]
  refine sum_congr rfl fun c _ => ?_
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  rw [hasSources_one, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  have h0 : x 0 ∈ (c.current 0 + c.current 2).cluster (x 0) := Current.self_mem_cluster _ _
  constructor
  · rintro ⟨⟨a, b, d, e⟩, -, f, g, h⟩
    exact ⟨⟨a, d, b, e⟩, f, g, h⟩
  · rintro ⟨⟨a, d, b, e⟩, f, g, h⟩
    exact ⟨⟨a, b, d, e⟩, h0, f, g, h⟩

/-- Lemma 6.5 for the colours `0` and `2`. -/
private theorem paired_mul_paired (k : Current V) (x : Fin 4 → V) :
    paired k x * paired k (flip x) ≤ star k x * (paired k x + paired k (flip x)) := by
  rw [← colourCount_one, ← colourCount_two, ← connectedColourCount_eq]
  exact_mod_cast fourColours V k x 0 2 (by decide)

/-! ### The switching lemma and the Cauchy–Schwarz inequality -/

/-- The common sites of the two clusters are counted by `ℓ` (line 1341). -/
private theorem ell_eq (k : Current V) (x : Fin 4 → V) :
    ell k x = ∑ c : Colouring k (Fin 4), if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
      (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅
    then ∑ w, (if w ∈ (c.current 0 + c.current 1).cluster (x 0) then (1 : ℝ) else 0) *
      (if w ∈ (c.current 2 + c.current 3).cluster (x 2) then 1 else 0) else 0 := by
  rw [ell, sum_congr rfl fun w _ => count_meet k x w, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · exact sum_const_zero

private theorem ell_sq_le (k : Current V) (x : Fin 4 → V) : ell k x ^ 2 ≤ paired k x * moment k x := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Colouring k (Fin 4)))
    (fun c => if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
      (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅ then (1 : ℝ) else 0)
    (fun c => if (c.current 0).sources = oddSites ![x 0, x 1] ∧ (c.current 1).sources = ∅ ∧
      (c.current 2).sources = oddSites ![x 2, x 3] ∧ (c.current 3).sources = ∅
    then ∑ w, (if w ∈ (c.current 0 + c.current 1).cluster (x 0) then (1 : ℝ) else 0) *
      (if w ∈ (c.current 2 + c.current 3).cluster (x 2) then 1 else 0) else 0)
  rw [ell_eq, paired, moment]
  convert h using 2
  · exact sum_congr rfl fun c _ => by split_ifs <;> simp
  · exact sum_congr rfl fun c _ => by split_ifs <;> simp
  · exact sum_congr rfl fun c _ => by split_ifs <;> simp

/-- The colours `1` and `2` exchanged. -/
private def recolour (k : Current V) : Equiv.Perm (Colouring k (Fin 4)) :=
  Equiv.piCongrRight fun _ => (Equiv.refl _).arrowCongr (Equiv.swap 1 2)

omit [Fintype V] [DecidableEq V] in
private theorem recolour_current {k : Current V} (c : Colouring k (Fin 4)) (r : Fin 4) :
    (recolour k c).current r = c.current (Equiv.swap 1 2 r) := by
  funext e
  simp only [Colouring.current]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ((Equiv.swap (1 : Fin 4) 2).eq_symm_apply).symm

private theorem ell_flip (k : Current V) (x : Fin 4 → V) : ell k (flip x) = ell k x := by
  refine sum_congr rfl fun w _ => Fintype.sum_equiv (recolour k) _ _ fun c => ?_
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [recolour_current, recolour_current, recolour_current, recolour_current, h0, h1, h2, h3]
  refine if_congr ?_ rfl rfl
  simp only [flip, Matrix.cons_val]
  tauto

private theorem moment_nonneg (k : Current V) (x : Fin 4 → V) : 0 ≤ moment k x :=
  sum_nonneg fun c _ => by split_ifs <;> positivity

private theorem paired_nonneg (k : Current V) (x : Fin 4 → V) : 0 ≤ paired k x :=
  sum_nonneg fun c _ => by split_ifs <;> simp

private theorem star_nonneg (k : Current V) (x : Fin 4 → V) : 0 ≤ star k x :=
  sum_nonneg fun c _ => by split_ifs <;> simp

private theorem conclude {l n n' s M M' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n') (hs : 0 ≤ s) (hM : 0 ≤ M) (hM' : 0 ≤ M') (h : l ^ 2 ≤ n * M)
    (h' : l ^ 2 ≤ n' * M') (hc : n * n' ≤ s * (n + n')) : l ^ 2 ≤ s * (M + M') := by
  obtain h0 | hpos := (add_nonneg hn hn').eq_or_lt
  · have : n = 0 := by linarith
    rw [this, zero_mul] at h
    exact h.trans (by positivity)
  · refine le_of_mul_le_mul_right ?_ hpos
    calc l ^ 2 * (n + n') = l ^ 2 * n' + l ^ 2 * n := by ring
      _ ≤ n * M * n' + n' * M' * n := add_le_add (mul_le_mul_of_nonneg_right h hn') (mul_le_mul_of_nonneg_right h' hn)
      _ = n * n' * (M + M') := by ring
      _ ≤ s * (n + n') * (M + M') := mul_le_mul_of_nonneg_right hc (add_nonneg hM hM')
      _ = s * (M + M') * (n + n') := by ring

/-- **The inequality at a fixed current** ((e.bubble.CS), line 1348, in a linear form). -/
theorem two_mul_ell_le (k : Current V) (x : Fin 4 → V) (a : ℝ) :
    2 * a * ell k x ≤ a ^ 2 * star k x + (moment k x + moment k (flip x)) := by
  have h' := ell_sq_le k (flip x)
  rw [ell_flip] at h'
  have h := conclude (paired_nonneg k x) (paired_nonneg k _) (star_nonneg k x) (moment_nonneg k x) (moment_nonneg k _) (ell_sq_le k x) h'
    (paired_mul_paired k x)
  have hs := star_nonneg k x
  have hM := add_nonneg (moment_nonneg k x) (moment_nonneg k (flip x))
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a), sq_nonneg (a ^ 2 * star k x - (moment k x + moment k (flip x)))]

end Phi44Eps.Proofs.SignsLower
