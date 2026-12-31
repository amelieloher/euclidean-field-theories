module

public import Phi44Eps.Proofs.S8.Replica.Words
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The mean of a word with two further letters `φ₊(k)`, `φ₋(l)`

Paper `paper/phi44eps.tex`, lines 2415–2423. Let `X` be a word that changes its sign if the copies are exchanged. Then `E[X] = 0` and `E[φ₊(k)φ₋(l)X] = E[φ(k)φ(l)X] - E[φ(k)φ̃(l)X]`. "We expand `X` in `φ` and `φ̃`. By
(e.ferro.cov) and (e.ferro.newman) both terms are bounded by a constant times the sum of `G(k-x) G(l-y)` over the sites `x` and `y` of `X`" (`exists_abs_mean_le`). The constant depends on the length of `X` and on a bound of
the two-point function only.
-/

public section

open MeasureTheory Finset ProbabilityTheory

namespace Phi44Eps.Proofs.ReplicaWords

variable {X : Type*} {μ : Measure (X → ℝ)}

/-! ### One copy -/

theorem moment_perm (μ : Measure (X → ℝ)) {A A' : List X} (h : A.Perm A') : moment μ A = moment μ A' :=
  integral_congr_ae (.of_forall fun φ => (h.map φ).prod_eq)

theorem moment_nonneg (h : GriffithsInequalities μ) (A : List X) : 0 ≤ moment μ A := by
  rw [moment_eq_spinMoment]
  exact (h _ 0 _ Fin.elim0).1

private theorem spinMoment_eq_moment {ι : Type*} (s : Finset ι) (x : ι → X) : ∃ A : List X, A.length = #s ∧ spinMoment μ s x = moment μ A := by
  refine ⟨List.ofFn fun j : Fin #s => x (s.equivFin.symm j), List.length_ofFn, ?_⟩
  rw [FreeInequalities.spinMoment_eq_fin, moment, spinMoment]
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

private theorem moment_cons (z : X) (A : List X) : moment μ (z :: A) = ∫ φ, φ z * ∏ i : Fin A.length, φ A[i.1] ∂μ := by
  simp only [moment, List.map_cons, List.prod_cons, Fin.prod_univ_fun_getElem]

private theorem newman_list (h : NewmanInequality μ) (z : X) (A : List X) :
    moment μ (z :: A) ≤ ∑ i : Fin A.length, pairMoment μ z A[i.1] * spinMoment μ (univ.erase i) fun i : Fin A.length => A[i.1] := by
  rw [moment_cons]
  exact h A.length (fun i => A[i.1]) z

/-- The moments of at most `N` spins are bounded. -/
theorem exists_moment_le (hI : CorrelationInequalitiesHold μ) {B : ℝ} (hB : ∀ x y, pairMoment μ x y ≤ B) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ A : List X, A.length ≤ N → moment μ A ≤ D := by
  have := hI.expMoments.1
  induction N with
  | zero =>
    refine ⟨1, le_rfl, fun A hA => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hA)]
    simp [moment]
  | succ N ih =>
    obtain ⟨D, hD, h⟩ := ih
    have hB' : 0 ≤ |B| * D := mul_nonneg (abs_nonneg B) (zero_le_one.trans hD)
    refine ⟨D + N * (|B| * D), le_add_of_le_of_nonneg hD (by positivity), fun A hA => ?_⟩
    rcases A with _ | ⟨z, A⟩
    · exact (h [] (Nat.zero_le _)).trans (le_add_of_nonneg_right (by positivity))
    have hA' : A.length ≤ N := by simpa using hA
    refine (newman_list hI.newman z A).trans ((sum_le_sum (g := fun _ => |B| * D) fun i _ => ?_).trans ?_)
    · obtain ⟨A', h1, h2⟩ := spinMoment_eq_moment (μ := μ) (univ.erase i) fun i : Fin A.length => A[i.1]
      rw [h2]
      refine mul_le_mul ((hB _ _).trans (le_abs_self B)) (h A' ?_) (moment_nonneg hI.griffiths _) (abs_nonneg B)
      rw [h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (A.length : ℝ) ≤ N := by exact_mod_cast hA'
      linarith [mul_le_mul_of_nonneg_right h3 hB']

/-- `∑_{x ∈ W} G(z,x)`. -/
@[expose] noncomputable def reach (μ : Measure (X → ℝ)) (W : List X) (z : X) : ℝ := (W.map (pairMoment μ z)).sum

private theorem pair_nonneg (h : GriffithsInequalities μ) (x y : X) : 0 ≤ pairMoment μ x y := by
  have h1 := (h 2 0 ![x, y] Fin.elim0).1
  rwa [spinMoment_pair] at h1

theorem reach_nonneg (h : GriffithsInequalities μ) (W : List X) (z : X) : 0 ≤ reach μ W z :=
  List.sum_nonneg fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact pair_nonneg h z x

private theorem pair_le_reach (h : GriffithsInequalities μ) {W : List X} {x : X} (hx : x ∈ W) (z : X) : pairMoment μ z x ≤ reach μ W z :=
  List.single_le_sum (fun a ha => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact pair_nonneg h z y) _ (List.mem_map_of_mem hx)

/-- One and two further spins, from (e.ferro.newman) and (e.ferro.cov). -/
private theorem exists_one_copy (hI : CorrelationInequalitiesHold μ) {B : ℝ} (hB : ∀ x y, pairMoment μ x y ≤ B) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ W A : List X, A.length ≤ N → (∀ x ∈ A, x ∈ W) → |moment μ A| ≤ K ∧ (∀ z, |moment μ (z :: A)| ≤ K * reach μ W z) ∧
      ∀ k l, |moment μ (l :: k :: A) - pairMoment μ l k * moment μ A| ≤ K * (reach μ W k * reach μ W l) := by
  obtain ⟨D, hD1, hD⟩ := exists_moment_le hI hB N
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hG := hI.griffiths
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- one further spin
  have hone (W A : List X) (hA : A.length ≤ N) (hW : ∀ x ∈ A, x ∈ W) (z : X) : moment μ (z :: A) ≤ N * D * reach μ W z := by
    have hS := reach_nonneg hG W z
    refine (newman_list hI.newman z A).trans ((sum_le_sum (g := fun _ => reach μ W z * D) fun i _ => ?_).trans ?_)
    · obtain ⟨A', h1, h2⟩ := spinMoment_eq_moment (μ := μ) (univ.erase i) fun i : Fin A.length => A[i.1]
      rw [h2]
      refine mul_le_mul (pair_le_reach hG (hW _ (List.getElem_mem _)) z) (hD A' ?_) (moment_nonneg hG _) hS
      rw [h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (A.length : ℝ) ≤ N := by exact_mod_cast hA
      linarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hS hD0)]
  refine ⟨D + N * D + 2 * (N * (N * D)), by positivity, fun W A hA hW => ⟨?_, fun z => ?_, fun k l => ?_⟩⟩
  · rw [abs_of_nonneg (moment_nonneg hG A)]
    exact (hD A hA).trans (by nlinarith [mul_nonneg hN hD0, mul_nonneg hN (mul_nonneg hN hD0)])
  · rw [abs_of_nonneg (moment_nonneg hG _)]
    refine (hone W A hA hW z).trans (mul_le_mul_of_nonneg_right ?_ (reach_nonneg hG W z))
    nlinarith [mul_nonneg hN (mul_nonneg hN hD0)]
  · set y : Fin A.length → X := fun i => A[i.1]
    have hcov : cov[fun φ : X → ℝ => ∏ i, φ ((![l, k] : Fin 2 → X) i), fun φ => ∏ j, φ (y j); μ] = moment μ (l :: k :: A) - pairMoment μ l k * moment μ A := by
      rw [FreeInequalities.covariance_prod hI.expMoments, ← FreeInequalities.integral_prod_mul_prod, spinMoment_pair, ← moment_eq_spinMoment]
      congr 1
      refine integral_congr_ae (.of_forall fun φ => ?_)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.prod_cons, y, Fin.prod_univ_fun_getElem, mul_assoc]
    have h0 := (hG 2 A.length ![l, k] y).2
    have h1 := hI.covariance 2 A.length ![l, k] y
    rw [hcov] at h0 h1
    rw [abs_of_nonneg h0]
    have hSk := reach_nonneg hG W k
    have hSl := reach_nonneg hG W l
    -- the factor that remains
    have hrest (z : X) (j : Fin A.length) : ∫ φ, φ z * ∏ j' ∈ univ.erase j, φ (y j') ∂μ ≤ N * D * reach μ W z := by
      let A' : List X := List.ofFn fun i : Fin #(univ.erase j) => y ((univ.erase j).equivFin.symm i)
      have e : ∫ φ, φ z * ∏ j' ∈ univ.erase j, φ (y j') ∂μ = moment μ (z :: A') := by
        refine integral_congr_ae (.of_forall fun φ => ?_)
        simp only [A', List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
        rw [← prod_coe_sort, ← (univ.erase j).equivFin.symm.prod_comp]
      rw [e]
      refine hone W A' ?_ (fun x hx => ?_) z
      · rw [List.length_ofFn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hW _ (List.getElem_mem _)
    have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    refine h1.trans ?_
    rw [Fin.sum_univ_two, ← sum_add_distrib]
    simp only [e0, e1, prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (sum_le_sum (g := fun _ => 2 * (N * D) * (reach μ W k * reach μ W l)) fun j _ => ?_).trans ?_
    · have hj : y j ∈ W := hW _ (List.getElem_mem _)
      have h2 (a c : X) : pairMoment μ a (y j) * ∫ φ, φ c * ∏ j' ∈ univ.erase j, φ (y j') ∂μ ≤ reach μ W a * (N * D * reach μ W c) := by
        refine (mul_le_mul_of_nonneg_left (hrest c j) (pair_nonneg hG _ _)).trans (mul_le_mul_of_nonneg_right (pair_le_reach hG hj a) ?_)
        exact mul_nonneg (mul_nonneg hN hD0) (reach_nonneg hG W c)
      linarith [h2 l k, h2 k l]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hSk hSl)
      have h3 : (A.length : ℝ) ≤ N := by exact_mod_cast hA
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hN hD0), mul_nonneg hN hD0]

/-! ### Two copies -/

private theorem abs_div_sqrt_le {a b c : ℝ} (τ : Bool) (ha : |a| ≤ c) (hb : |b| ≤ c) : |(a + sgn τ * b) / √2| ≤ 2 * c := by
  rw [abs_div, abs_of_pos (one_pos.trans_le one_le_sqrt_two)]
  refine (div_le_self (abs_nonneg _) one_le_sqrt_two).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_sgn, one_mul]
  linarith

section TwoCopies

variable {N : ℕ} {K : ℝ} {W : List X}

private theorem abs_same_copy_le (hG : GriffithsInequalities μ) (hK : 0 ≤ K)
    (h : ∀ A : List X, A.length ≤ N → (∀ x ∈ A, x ∈ W) → |moment μ A| ≤ K ∧ (∀ z, |moment μ (z :: A)| ≤ K * reach μ W z) ∧
      ∀ k l, |moment μ (l :: k :: A) - pairMoment μ l k * moment μ A| ≤ K * (reach μ W k * reach μ W l))
    (k l : X) (w : List (Bool × X)) (hw : ∀ u ∈ w, u.2 ∈ W) : ∀ A B : List X, A.length + w.length ≤ N → B.length + w.length ≤ N → (∀ x ∈ A, x ∈ W) → (∀ x ∈ B, x ∈ W) →
      |twoCopy (moment μ) w (A ++ [l, k]) B - pairMoment μ l k * twoCopy (moment μ) w A B| ≤ 2 ^ w.length * (K * K * (reach μ W k * reach μ W l)) := by
  induction w with
  | nil =>
    intro A B hA hB hA' hB'
    have hp : moment μ (A ++ [l, k]) = moment μ (l :: k :: A) := moment_perm μ (List.perm_append_comm (l₁ := A) (l₂ := [l, k]))
    simp only [twoCopy, List.length_nil, pow_zero, one_mul, hp]
    rw [show moment μ (l :: k :: A) * moment μ B - pairMoment μ l k * (moment μ A * moment μ B) = (moment μ (l :: k :: A) - pairMoment μ l k * moment μ A) * moment μ B by ring, abs_mul,
      show K * K * (reach μ W k * reach μ W l) = K * (reach μ W k * reach μ W l) * K by ring]
    exact mul_le_mul ((h A (by simpa using hA) hA').2.2 k l) (h B (by simpa using hB) hB').1 (abs_nonneg _) (mul_nonneg hK (mul_nonneg (reach_nonneg hG W k) (reach_nonneg hG W l)))
  | cons u w ih =>
    intro A B hA hB hA' hB'
    simp only [List.length_cons] at hA hB
    have hu : u.2 ∈ W := hw u List.mem_cons_self
    have hw' : ∀ u ∈ w, u.2 ∈ W := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have hcons (C : List X) (hC : ∀ x ∈ C, x ∈ W) : ∀ x ∈ u.2 :: C, x ∈ W := fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hu) (hC x)
    have h1 := ih hw' (u.2 :: A) B (by simp only [List.length_cons]; omega) (by omega) (hcons A hA') hB'
    have h2 := ih hw' A (u.2 :: B) (by omega) (by simp only [List.length_cons]; omega) hA' (hcons B hB')
    have h3 := abs_div_sqrt_le u.1 h1 h2
    rw [List.length_cons, pow_succ, mul_comm (2 ^ _) (2 : ℝ), mul_assoc]
    refine le_trans (le_of_eq (congrArg _ ?_)) h3
    simp only [twoCopy, List.cons_append]
    ring

private theorem abs_two_copies_le (hG : GriffithsInequalities μ) (hK : 0 ≤ K)
    (h : ∀ A : List X, A.length ≤ N → (∀ x ∈ A, x ∈ W) → ∀ z, |moment μ (z :: A)| ≤ K * reach μ W z)
    (k l : X) (w : List (Bool × X)) (hw : ∀ u ∈ w, u.2 ∈ W) : ∀ A B : List X, A.length + w.length ≤ N → B.length + w.length ≤ N → (∀ x ∈ A, x ∈ W) → (∀ x ∈ B, x ∈ W) →
      |twoCopy (moment μ) w (A ++ [k]) (B ++ [l])| ≤ 2 ^ w.length * (K * K * (reach μ W k * reach μ W l)) := by
  induction w with
  | nil =>
    intro A B hA hB hA' hB'
    have hp (C : List X) (z : X) : moment μ (C ++ [z]) = moment μ (z :: C) := moment_perm μ (List.perm_append_comm (l₁ := C) (l₂ := [z]))
    simp only [twoCopy, List.length_nil, pow_zero, one_mul, hp, abs_mul]
    rw [show K * K * (reach μ W k * reach μ W l) = K * reach μ W k * (K * reach μ W l) by ring]
    exact mul_le_mul (h A (by simpa using hA) hA' k) (h B (by simpa using hB) hB' l) (abs_nonneg _) (mul_nonneg hK (reach_nonneg hG W k))
  | cons u w ih =>
    intro A B hA hB hA' hB'
    simp only [List.length_cons] at hA hB
    have hu : u.2 ∈ W := hw u List.mem_cons_self
    have hw' : ∀ u ∈ w, u.2 ∈ W := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have hcons (C : List X) (hC : ∀ x ∈ C, x ∈ W) : ∀ x ∈ u.2 :: C, x ∈ W := fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hu) (hC x)
    have h1 := ih hw' (u.2 :: A) B (by simp only [List.length_cons]; omega) (by omega) (hcons A hA') hB'
    have h2 := ih hw' A (u.2 :: B) (by omega) (by simp only [List.length_cons]; omega) hA' (hcons B hB')
    have h3 := abs_div_sqrt_le u.1 h1 h2
    rw [List.length_cons, pow_succ, mul_comm (2 ^ _) (2 : ℝ), mul_assoc]
    exact h3

end TwoCopies

/-- **The bound of line 2422**: `|E[φ₊(k) φ₋(l) X]| ≤ K (∑_x G(k,x)) (∑_y G(l,y))`, the sums over the sites of the word `X`, for all words `X` with at most `N` letters that are odd under the exchange of the copies. -/
theorem exists_abs_mean_le (hI : CorrelationInequalitiesHold μ) {B : ℝ} (hB : ∀ x y, pairMoment μ x y ≤ B) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : List (Bool × X), w.length ≤ N → wordSign w = -1 → ∀ k l : X,
      |mean μ ((true, k) :: (false, l) :: w)| ≤ K * (reach μ (w.map Prod.snd) k * reach μ (w.map Prod.snd) l) := by
  obtain ⟨K, hK, h⟩ := exists_one_copy hI hB N
  refine ⟨2 * (2 ^ N * (K * K)), by positivity, fun w hw hs k l => ?_⟩
  have hG := hI.griffiths
  set W := w.map Prod.snd with hWdef
  have hwW : ∀ u ∈ w, u.2 ∈ W := fun u hu => List.mem_map_of_mem hu
  set e := twoCopy (moment μ) w with he
  have hswap (A B : List X) : e B A = -e A B := by rw [he, twoCopy_swap _ w A B, hs, neg_one_mul]
  have h0 : e [] [] = 0 := by linarith [hswap [] []]
  have hm : mean μ ((true, k) :: (false, l) :: w) = e [l, k] [] - e [k] [l] := by
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h3 : √2 ≠ (0 : ℝ) := (one_pos.trans_le one_le_sqrt_two).ne'
    rw [mean_eq hI.expMoments]
    simp only [twoCopy, sgn, ite_true, Bool.false_eq_true, ite_false, ← he]
    rw [hswap [l, k] [], hswap [k] [l]]
    field_simp
    rw [pow_two, h2]
    ring
  have h4 := abs_same_copy_le hG hK (h W) k l w hwW [] [] (by simpa using hw) (by simpa using hw) (by simp) (by simp)
  have h5 := abs_two_copies_le hG hK (fun A hA hA' => (h W A hA hA').2.1) k l w hwW [] [] (by simpa using hw) (by simpa using hw) (by simp) (by simp)
  simp only [List.nil_append, ← he, h0, mul_zero, sub_zero] at h4 h5
  have hR : 0 ≤ K * K * (reach μ W k * reach μ W l) := mul_nonneg (mul_nonneg hK hK) (mul_nonneg (reach_nonneg hG W k) (reach_nonneg hG W l))
  have h6 : (2 : ℝ) ^ w.length ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hw
  rw [hm]
  refine (abs_sub _ _).trans ((add_le_add h4 h5).trans ?_)
  linarith [mul_le_mul_of_nonneg_right h6 hR]

end Phi44Eps.Proofs.ReplicaWords
