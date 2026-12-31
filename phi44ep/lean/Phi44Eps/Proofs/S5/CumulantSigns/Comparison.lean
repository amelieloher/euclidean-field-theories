module

public import Phi44Eps.Proofs.S5.CumulantSigns.Coupling
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Reindex
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S7.FiniteFlow.Proof
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparing field derivatives along a coupling segment

The derivative along the segment is the sum of the signed pair-insertion
derivatives with nonnegative coefficients. This gives the comparison of the
jets used in the induction of paper lines 893–899.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CumulantSigns

open Signs FiniteFlow

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
public theorem basis_list {l : List (X → ℝ)} (hl : ∀ v ∈ l, v ∈ Set.range (basis : X → X → ℝ)) :
    ∃ x : Fin l.reverse.length → X, l = (List.ofFn fun i => basis (x i)).reverse := by
  classical
  have he (i : Fin l.reverse.length) : ∃ x : X, basis x = l.reverse.get i :=
    hl _ (List.mem_reverse.1 (List.get_mem _ _))
  choose x hx using he
  refine ⟨x, ?_⟩
  have hr : (fun i => basis (x i)) = l.reverse.get := funext hx
  rw [hr, List.ofFn_get, List.reverse_reverse]

/-- At zero field the signed derivatives of the negative log partition function are real. -/
public theorem psi_jet_im (J : Matrix X X ℝ) (l : List (X → ℝ)) (hl : ∀ v ∈ l, v ∈ Set.range (basis : X → X → ℝ)) :
    (jet l (psi J) 0).im = 0 := by
  by_cases hn : l.reverse.length = 0
  · have hnil := List.length_eq_zero_iff.1 (by simpa only [List.length_reverse] using hn : l.length = 0)
    simp [hnil, jet, psi_zero]
  · obtain ⟨x, hx⟩ := basis_list hl
    have he := psi_jet J 0 (Nat.pos_of_ne_zero hn) x
    rw [← hx] at he
    rw [he]
    rcases Nat.even_or_odd l.reverse.length with ⟨k, hk⟩ | ho
    · have hI : Complex.I ^ l.reverse.length = (( (-1 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
          show l.reverse.length = 2 * k by omega, pow_mul, Complex.I_sq]
      rw [hI, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_im]
    · have hz := jointCumulant_ferroLaw_eq_zero ENNReal.zero_lt_top 1 J x (by simpa only [Fintype.card_fin] using ho)
      simp [hz]

omit [DecidableEq X] in
private theorem pair_insertion_eq (J : Matrix X X ℝ) {n : ℕ} (x : Fin n → X) (u v : X) :
    jointCumulant (ferroLaw ⊤ 1 J 0) (fun i => pairObservable u v (Fin.snoc (α := fun _ => Option X) (fun j => some (x j)) none i)) =
      jointCumulant (ferroLaw ⊤ 1 J 0) (fun o : Option (Fin n) => o.elim (fun φ => φ u * φ v) fun j φ => φ (x j)) := by
  let F (o : Option (Fin n)) := o.elim (fun φ : X → ℝ => φ u * φ v) (fun j φ => φ (x j))
  have he := (jointCumulantReindex _ (ferroLaw ⊤ 1 J 0) (Option (Fin n)) (Fin (n + 1)) finSuccEquivLast F).2
  change _ = jointCumulant (ferroLaw ⊤ 1 J 0) F
  rw [← he]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, finSuccEquivLast_last]
    rfl
  · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
    rfl

omit [DecidableEq X] in
private theorem interaction_insertion (J Q : Matrix X X ℝ) {n : ℕ} (x : Fin n → X) :
    jointCumulant (ferroLaw ⊤ 1 J 0) (fun o : Option (Fin n) => o.elim (ferroExponent Q 0) fun j φ => φ (x j)) =
      ∑ p : X × X, Q p.1 p.2 / 2 * jointCumulant (ferroLaw ⊤ 1 J 0)
        (fun o : Option (Fin n) => o.elim (fun φ => φ p.1 * φ p.2) fun j φ => φ (x j)) := by
  have hW : ferroExponent Q 0 = fun φ : X → ℝ => ∑ p : X × X, Q p.1 p.2 / 2 * (φ p.1 * φ p.2) := by
    funext φ
    rw [Fintype.sum_prod_type]
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [hW, jointCumulant_sum_entry]
  exact fun _ _ => integrable_ferroLaw_top 1 J 0 _

private theorem jet_re_derivative {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) {J : ℝ → Matrix X X ℝ} {Q : Matrix X X ℝ} {t : ℝ}
    (hd : ∀ a b, HasDerivAt (fun s => J s a b) (Q a b) t) :
    HasDerivAt (fun s => (jet (List.ofFn fun i => basis (x i)).reverse (psi (J s)) 0).re)
      (∑ p : X × X, Q p.1 p.2 / 2 * (jet (List.ofFn fun i => basis (x i)).reverse (chi (J t) p.1 p.2) 0).re) t := by
  have instComparisonNonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hgb : IsFerroParam ⊤ 1 := ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩
  have he := hasDerivAt_jointCumulant hgb hd x
  have hk (s : ℝ) :
      (jet (List.ofFn fun i => basis (x i)).reverse (psi (J s)) 0).re =
        (-Complex.I ^ n).re * jointCumulant (ferroLaw ⊤ 1 (J s) 0) (fun i φ => φ (x i)) := by
    rw [psi_jet (J s) 0 hn]
    simp [Complex.mul_re]
  simp_rw [hk]
  refine (he.const_mul _).congr_deriv ?_
  rw [interaction_insertion, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [chi_jet (J t) _ _ 0 hn, pair_insertion_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- If all coupling-insertion jets through order `m` have nonnegative real parts, the
signed partition jets through that order increase along ferromagnetic segments. -/
public theorem jet_mono_of_chi (m : ℕ)
    (hchi : ∀ J : Matrix X X ℝ, IsFerromagnetic J → ∀ u v, PositiveJets (Set.range basis) m (chi J u v))
    {J K : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hK : IsFerromagnetic K) (hJK : ∀ a b, J a b ≤ K a b)
    {l : List (X → ℝ)} (hl : l.length ≤ m) (hA : ∀ v ∈ l, v ∈ Set.range (basis : X → X → ℝ)) :
    NonnegReal (jet l (psi K) 0 - jet l (psi J) 0) := by
  refine ⟨?_, by rw [Complex.sub_im, psi_jet_im K l hA, psi_jet_im J l hA, sub_zero]⟩
  rw [Complex.sub_re, sub_nonneg]
  by_cases hn : l.reverse.length = 0
  · have hnil := List.length_eq_zero_iff.1 (by simpa only [List.length_reverse] using hn : l.length = 0)
    simp [hnil, jet, psi_zero]
  obtain ⟨x, hx⟩ := basis_list hA
  let Q : Matrix X X ℝ := K - J
  let M (t : ℝ) : Matrix X X ℝ := J + t • Q
  have hM₀ : M 0 = J := by simp [M]
  have hM₁ : M 1 = K := by simp [M, Q]
  have hM (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsFerromagnetic (M t) := by
    refine ⟨Matrix.IsSymm.ext (fun a b => ?_), fun a b hab => ?_⟩
    · change J b a + t * (K b a - J b a) = J a b + t * (K a b - J a b)
      rw [hJ.1.apply b a, hK.1.apply b a]
    · exact add_nonneg (hJ.2 _ _ hab) (mul_nonneg ht.1 (sub_nonneg.mpr (hJK a b)))
  let f (t : ℝ) := (jet l (psi (M t)) 0).re
  have hd (t : ℝ) : HasDerivAt f (∑ p : X × X, Q p.1 p.2 / 2 * (jet l (chi (M t) p.1 p.2) 0).re) t := by
    have hM' (a b : X) : HasDerivAt (fun s => M s a b) (Q a b) t := by
      change HasDerivAt (fun s => J a b + s * Q a b) _ _
      simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const (Q a b)).const_add (J a b))
    simpa only [f, ← hx] using jet_re_derivative (Nat.pos_of_ne_zero hn) x hM'
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [(hd t).deriv]
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      exact sum_nonneg fun p _ => mul_nonneg (div_nonneg (sub_nonneg.mpr (hJK _ _)) two_pos.le)
        (hchi _ (hM t ht') p.1 p.2 l hl hA).1)
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [f, hM₀, hM₁] using he

end Phi44Eps.Proofs.CumulantSigns
