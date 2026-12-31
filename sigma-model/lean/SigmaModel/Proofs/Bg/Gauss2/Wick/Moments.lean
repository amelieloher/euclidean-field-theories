module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Pairings

/-!
# Gaussian moments as sums over pairings

The moment expansion at L1930–L1932 and L2050, and reflection at L2061.
-/

public section

open Classical Finset Matrix MeasureTheory MvPolynomial

namespace SigmaModel.Bg.WickPairings

noncomputable section

variable {ι κ : Type*} [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- The covariance weight of a single block. -/
@[expose] def blockWeight (S : Matrix κ κ ℝ) (a : ι → κ) (b : Finset ι) : ℝ :=
  if h : b.Nonempty then S (a (b.min' h)) (a (b.max' h)) else 1

omit [Fintype κ] [DecidableEq κ] in
theorem blockWeight_pair (S : Matrix κ κ ℝ) (hS : S.IsSymm) (a : ι → κ) (i j : ι) :
    blockWeight S a {i, j} = S (a i) (a j) := by
  rw [blockWeight, dite_eq_left (insert_nonempty _ _)]
  simp only [min'_pair, max'_pair]
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hji, max_eq_left hji]
    exact hS.apply _ _

/-- The coordinate product with labels in a finset, represented as a polynomial. -/
@[expose] def coordProduct (a : ι → κ) (s : Finset ι) : MvPolynomial κ ℝ :=
  ∏ i ∈ s, X (a i)

omit [LinearOrder ι] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem eval_coordProduct (a : ι → κ) (s : Finset ι) (x : κ → ℝ) :
    (coordProduct a s).eval x = ∏ i ∈ s, x (a i) := by
  simp [coordProduct, map_prod]

omit [LinearOrder ι] in
theorem integrable_coordProduct (S : Matrix κ κ ℝ) (a : ι → κ) (s : Finset ι) :
    Integrable (fun x : κ → ℝ => ∏ i ∈ s, x (a i)) (gaussianCoords 0 S) := by
  simpa only [eval_coordProduct] using WickStep.integrableEval S (coordProduct a s)

omit [Fintype κ] in
private theorem pderiv_coordProduct (a : ι → κ) (s : Finset ι) (j : κ) :
    pderiv j (coordProduct a s) =
      ∑ i ∈ s, if j = a i then coordProduct a (s.erase i) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [coordProduct]
  | insert i s hi ih =>
    rw [coordProduct, prod_insert hi, Derivation.leibniz, sum_insert hi]
    simp only [smul_eq_mul, pderiv_X, Pi.single_apply, erase_insert hi]
    change X (a i) * pderiv j (coordProduct a s) +
      coordProduct a s * (if a i = j then 1 else 0) = _
    rw [ih, mul_sum, add_comm]
    congr 1
    · by_cases h : j = a i <;> simp [h, eq_comm]
    · refine sum_congr rfl fun l hl => ?_
      rw [erase_insert_of_ne (show i ≠ l from fun h => hi (h.symm ▸ hl))]
      split
      · exact (prod_insert (f := fun l => X (a l)) (show i ∉ s.erase l from
          fun h => hi (mem_of_mem_erase h))).symm
      · simp

private theorem moment_step (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (a : ι → κ) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (∫ x, ∏ l ∈ s, x (a l) ∂gaussianCoords 0 S) =
      ∑ l ∈ s.erase i, S (a i) (a l) *
        ∫ x, ∏ l' ∈ s \ {i, l}, x (a l') ∂gaussianCoords 0 S := by
  let t := s.erase i
  have hp := (WickStep.proof S (a i) (coordProduct a t) hS).2
  have hd (j : κ) :
      (∫ x, (pderiv j (coordProduct a t)).eval x ∂gaussianCoords 0 S) =
        ∑ l ∈ t, if j = a l then ∫ x, (coordProduct a (t.erase l)).eval x ∂gaussianCoords 0 S
          else 0 := by
    simp only [pderiv_coordProduct, map_sum]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun l _ => ?_
      by_cases h : j = a l <;> simp [h]
    · intro l _
      exact WickStep.integrableEval S _
  simp_rw [hd, mul_sum, sum_comm (s := (univ : Finset κ)) (t := t)] at hp
  have hprod (x : κ → ℝ) : ∏ l ∈ s, x (a l) = x (a i) * ∏ l ∈ t, x (a l) := by
    conv_lhs => rw [← insert_erase hi]
    exact prod_insert (notMem_erase i s)
  simp only [eval_coordProduct] at hp
  simp_rw [hprod]
  rw [hp]
  refine sum_congr rfl fun l _ => ?_
  have he : t.erase l = s \ {i, l} := by ext z; simp [t]; tauto
  simp [mul_ite, he]

theorem moment (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (a : ι → κ) (s : Finset ι) :
    (∫ x, ∏ l ∈ s, x (a l) ∂gaussianCoords 0 S) = sumWeights (blockWeight S a) s := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  rw [moment_step S hS a hi, sumWeights_step _ hi]
  refine sum_congr rfl fun j hj => ?_
  rw [blockWeight_pair S hS.isHermitian.isSymm, ih]
  exact sdiff_ssubset (by simp [insert_subset_iff, hi, mem_of_mem_erase hj])
    (insert_nonempty _ _)

end

end SigmaModel.Bg.WickPairings
