module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Action
public import Mathlib.Algebra.MvPolynomial.Degrees
import all SigmaModel.Proofs.Drift.FiniteCoarse.Action
import all SigmaModel.Proofs.Drift.FiniteCoarse.Energy

/-! # Polynomial realization of the dilated first action coefficient, L2476–2482. -/

public section

open Finset MvPolynomial
open scoped Matrix Topology

namespace SigmaModel.DriftFiniteCoarseAux

noncomputable section

/-- Coordinate expression of a multilinear diagonal. The same ordered-slot
formula is used in FiniteExpansion/Chart.lean. -/
def diagonalPolynomial {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (b : ι → E) (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) :
    MvPolynomial ι ℝ :=
  ∑ I : Fin m → ι, C (D (fun j => b (I j))) * ∏ j, X (I j)

theorem diagonalPolynomial_eval {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (b : ι → E)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (z : ι → ℝ) :
    (diagonalPolynomial b D).eval z = D (fun _ => ∑ i, z i • b i) := by
  rw [D.map_sum (fun (_ : Fin m) (i : ι) => z i • b i)]
  simp only [diagonalPolynomial, eval_sum, eval_mul, eval_C, eval_prod, eval_X]
  apply sum_congr rfl
  intro I _
  rw [D.map_smul_univ, smul_eq_mul, mul_comm]

theorem diagonalPolynomial_degree {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (b : ι → E)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) :
    (diagonalPolynomial b D).totalDegree ≤ m := by
  classical
  unfold diagonalPolynomial
  apply totalDegree_finsetSum_le
  intro I _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans (by simp)

def pinBasis {s d : ℕ} [NeZero s] (i : DriftFinitePin s d) :
    Site s s → Amb d :=
  Pi.single i.1.val (EuclideanSpace.single i.2 1)

theorem unpin_basis_sum {s d : ℕ} [NeZero s] (z : DriftFinitePin s d → ℝ) :
    (∑ i, z i • pinBasis i) = driftFiniteUnpin z := by
  classical
  funext x
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  by_cases hx : x = 0
  · subst x
    simp only [driftFiniteUnpin, dite_true]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp [pinBasis, Pi.single_eq_of_ne i.property.symm]
  · simp only [driftFiniteUnpin, dite_eq_right hx]
    ext j
    change (∑ i : {x : Site s s // x ≠ 0}, ∑ k : Fin d,
      z (i,k) • pinBasis (i,k) x) j = z (⟨x,hx⟩,j)
    rw [sum_eq_single ⟨x,hx⟩]
    · simp [pinBasis, Pi.single_apply, mul_ite]
    · intro i _ hi
      have hix : x ≠ i.val := fun h => hi (Subtype.ext h.symm)
      simp [pinBasis, Pi.single_eq_of_ne hix]
    · simp

theorem diag_derivative {d m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : (X → Amb d) → ℝ) (u : X → Amb d) :
    (driftDerivative (m := m) f).diag u = iteratedFDeriv ℝ m f 0 (fun _ => u) := by
  let D := iteratedFDeriv ℝ m f 0
  change (∑ I : Fin m → X, D (fun i => Pi.single (I i) (u (I i)))) = D (fun _ => u)
  have h := D.map_sum (fun (_ : Fin m) (x : X) => Pi.single x (u x))
  rw [LinearMap.sum_single_apply] at h
  exact h.symm

theorem pin_norm_sq {s d : ℕ} [NeZero s] (z : DriftFinitePin s d → ℝ) :
    (∑ x, ‖driftFiniteUnpin z x‖^2) = ∑ i, z i^2 := by
  classical
  let f (x : Site s s) := ‖driftFiniteUnpin z x‖^2
  have hz : f 0 = 0 := by simp [f, driftFiniteUnpin]
  change ∑ x, f x = _
  rw [← sum_erase_add _ f (mem_univ (0 : Site s s)), hz, add_zero,
    sum_subtype (univ.erase 0) (p := fun x => x ≠ (0 : Site s s)) (by simp) f,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [f, driftFiniteUnpin, dite_eq_right x.property, EuclideanSpace.norm_sq_eq,
    WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

theorem first_dilated {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (α ζ : ℝ) (u : X → Amb d) :
    driftFiniteCoeff 1 (fun t => driftFiniteDilatedAction
      ((T.eval (t / driftCoupling α ζ t)).fold P) (driftCoupling α ζ t) t u) =
    actionTerm (foldedSlice T P 1) 1 u + α * actionTerm (foldedSlice T P 0) 1 u +
      actionTerm (foldedSlice T P 0) 2 u - (∑ x, ‖u x‖^2)/2 := by
  let r := driftCoupling α ζ
  let f (k j : Fin 3) := actionTerm (foldedSlice T P j) (k.val+1) u
  let H (k j : Fin 3) (t : ℝ) := r t * t ^ k.val * (t/r t)^j.val * f k j
  have h₀ : r 0 = 1 := by simp [r, driftCoupling]
  have hr : HasDerivAt r α 0 := by
    unfold r driftCoupling
    convert ((hasDerivAt_const (0:ℝ) 1).add
      ((hasDerivAt_id (0:ℝ)).const_mul α)).add
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul ζ) using 1
    · rfl
    · norm_num
  have htr : HasDerivAt (fun t => t/r t) 1 0 := by
    have he := (hasDerivAt_id (0:ℝ)).div hr (by rw [h₀]; exact one_ne_zero)
    change HasDerivAt (fun t => t/r t) _ 0 at he
    simpa only [id_eq, h₀, zero_mul, mul_one, sub_zero, one_pow, div_one] using he
  have hd (k j : Fin 3) : HasDerivAt (H k j)
      ((if k = 0 ∧ j = 0 then α * f k j else 0) +
       (if k = 1 ∧ j = 0 then f k j else 0) +
       (if k = 0 ∧ j = 1 then f k j else 0)) 0 := by
    have he := (((hr.mul (hasDerivAt_pow k.val (0:ℝ))).mul (htr.pow j.val)).mul_const (f k j))
    fin_cases k <;> fin_cases j <;>
      simpa [H, h₀, Fin.val_zero, Fin.val_one, Fin.val_two] using he
  have hsum : HasDerivAt (fun t => ∑ k : Fin 3, ∑ j : Fin 3, H k j t)
      (α * f 0 0 + f 1 0 + f 0 1) 0 := by
    have h' := HasDerivAt.sum (fun k : Fin 3 => fun _ : k ∈ univ =>
      HasDerivAt.sum (fun j : Fin 3 => fun _ : j ∈ univ => hd k j))
    convert h' using 1
    · simp only [Fin.sum_univ_three]
      rfl
    · simp [Fin.sum_univ_three]
      ring
  have harea : HasDerivAt (fun t => driftFiniteAreaAction t u) (-(∑ x, ‖u x‖^2)/2) 0 := by
    unfold driftFiniteAreaAction
    have h := (((hasDerivAt_id (0:ℝ)).neg.mul_const (∑ x, ‖u x‖^2)).div_const 2).sub
      (((hasDerivAt_pow 2 (0:ℝ)).mul_const (∑ x, ‖u x‖^4)).div_const 4)
    convert h using 1
    · funext t
      simp only [Pi.sub_apply, Pi.neg_apply, id_eq]
    · norm_num
  have he (t : ℝ) : driftFiniteDilatedAction ((T.eval (t/r t)).fold P) (r t) t u =
      (∑ k : Fin 3, ∑ j : Fin 3, H k j t) + driftFiniteAreaAction t u := by
    unfold driftFiniteDilatedAction
    rw [energy_action_sum]
    have hfold (k : Fin 3) := folded_diagonal hh hT P (k.val+1)
      (by omega) (by have := k.isLt; omega) u (t/r t)
    simp_rw [hfold, mul_sum, H, mul_assoc, f]
  unfold driftFiniteCoeff
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  change deriv (fun t => driftFiniteDilatedAction ((T.eval (t/r t)).fold P) (r t) t u) 0 = _
  simp_rw [he]
  have hd' := (hsum.add harea).deriv
  change deriv (fun t => (∑ k, ∑ j, H k j t) + driftFiniteAreaAction t u) 0 = _ at hd'
  rw [hd']
  dsimp [f]
  ring

theorem first_dilated_eq_reference {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (α ζ : ℝ) (u : X → Amb d) :
    driftFiniteCoeff 1 (fun t => driftFiniteDilatedAction
      ((T.eval (t / driftCoupling α ζ t)).fold P) (driftCoupling α ζ t) t u) =
      driftFiniteCoeff 1 (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) -
        (∑ x, ‖u x‖^2)/2 +
      α * driftFiniteQuadratic (Matrix.of ((T.eval 0).fold P).K) u := by
  rw [first_dilated hh hT]
  have he := energy_action_coeff hh hT P u 1
  change driftFiniteCoeff 1 _ = _ at he
  norm_num [Fin.sum_univ_three] at he
  rw [he]
  have h₀ := folded_diagonal hh hT P 1 (by decide) (by decide) u 0
  norm_num [Fin.sum_univ_three] at h₀
  rw [show driftFiniteQuadratic (Matrix.of ((T.eval 0).fold P).K) u =
    actionTerm ((T.eval 0).fold P) 1 u by simp [actionTerm], h₀]
  ring

theorem area_coeff_one {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) :
    driftFiniteCoeff 1 (fun t => driftFiniteAreaAction t u) = -(∑ x, ‖u x‖^2)/2 := by
  unfold driftFiniteCoeff driftFiniteAreaAction
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have h := (((hasDerivAt_id (0:ℝ)).neg.mul_const (∑ x, ‖u x‖^2)).div_const 2).sub
    (((hasDerivAt_pow 2 (0:ℝ)).mul_const (∑ x, ‖u x‖^4)).div_const 4)
  have he := h.deriv
  change deriv (fun t => -t*(∑ x, ‖u x‖^2)/2 - t^2*(∑ x, ‖u x‖^4)/4) 0 = _ at he
  simpa using he

theorem dilated_polynomial {d s : ℕ} [NeZero s]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C₀ : ℝ}
    (ha : CoefBound a σ C₀) (hjet : IsDriftEnergyJet univ κ a T) (hs : 3 ≤ s)
    (α ζ : ℝ) :
    ∃ A : MvPolynomial (DriftFinitePin s d) ℝ, A.totalDegree ≤ 4 ∧
      ∀ z, A.eval z = driftFiniteCoeff 1 (fun t => driftFiniteDilatedAction
        ((T.eval (t / driftCoupling α ζ t)).fold (Periods.square s s))
        (driftCoupling α ζ t) t (driftFiniteUnpin z)) := by
  let P := Periods.square s s
  let E (j : Fin 3) := energySlice (d := d) P κ a j
  let Q (j : Fin 3) (m : ℕ) := diagonalPolynomial pinBasis (iteratedFDeriv ℝ m (E j) 0)
  let A := C (1/2) * Q 1 2 + C (α/2) * Q 0 2 + C (1/24) * Q 0 4 -
    C (1/2) * ∑ i : DriftFinitePin s d, X i ^ 2
  have hQ (j : Fin 3) (m : ℕ) : (Q j m).totalDegree ≤ m := diagonalPolynomial_degree _ _
  have hdeg (p : MvPolynomial (DriftFinitePin s d) ℝ) (c : ℝ) :
      (C c * p).totalDegree ≤ p.totalDegree :=
    (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, zero_add])
  have harea : (∑ i : DriftFinitePin s d, X i ^ 2 : MvPolynomial _ ℝ).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans (by simp)
  refine ⟨A, ?_, fun z => ?_⟩
  · unfold A
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        exact max_le ((hdeg _ _).trans ((hQ 1 2).trans (by decide)))
          ((hdeg _ _).trans ((hQ 0 2).trans (by decide)))
      · exact (hdeg _ _).trans (hQ 0 4)
    · exact (hdeg _ _).trans (harea.trans (by decide))
  · rw [first_dilated hh hT]
    have hm (j : Fin 3) (k : ℕ) (hk : 1 ≤ k) (hk' : k+j.val ≤ 3) :
        actionTerm (foldedSlice T P j) k (driftFiniteUnpin z) =
          (Q j (2*k)).eval z / ((2*k).factorial : ℝ) := by
      have hmk : 2*k = 2 ∨ 2*k = 4 ∨ 2*k = 6 := by omega
      rw [actionTerm_entry _ k hk (by omega),
        match_folded_slice hh hT ha hjet hs _ hmk j (by omega),
        diag_derivative]
      simp only [Q, diagonalPolynomial_eval, unpin_basis_sum, E, P]
    simp only [A, eval_sub, eval_add, eval_mul, eval_C, eval_sum, eval_pow, eval_X]
    rw [hm 1 1 (by decide) (by decide), hm 0 1 (by decide) (by decide),
      hm 0 2 (by decide) (by decide), pin_norm_sq]
    norm_num
    ring

end

end SigmaModel.DriftFiniteCoarseAux
