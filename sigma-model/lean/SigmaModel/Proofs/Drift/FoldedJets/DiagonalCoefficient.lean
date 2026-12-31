module

public import SigmaModel.Proofs.Drift.FoldedJets.MixedCoefficient
public import SigmaModel.Proofs.Drift.JetDefects.Coordinates
public import SigmaModel.Proofs.Drift.Ward.Jets
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth

/-!
# Time and external coefficients of a diagonal finite tensor,
L2264–2271.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftJetDefects DriftWard MvPolynomial

noncomputable section

variable {d m : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : ℝ → DriftTensor d Y m)

def diagonalCoeff (j : ℕ) (v : Y → Amb d) : ℝ :=
  driftFiniteCoeff j (fun t => (A t).diag v / m.factorial)

omit [DecidableEq Y] in
theorem diagonal_coeff_slots (j : ℕ) (v : Y → Amb d)
    (hA : ∀ t I, ∃ B : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, A t I w = B w)
    (hs : ∀ I w, ContDiffAt ℝ j (fun t => A t I w) 0) :
    diagonalCoeff A j v =
      ∑ I : Fin m → Y × Fin d,
        (driftFiniteCoeff j (fun t => slotEntry (A t) I) *
          ∏ i, v (I i).1 (I i).2) / m.factorial := by
  unfold diagonalCoeff driftFiniteCoeff
  simp_rw [tensor_diagonal_slots (A _) v (hA _)]
  rw [iteratedDeriv_div_const,iteratedDeriv_fun_sum
    (fun I _ => (show ContDiffAt ℝ j (fun t => slotEntry (A t) I) 0 from
      hs _ _).mul contDiffAt_const),Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro I _
  rw [iteratedDeriv_mul_const_field]
  ring

omit [DecidableEq Y] in
theorem diagonal_coeff_smooth (j : ℕ)
    (hA : ∀ t I, ∃ B : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, A t I w = B w)
    (hs : ∀ I w, ContDiffAt ℝ j (fun t => A t I w) 0) {r : ℕ∞} :
    ContDiff ℝ r (diagonalCoeff A j) := by
  rw [show diagonalCoeff A j = _ from funext fun v => diagonal_coeff_slots A j v hA hs]
  apply ContDiff.sum
  intro I _
  apply ContDiff.div_const
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  let L := (EuclideanSpace.proj (𝕜 := ℝ) (I i).2).comp
    (ContinuousLinearMap.proj (I i).1 : (Y → Amb d) →L[ℝ] Amb d)
  exact L.contDiff

theorem diagonal_coeff_mixed (j l : ℕ) (I : Fin l → Y) (w : Fin l → Amb d)
    (hA : ∀ t J, ∃ B : (Amb d) [×m]→L[ℝ] ℝ, ∀ z, A t J z = B z)
    (hs : ∀ J z, ContDiffAt ℝ j (fun t => A t J z) 0) :
    driftDerivative (diagonalCoeff A j) I w =
      driftFiniteCoeff j (fun t => driftDerivative (fun v => (A t).diag v / m.factorial) I w) := by
  let ι := Fin m → Y × Fin d
  let η := Y × Fin d
  let a (t : ℝ) (J : ι) := slotEntry (A t) J
  let b (v : Y → Amb d) (i : η) := v i.1 i.2
  let p : MvPolynomial (ι ⊕ η) ℝ :=
    ∑ J : ι, C ((m.factorial : ℝ)⁻¹) * X (.inl J) * ∏ i, X (.inr (J i))
  have he (t : ℝ) (v : Y → Amb d) :
      p.eval (Sum.elim (a t) (b v)) = (A t).diag v / m.factorial := by
    rw [tensor_diagonal_slots (A t) v (hA t)]
    simp only [p,map_sum,map_mul,eval_C,eval_X,map_prod,Sum.elim_inl,Sum.elim_inr,a,b,
      div_eq_inv_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ha (J : ι) : ContDiffAt ℝ j (fun t => a t J) 0 := hs _ _
  have hb (i : η) : ContDiffAt ℝ l (fun v => b v i) 0 := by
    let L := (EuclideanSpace.proj (𝕜 := ℝ) i.2).comp
      (ContinuousLinearMap.proj i.1 : (Y → Amb d) →L[ℝ] Amb d)
    exact L.contDiff.contDiffAt
  have h := polynomial_mixed_coeff p a b 0 (fun i => Pi.single (I i) (w i)) ha hb
  simp_rw [he] at h
  exact h.symm

theorem diagonal_read_derivative (f : (Y → Amb d) → ℝ) (hf : ContDiffAt ℝ ⊤ f 0)
    (l : ℕ) (I : Fin l → Y) (w : Fin l → Amb d) :
    driftDerivative (fun v => (driftDerivative (m := m) f).diag v / m.factorial) I w =
      if l = m then driftDerivative (m := l) f I w else 0 := by
  simp_rw [derivative_diag]
  unfold driftDerivative
  change iteratedFDeriv ℝ l (diagonalTerm (iteratedFDeriv ℝ m f 0)) 0 _ = _
  split_ifs with h
  · subst l
    rw [iterated_diagonalTerm_same hf]
  · rw [iterated_diagonalTerm_other _ h]
    rfl

end

end SigmaModel.DriftFoldedJets
