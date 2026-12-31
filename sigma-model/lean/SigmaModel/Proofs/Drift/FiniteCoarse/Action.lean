module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Radial
public import SigmaModel.Proofs.Drift.TorusIntegrals.Kinetic
import all SigmaModel.Proofs.Drift.FiniteCoarse.Energy
import all SigmaModel.Proofs.Drift.FiniteCoarse.Radial
import all SigmaModel.Proofs.Drift.Ward.Energy

/-! # Identification of the action coefficients, L2188–2192 and L2458–2470. -/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftFiniteCoarseAux

noncomputable section

theorem coeff_power_mul (f : ℝ → ℝ) (n j : ℕ) (hf : ContDiffAt ℝ n f 0) :
    driftFiniteCoeff n (fun t => t ^ j * f t) =
      if j ≤ n then driftFiniteCoeff (n-j) f else 0 := by
  unfold driftFiniteCoeff
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℝ n (fun t : ℝ => t ^ j) 0 by fun_prop) hf]
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, sum_eq_single j]
    · simp only [ite_true]
      have h := Nat.choose_mul_factorial_mul_factorial hj
      have h' : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
        exact_mod_cast h
      field_simp [← mul_assoc]
      linear_combination iteratedDeriv (n-j) f 0 * h'
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · rw [ite_eq_right hj, sum_eq_zero, zero_div]
    intro i hi
    have hne : i ≠ j := by have := mem_range.mp hi; omega
    simp [hne]

theorem coeff_finite_sum {I : Type} [Fintype I] (f : I → ℝ → ℝ) (n : ℕ)
    (hf : ∀ i, ContDiffAt ℝ n (f i) 0) :
    driftFiniteCoeff n (fun t => ∑ i, f i t) = ∑ i, driftFiniteCoeff n (f i) := by
  unfold driftFiniteCoeff
  rw [iteratedDeriv_fun_sum (fun i _ => hf i), sum_div]

theorem entry_two_diag {d : ℕ} {X : Type} [Fintype X]
    (T : DriftTensors d X) (u : X → Amb d) :
    (T.entry 2).diag u = 2 * driftFiniteQuadratic (Matrix.of T.K) u := by
  unfold DriftTensor.diag driftFiniteQuadratic
  rw [← (finTwoArrowEquiv X).symm.sum_comp]
  simp only [Fintype.sum_prod_type, DriftTensors.entry, Matrix.of_apply]
  have hs (x y : X) : (finTwoArrowEquiv X).symm (x,y) = ![x,y] := rfl
  simp only [hs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem timeSlice_zero {d s : ℕ} [NeZero s]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (a : PolyCoef)
    (j : Fin 3) (u : Site s s → Amb d) :
    gramTimeSlice (Periods.square s s) κ a j u 0 = 0 := by
  have hm : timeGram u 0 = fun _ _ => 1 := by
    funext x y
    simp [timeGram, DriftFinite.height, DriftFinite.clipped]
  unfold gramTimeSlice
  rw [hm]
  have hr := DriftTorus.kinetic_row_zero (s := s) hκ
  unfold DriftWard.gramEnergyCoeff
  have hkin : (∑ x : Site s s, ∑ y,
      foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer κ) x y *
        (1 : ℝ)) = 0 := by
    simp only [mul_one]
    change ∑ x, ∑ y, DriftTorus.kinetic s κ x y = 0
    simp only [hr, sum_const_zero]
  rw [hkin, zero_div]
  have hp (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 0 < p.2 := by
    rcases p with ⟨j,k⟩
    simp [polyOrders, Prod.mk.injEq] at hp
    omega
  have hz (p : ℕ × ℕ) (hp' : p ∈ polyOrders) (o : Site s s) :
      DriftWard.gramPoly (Periods.square s s) univ a p o (fun _ _ => 1) = 0 := by
    unfold DriftWard.gramPoly DriftWard.localGram DriftWard.unitGram
    simp only [mul_one, sub_self, zero_add, sum_const_zero, zero_div, mul_zero, sub_zero]
    simp [Finset.prod_const, Fintype.card_fin, zero_pow (Nat.ne_of_gt (hp p hp'))]
  simp only [ite_self, zero_add]
  apply sum_eq_zero
  intro p hp'
  exact sum_eq_zero fun o _ => hz p (mem_filter.mp hp').1 o

theorem matched_timeSlice {d s : ℕ} [NeZero s] {T : DriftSeries d Lattice}
    {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (hjet : IsDriftEnergyJet univ κ a T) (hs : 3 ≤ s)
    (u : Site s s → Amb d) (j : Fin 3) (k : ℕ)
    (hk : 1 ≤ k) (hjk : j.val + k ≤ 3) :
    let P := Periods.square s s
    driftFiniteCoeff k (gramTimeSlice P κ a j u) =
      ((foldedSlice T P j).entry (2*k)).diag u / ((2*k).factorial : ℝ) := by
  intro P
  have hm : 2*k = 2 ∨ 2*k = 4 ∨ 2*k = 6 := by omega
  have hj : j.val < 4 - (2*k) / 2 := by omega
  rw [gramTimeSlice_jet, ← match_folded_slice hh hT ha hjet hs _ hm j hj]

def actionTerm {d : ℕ} {X : Type} [Fintype X] (A : DriftTensors d X) (k : ℕ)
    (u : X → Amb d) : ℝ :=
  if k = 1 then driftFiniteQuadratic (Matrix.of A.K) u
  else if k = 2 then A.F.diag u / 24 else if k = 3 then A.G.diag u / 720 else 0

theorem actionTerm_entry {d : ℕ} {X : Type} [Fintype X] (A : DriftTensors d X)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) (u : X → Amb d) :
    actionTerm A k u = (A.entry (2*k)).diag u / ((2*k).factorial : ℝ) := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl
  · change driftFiniteQuadratic (Matrix.of A.K) u = (A.entry 2).diag u / 2
    rw [entry_two_diag]
    ring
  · norm_num [actionTerm, DriftTensors.entry]
  · norm_num [actionTerm, DriftTensors.entry]

theorem folded_diagonal {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) (u : X → Amb d) (t : ℝ) :
    actionTerm ((T.eval t).fold P) k u =
      ∑ j : Fin 3, t ^ j.val * actionTerm (foldedSlice T P j) k u := by
  simp_rw [actionTerm_entry _ k hk hk']
  have hm : 2*k = 2 ∨ 2*k = 4 ∨ 2*k = 6 := by omega
  unfold DriftTensor.diag
  simp_rw [folded_entry_polynomial hh hT P _ hm]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, mul_div_assoc]

theorem energy_action_sum {d : ℕ} {X : Type} [Fintype X] (A : DriftTensors d X)
    (u : X → Amb d) (t : ℝ) :
    driftFiniteEnergyAction A t u =
      ∑ k : Fin 3, t ^ k.val * actionTerm A (k.val+1) u := by
  simp [driftFiniteEnergyAction, Fin.sum_univ_three, actionTerm]
  ring

theorem energy_action_coeff {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (u : X → Amb d) (n : Fin 3) :
    driftFiniteCoeff n.val (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) =
      ∑ j : Fin 3, if j.val ≤ n.val then
        actionTerm (foldedSlice T P j) (n.val - j.val+1) u else 0 := by
  have hfold (k : Fin 3) (t : ℝ) := folded_diagonal hh hT P (k.val+1)
    (by omega) (by have := k.isLt; omega) u t
  simp_rw [energy_action_sum, hfold]
  have he (t : ℝ) : (∑ k : Fin 3, t ^ k.val *
      ∑ j : Fin 3, t ^ j.val * actionTerm (foldedSlice T P j) (k.val+1) u) =
      ∑ j : Fin 3, ∑ k : Fin 3, t ^ (j.val+k.val) *
        actionTerm (foldedSlice T P j) (k.val+1) u := by
    simp_rw [mul_sum, pow_add]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp_rw [he]
  rw [coeff_finite_sum]
  · apply sum_congr rfl
    intro j _
    rw [coeff_finite_sum]
    · simp_rw [coeff_power_mul _ _ _ contDiffAt_const, driftFiniteCoeff, iteratedDeriv_const]
      fin_cases n <;> fin_cases j <;> norm_num [Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two, Nat.factorial]
    · intro k
      fun_prop
  · intro j
    fun_prop

theorem gramEnergy_coeff {d s : ℕ} [NeZero s] {T : DriftSeries d Lattice}
    {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (hjet : IsDriftEnergyJet univ κ a T) (hs : 3 ≤ s)
    (u : Site s s → Amb d) (n : Fin 3) :
    let P := Periods.square s s
    driftFiniteCoeff (n.val+1) (fun t => ∑ j : Fin 3, t ^ j.val *
      gramTimeSlice P κ a j u t) =
      driftFiniteCoeff n.val (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) := by
  intro P
  rw [energy_action_coeff hh hT, coeff_finite_sum]
  · apply sum_congr rfl
    intro j _
    have hsm : ContDiffAt ℝ (n.val+1 : ℕ) (gramTimeSlice P κ a j u) 0 :=
      (gramTimeSlice_smooth P κ a j u).contDiffAt.of_le (by
        rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top)
    rw [coeff_power_mul _ _ _ hsm]
    · by_cases hj : j.val ≤ n.val
      · rw [ite_eq_left hj, ite_eq_left (by omega : j.val ≤ n.val+1),
          show n.val+1-j.val = n.val-j.val+1 by omega,
          matched_timeSlice hh hT ha hjet hs u j _ (by omega) (by omega),
          actionTerm_entry _ _ (by omega) (by omega)]
      · rw [ite_eq_right hj]
        split_ifs with h'
        · rw [show n.val+1-j.val = 0 by omega]
          simpa [driftFiniteCoeff, iteratedDeriv_zero] using timeSlice_zero hκ a j u
        · rfl
  · intro j
    exact (contDiffAt_id.pow _).mul ((gramTimeSlice_smooth P κ a j u).contDiffAt.of_le
      (by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top))

end

end SigmaModel.DriftFiniteCoarseAux
