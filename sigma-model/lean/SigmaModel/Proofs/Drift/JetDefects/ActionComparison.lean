module

public import SigmaModel.Proofs.Drift.JetDefects.Compare

/-!
# Polynomial defects of the matched finite actions, L2238–2244 and L2424–2440
-/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftJetDefects.Comparison

noncomputable section

variable {d L s : ℕ} [NeZero L] [NeZero s] (D : Comparison d L s)

@[expose] def output (z : DriftFinitePin s d → ℝ) (t : ℝ) :=
  driftFiniteOutputAction D.toSquareInput.Q (D.toSquareInput.V t) t (driftFiniteUnpin z)

@[expose] def dilated (z : DriftFinitePin s d → ℝ) (t : ℝ) :=
  driftFiniteDilatedAction (D.W t) (D.r t) t (driftFiniteUnpin z)

theorem coarse_action (t : ℝ) (v : Site s s → Amb d) :
    driftFiniteDilatedAction (D.W t) (D.r t) t v =
      (D.coarse 2 t).diag v / 2 + t * (D.coarse 4 t).diag v / 24 +
      t ^ 2 * (D.coarse 6 t).diag v / 720 + driftFiniteAreaAction t v := by
  have h₂ : (D.coarse 2 t).diag v = 2 * D.r t * driftFiniteQuadratic (Matrix.of (D.W t).K) v := by
    unfold DriftTensor.diag
    change (∑ I : Fin 2 → Site s s,
      D.r t * ((D.W t).K (I 0) (I 1) * inner ℝ (v (I 0)) (v (I 1)))) = _
    rw [← Finset.mul_sum, ← (finTwoArrowEquiv (Site s s)).symm.sum_comp]
    simp [driftFiniteQuadratic, Fintype.sum_prod_type]
    ring
  have h₄ : (D.coarse 4 t).diag v = D.r t * (D.W t).F.diag v := by
    unfold DriftTensor.diag
    exact Eq.symm (Finset.mul_sum _ _ _)
  have h₆ : (D.coarse 6 t).diag v = D.r t * (D.W t).G.diag v := by
    unfold DriftTensor.diag
    exact Eq.symm (Finset.mul_sum _ _ _)
  rw [h₂, h₄, h₆]
  unfold driftFiniteDilatedAction driftFiniteEnergyAction
  ring

theorem fine_slots (m : ℕ) (t : ℝ) (v : Site s s → Amb d) :
    (D.fine m t).diag v =
      ∑ I : Fin m → Site s s × Fin d, slotEntry (D.fine m t) I * ∏ i, v (I i).1 (I i).2 :=
  tensor_diagonal_slots _ v (map_entry_multilinear _ _ _)

theorem coarse_slots (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (t : ℝ) (v : Site s s → Amb d) :
    (D.coarse m t).diag v =
      ∑ I : Fin m → Site s s × Fin d, slotEntry (D.coarse m t) I * ∏ i, v (I i).1 (I i).2 :=
  tensor_diagonal_slots _ v (D.coarse_multilinear m hm t)

theorem slot_difference (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (t : ℝ) (v : Site s s → Amb d) :
    (D.fine m t).diag v - (D.coarse m t).diag v =
      ∑ I : Fin m → Site s s × Fin d, slotEntry (D.defect m t) I * ∏ i, v (I i).1 (I i).2 := by
  rw [D.fine_slots m t v, D.coarse_slots m hm t v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold slotEntry defect
  ring

theorem output_smooth (z : DriftFinitePin s d → ℝ) : ContDiffAt ℝ 2 (D.output z) 0 := by
  let v := driftFiniteUnpin z
  have hdiag (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
      ContDiffAt ℝ 2 (fun t => (D.fine m t).diag v) 0 := by
    simp_rw [D.fine_slots m]
    exact ContDiffAt.sum fun I _ => (D.fine_smooth m hm _ _).mul contDiffAt_const
  have harea : ContDiffAt ℝ 2 (fun t => driftFiniteAreaAction t v) 0 := by
    unfold driftFiniteAreaAction
    fun_prop
  have h₂ := (hdiag 2 (Or.inl rfl)).div_const 2
  have h₄ := (contDiffAt_id.mul (hdiag 4 (Or.inr (Or.inl rfl)))).div_const 24
  have h₆ := ((contDiffAt_id.pow 2).mul (hdiag 6 (Or.inr (Or.inr rfl)))).div_const 720
  refine (((h₂.add h₄).add h₆).add harea).congr_of_eventuallyEq ?_
  exact D.toSquareInput.action_reconstruct (0, ⟨0, D.hd⟩) v

theorem dilated_smooth (z : DriftFinitePin s d → ℝ) : ContDiffAt ℝ 2 (D.dilated z) 0 := by
  let v := driftFiniteUnpin z
  have hdiag (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
      ContDiffAt ℝ 2 (fun t => (D.coarse m t).diag v) 0 := by
    simp_rw [D.coarse_slots m hm]
    exact ContDiffAt.sum fun I _ => (D.coarse_smooth m hm _ _).mul contDiffAt_const
  have harea : ContDiffAt ℝ 2 (fun t => driftFiniteAreaAction t v) 0 := by
    unfold driftFiniteAreaAction
    fun_prop
  have h₂ := (hdiag 2 (Or.inl rfl)).div_const 2
  have h₄ := (contDiffAt_id.mul (hdiag 4 (Or.inr (Or.inl rfl)))).div_const 24
  have h₆ := ((contDiffAt_id.pow 2).mul (hdiag 6 (Or.inr (Or.inr rfl)))).div_const 720
  refine (((h₂.add h₄).add h₆).add harea).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => D.coarse_action t v

@[expose] def R : MvPolynomial (DriftFinitePin s d) ℝ :=
  defectPolynomial 1 (1 / 2) (D.defect 2) + defectPolynomial 0 (1 / 24) (D.defect 4)

@[expose] def S : MvPolynomial (DriftFinitePin s d) ℝ :=
  defectPolynomial 2 (1 / 4) (D.defect 2) + defectPolynomial 1 (1 / 24) (D.defect 4) +
    defectPolynomial 0 (1 / 720) (D.defect 6)

theorem coeffs (z : DriftFinitePin s d → ℝ) :
    driftFiniteCoeff 1 (D.output z) = driftFiniteCoeff 1 (D.dilated z) + D.R.eval z ∧
    driftFiniteCoeff 2 (D.output z) = driftFiniteCoeff 2 (D.dilated z) + D.S.eval z := by
  apply action_difference_coefficients (D.defect 2) (D.defect 4) (D.defect 6)
    (D.defect_slot_smooth 2 (Or.inl rfl)) (D.defect_slot_smooth 4 (Or.inr (Or.inl rfl)))
    (D.defect_slot_smooth 6 (Or.inr (Or.inr rfl))) z _ _ _ (D.output_smooth z) (D.dilated_smooth z)
  let v := driftFiniteUnpin z
  filter_upwards [D.toSquareInput.action_reconstruct (0, ⟨0, D.hd⟩) v] with t ht
  rw [show D.output z t = _ from ht, show D.dilated z t = _ from D.coarse_action t v]
  rw [← D.slot_difference 2 (Or.inl rfl), ← D.slot_difference 4 (Or.inr (Or.inl rfl)),
    ← D.slot_difference 6 (Or.inr (Or.inr rfl))]
  simp only [fine, v]
  ring

theorem degree_bounds : D.R.totalDegree ≤ 6 ∧ D.S.totalDegree ≤ 6 := by
  have h (m j : ℕ) (b : ℝ) : (defectPolynomial j b (D.defect m)).totalDegree ≤ m :=
    defectPolynomial_degree j b _
  unfold R S
  constructor
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by exact (h 2 1 _).trans (by decide))
      ((h 4 0 _).trans (by decide)))
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans
        (max_le ((h 2 2 _).trans (by decide)) ((h 4 1 _).trans (by decide)))) (h 6 0 _))

theorem norm_bound : driftPolynomialNorm D.R + driftPolynomialNorm D.S ≤
    5 * (d : ℝ) ^ 6 * (s : ℝ) ^ 12 * (D.E * Real.exp (-D.c * s)) := by
  let N := (Fintype.card (Site s s × Fin d) : ℝ)
  let δ := D.E * Real.exp (-D.c * s)
  have hN : N = (s : ℝ) ^ 2 * d := by
    simp [N, Site, Fintype.card_prod, ZMod.card, pow_two]
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast D.hd
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s from (by decide : 1 ≤ 3).trans D.hs)
  have hN₁ : 1 ≤ N := by rw [hN]; nlinarith
  have hδ : 0 ≤ δ := mul_nonneg D.hE.le (Real.exp_pos _).le
  have h (m j : ℕ) (b : ℝ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
      (hj : j < 4 - m / 2) (hb : |b| ≤ 1) :
      driftPolynomialNorm (defectPolynomial j b (D.defect m)) ≤ N ^ 6 * δ := by
    apply (defectPolynomial_norm j b _ hδ hb (D.defect_entry_bound m hm j hj)).trans
    have hm' : m ≤ 6 := by omega
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN₁ hm') hδ
  have hR := polynomial_norm_add (defectPolynomial 1 (1/2) (D.defect 2))
    (defectPolynomial 0 (1/24) (D.defect 4))
  have hS := polynomial_norm_add
    (defectPolynomial 2 (1/4) (D.defect 2) + defectPolynomial 1 (1/24) (D.defect 4))
    (defectPolynomial 0 (1/720) (D.defect 6))
  have hS' := polynomial_norm_add (defectPolynomial 2 (1/4) (D.defect 2))
    (defectPolynomial 1 (1/24) (D.defect 4))
  have h21 := h 2 1 (1/2) (Or.inl rfl) (by decide) (by norm_num)
  have h40 := h 4 0 (1/24) (Or.inr (Or.inl rfl)) (by decide) (by norm_num)
  have h22 := h 2 2 (1/4) (Or.inl rfl) (by decide) (by norm_num)
  have h41 := h 4 1 (1/24) (Or.inr (Or.inl rfl)) (by decide) (by norm_num)
  have h60 := h 6 0 (1/720) (Or.inr (Or.inr rfl)) (by decide) (by norm_num)
  change driftPolynomialNorm D.R + driftPolynomialNorm D.S ≤ _
  calc
    _ ≤ 5 * N ^ 6 * δ := by unfold R S; linarith
    _ = _ := by rw [hN]; unfold δ; ring

end

end SigmaModel.DriftJetDefects.Comparison
