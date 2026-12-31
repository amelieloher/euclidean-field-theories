module

public import SigmaModel.Proofs.Spin.Source.ScalarInsertions

/-!
# Global polynomial bounds for the chart remainder
L3472–L3487. The action incident budget bounds total coefficient mass
by the number of joint sites. The resulting polynomial growth controls
the discarded Gaussian region, including directional derivatives.
-/

public section

namespace SigmaModel.SpinSource

/-- The unweighted mass is bounded by the incident budget summed over sites. -/
theorem incident_total_mass {I : Type} [Fintype I] {m : ℕ} (hm : 0 < m)
    (A : (Fin m → I) → ℝ) (d : I → I → ℝ) (η N : ℝ)
    (hd : ∀ i j, 0 ≤ d i j) (hη : 0 ≤ η)
    (hA : ∀ i, spinWickIncident d η i A ≤ N) :
    (∑ v, |A v|) ≤ (Fintype.card I : ℝ) * N := by
  classical
  let j : Fin m := ⟨0, hm⟩
  have hsum (v : Fin m → I) :
      |A v| ≤ ∑ i : I, (if ∃ k, v k = i then
        |A v| * Real.exp (η * ∑ k, d i (v k)) else 0) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      if ∃ k, v k = i then |A v| * Real.exp (η * ∑ k, d i (v k)) else 0)
      (fun i _ => by split <;> positivity) (Finset.mem_univ (v j)))
    rw [ite_eq_left ⟨j, rfl⟩]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hη (Finset.sum_nonneg fun k _ => hd _ _)))
  calc
    _ ≤ ∑ v, ∑ i : I, (if ∃ k, v k = i then
        |A v| * Real.exp (η * ∑ k, d i (v k)) else 0) :=
      Finset.sum_le_sum fun v _ => hsum v
    _ = ∑ i, spinWickIncident d η i A := by
      rw [Finset.sum_comm]
      unfold spinWickIncident
      simp only [Finset.sum_filter]
    _ ≤ _ := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA i)

/-- The unweighted mass is bounded by an anchored exponential budget. -/
theorem anchor_total_mass {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (d : I → I → ℝ) (η : ℝ) (o : I)
    (hd : ∀ i, 0 ≤ d o i) (hη : 0 ≤ η) :
    (∑ v, |A v|) ≤ spinWickAnchor d η o A := by
  unfold spinWickAnchor
  exact Finset.sum_le_sum fun v _ => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hη (Finset.sum_nonneg fun k _ => hd _)))

/-- The direction derivative is bounded by a global polynomial in the
coordinate norm, with a single factor of the direction norm. -/
theorem wick_direction_growth {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (z h : I → ℝ) :
    |fderiv ℝ (spinWickEval A) z h| ≤
      (m : ℝ) * (∑ v, |A v|) * ‖h‖ * (1 + ‖z‖) ^ (m - 1) := by
  classical
  rw [wickEval_directional]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (j : Fin m) : |∑ v, A v * ∏ i, if i = j then h (v i) else z (v i)| ≤
      (∑ v, |A v|) * ‖h‖ * (1 + ‖z‖) ^ (m - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    rw [abs_mul, ← Finset.mul_prod_erase Finset.univ
      (fun i => if i = j then h (v i) else z (v i)) (Finset.mem_univ j), ite_eq_left rfl, abs_mul,
      Finset.abs_prod, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine mul_le_mul (norm_le_pi_norm h (v j)) ?_ (by positivity) (norm_nonneg _)
    calc
      _ ≤ ∏ _i ∈ Finset.univ.erase j, (1 + ‖z‖) := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i hi
        rw [ite_eq_right (Finset.ne_of_mem_erase hi), ← Real.norm_eq_abs]
        exact (norm_le_pi_norm z (v i)).trans (by linarith)
      _ = _ := by simp
  calc
    _ ≤ ∑ _j : Fin m, (∑ v, |A v|) * ‖h‖ * (1 + ‖z‖) ^ (m - 1) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by simp; ring

end SigmaModel.SpinSource
