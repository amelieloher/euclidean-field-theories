module

public import SigmaModel.Statements.Spin.Pairings

/-!
# Ordered coefficients for SpinActionExpansion

L3477 uses a sum of local polynomials on the auxiliary torus. The local
coordinate maps can identify several slots with the same coordinate.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

/-- Collect the coefficients of a local polynomial after identifying its coordinates. -/
def transportCoefficients {J I : Type*} [Fintype J] {m : ℕ}
    (loc : J → I) (a : (Fin m → J) → ℝ) (v : Fin m → I) : ℝ :=
  open Classical in
  ∑ u ∈ Finset.univ.filter (fun u => loc ∘ u = v), a u

/-- Identifying repeated coordinates does not change the evaluation of the polynomial. -/
theorem eval_transport {J I : Type} [Fintype J] [Fintype I] {m : ℕ}
    (loc : J → I) (a : (Fin m → J) → ℝ) (z : I → ℝ) :
    spinWickEval (transportCoefficients loc a) z = spinWickEval a (z ∘ loc) := by
  classical
  simp only [spinWickEval, transportCoefficients, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun u : Fin m → J => loc ∘ u) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun u => a u * ∏ j, z (loc (u j)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← (Finset.mem_filter.mp hu).2]
  rfl

/-- The coefficient bound counts each local monomial that uses the given coordinate. -/
theorem incident_transport_le {J I : Type} [Fintype J] [Fintype I] {m : ℕ}
    (loc : J → I) (a : (Fin m → J) → ℝ) (d : I → I → ℝ) (η : ℝ) (o : I) :
    spinWickIncident d η o (transportCoefficients loc a) ≤
      open Classical in
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → J => ∃ j, loc (u j) = o),
        |a u| * Real.exp (η * ∑ j, d o (loc (u j))) := by
  classical
  unfold spinWickIncident transportCoefficients
  calc
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin m → I => ∃ j, v j = o),
        ∑ u ∈ Finset.univ.filter (fun u : Fin m → J => loc ∘ u = v),
          |a u| * Real.exp (η * ∑ j, d o (v j)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
    _ = _ := by
      have hi (v : Fin m → I) :
          (∑ u ∈ Finset.univ.filter (fun u : Fin m → J => loc ∘ u = v),
            |a u| * Real.exp (η * ∑ j, d o (v j))) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin m → J => loc ∘ u = v),
            |a u| * Real.exp (η * ∑ j, d o (loc (u j))) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← (Finset.mem_filter.mp hu).2]
        rfl
      simp_rw [hi]
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp

theorem eval_sum_coefficients {I T : Type} [Fintype I] {m : ℕ} (s : Finset T)
    (a : T → (Fin m → I) → ℝ) (z : I → ℝ) :
    spinWickEval (fun u => ∑ t ∈ s, a t u) z = ∑ t ∈ s, spinWickEval (a t) z := by
  simp only [spinWickEval, Finset.sum_mul]
  exact Finset.sum_comm

theorem incident_sum_coefficients {I T : Type} [Fintype I] {m : ℕ} (s : Finset T)
    (a : T → (Fin m → I) → ℝ) (d : I → I → ℝ) (η : ℝ) (o : I) :
    spinWickIncident d η o (fun u => ∑ t ∈ s, a t u) ≤
      ∑ t ∈ s, spinWickIncident d η o (a t) := by
  classical
  unfold spinWickIncident
  calc
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin m → I => ∃ j, v j = o),
        ∑ t ∈ s, |a t v| * Real.exp (η * ∑ j, d o (v j)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
    _ = _ := Finset.sum_comm

/-- A translated template covers a given coordinate at most once for each slot. -/
theorem incident_anchor_count {T J I : Type} [Fintype J] (s : Finset T) (loc : T → J → I)
    (hinj : ∀ j, Function.Injective (fun t => loc t j)) (o : I) :
    open Classical in
    (s.filter (fun t => ∃ j, loc t j = o)).card ≤ Fintype.card J := by
  classical
  have he : s.filter (fun t => ∃ j, loc t j = o) =
      Finset.univ.biUnion (fun j => s.filter (fun t => loc t j = o)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  rw [he]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j : J, 1 := by
      refine Finset.sum_le_sum fun j _ => Finset.card_le_one.mpr ?_
      intro a ha b hb
      exact hinj j ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    _ = _ := by simp

/-- A uniformly bounded local template has an incident bound independent of the period. -/
theorem incident_sum_transport_le {I J T : Type} [Fintype I] [Fintype J] {m : ℕ}
    (s : Finset T) (loc : T → J → I) (hinj : ∀ j, Function.Injective (fun t => loc t j))
    (a : T → (Fin m → J) → ℝ) (d : I → I → ℝ) {η D B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiam : ∀ t ∈ s, ∀ j k, d (loc t j) (loc t k) ≤ D)
    (hcoeff : ∀ t ∈ s, ∀ v, |a t v| ≤ B) (o : I) :
    spinWickIncident d η o (fun v => ∑ t ∈ s, transportCoefficients (loc t) (a t) v) ≤
      (Fintype.card J : ℝ) ^ (m + 1) * B * Real.exp (η * (m * D)) := by
  classical
  let good := s.filter (fun t => ∃ j, loc t j = o)
  let C := B * Real.exp (η * (m * D))
  have hC : 0 ≤ C := mul_nonneg hB (Real.exp_nonneg _)
  have hlocal (t : T) (ht : t ∈ s) : spinWickIncident d η o
      (transportCoefficients (loc t) (a t)) ≤
        if t ∈ good then (Fintype.card J : ℝ) ^ m * C else 0 := by
    refine (incident_transport_le (loc t) (a t) d η o).trans ?_
    by_cases hg : t ∈ good
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hg).2
      rw [ite_eq_left hg]
      calc
        _ ≤ ∑ _v : Fin m → J, C := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_ |>.trans ?_
          · intro v _ _
            positivity
          · refine Finset.sum_le_sum fun v _ => mul_le_mul (hcoeff t ht v) ?_
              (Real.exp_nonneg _) hB
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ hη
            rw [← hj]
            exact (Finset.sum_le_sum (fun k _ => hdiam t ht j (v k))).trans_eq (by simp)
        _ = _ := by simp
    · rw [ite_eq_right hg]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro v hv
      exact (hg (Finset.mem_filter.mpr ⟨ht, by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨v j, hj⟩⟩)).elim
  calc
    _ ≤ ∑ t ∈ s, spinWickIncident d η o (transportCoefficients (loc t) (a t)) :=
      incident_sum_coefficients _ _ _ _ _
    _ ≤ ∑ t ∈ s, if t ∈ good then (Fintype.card J : ℝ) ^ m * C else 0 :=
      Finset.sum_le_sum hlocal
    _ = (good.card : ℝ) * ((Fintype.card J : ℝ) ^ m * C) := by
      rw [← Finset.sum_filter]
      have hg : s.filter (fun t => t ∈ good) = good := by
        ext t
        simp only [Finset.mem_filter, good]
        tauto
      rw [hg, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) ^ m * C) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast incident_anchor_count s loc hinj o)
        (mul_nonneg (by positivity) hC)
    _ = _ := by unfold C; rw [pow_succ]; ring

end

end SigmaModel.SpinActionExpansion
