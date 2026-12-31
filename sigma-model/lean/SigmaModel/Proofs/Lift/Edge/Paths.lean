module

public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Path telescoping for LiftOneEdge, L4044–L4048. -/

public section

namespace SigmaModel.LiftEdge

/-- A coordinate-monotone walk to the origin stays in the coordinate box of its endpoint. -/
theorem box_chord {E : Type*} [SeminormedAddCommGroup E] (f : Lattice → E)
    (v : Lattice) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x i, (∀ j, min 0 (v j) ≤ x j ∧ x j ≤ max 0 (v j)) →
      (∀ j, min 0 (v j) ≤ (x + unitStep i) j ∧
        (x + unitStep i) j ≤ max 0 (v j)) →
      ‖f (x + unitStep i) - f x‖ ≤ u) :
    ‖f v - f 0‖ ≤ u * stepNorm v := by
  have aux (w : Lattice) (hw : ∀ j, min 0 (v j) ≤ w j ∧ w j ≤ max 0 (v j)) :
      ‖f w - f 0‖ ≤ u * stepNorm w := by
    generalize hm : stepNorm w = m
    induction m using Nat.strong_induction_on generalizing w with
    | h m ih =>
      by_cases hz : w = 0
      · subst w
        simp
        positivity
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra! hzero
        exact hz (funext hzero)
      by_cases hp : 0 < w j
      · let z := w - unitStep j
        have hz' (i : Fin 2) : min 0 (v i) ≤ z i ∧ z i ≤ max 0 (v i) := by
          by_cases hi : i = j
          · subst i
            simp only [z, Pi.sub_apply, unitStep, Pi.single_eq_same]
            have := hw j
            omega
          · simpa [z, unitStep, Pi.single_eq_of_ne hi] using hw i
        have hzw : z + unitStep j = w := sub_add_cancel _ _
        have hstep : stepNorm z + 1 = stepNorm w := by
          fin_cases j <;> simp [z, stepNorm, unitStep] at hp ⊢ <;> omega
        have hlt : stepNorm z < m := by omega
        have hsmall := ih _ hlt z hz' rfl
        have hed := h z j hz' (by rwa [hzw])
        rw [hzw] at hed
        calc
          _ ≤ ‖f w - f z‖ + ‖f z - f 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ u + u * stepNorm z := add_le_add hed hsmall
          _ = _ := by
            have he : (m : ℝ) = (stepNorm z : ℝ) + 1 := by exact_mod_cast hm ▸ hstep.symm
            rw [he]
            ring
      · let z := w + unitStep j
        have hz' (i : Fin 2) : min 0 (v i) ≤ z i ∧ z i ≤ max 0 (v i) := by
          by_cases hi : i = j
          · subst i
            simp only [z, Pi.add_apply, unitStep, Pi.single_eq_same]
            have := hw j
            omega
          · simpa [z, unitStep, Pi.single_eq_of_ne hi] using hw i
        have hstep : stepNorm z + 1 = stepNorm w := by
          fin_cases j <;> simp [z, stepNorm, unitStep] at hj hp ⊢ <;> omega
        have hlt : stepNorm z < m := by omega
        have hsmall := ih _ hlt z hz' rfl
        have hed := h w j hw hz'
        calc
          _ ≤ ‖f w - f z‖ + ‖f z - f 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ u + u * stepNorm z := add_le_add (by rwa [norm_sub_rev]) hsmall
          _ = _ := by
            have he : (m : ℝ) = (stepNorm z : ℝ) + 1 := by exact_mod_cast hm ▸ hstep.symm
            rw [he]
            ring
  exact aux v (fun _ => ⟨min_le_right _ _, le_max_right _ _⟩)

/-- Gradient control of a difference on a quotient, with the edge weights of L3992. -/
theorem edge_difference {G : Type} [AddCommGroup G] [Fintype G]
    {E : Type*} [SeminormedAddCommGroup E] (T : Periods G) (F : G → E) (o y : G) :
    ‖F y - F o‖ ≤ 2 * (1 + T.dist o y) ^ 11 *
      ∑ e : EdgeOf G, (1 + T.dist o e.1)⁻¹ ^ 10 * ‖F (T.tip e) - F e.1‖ := by
  classical
  let S := ∑ e : EdgeOf G, (1 + T.dist o e.1)⁻¹ ^ 10 * ‖F (T.tip e) - F e.1‖
  let r := T.dist o y
  have hr : 0 ≤ r := Tools.dist_nonneg T o y
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨v, hv, hd⟩ := ObsTorus.exists_shortest T o y
  let f := fun x : Lattice => F (o + T.proj x)
  have hd' (x : Lattice) (hx : ∀ j, min 0 (v j) ≤ x j ∧ x j ≤ max 0 (v j)) :
      T.dist o (o + T.proj x) ≤ r := by
    refine (ObsTorus.dist_le T (by abel)).trans ?_
    change euclNorm x ≤ T.dist o y
    rw [← hd]
    apply ObsTorus.euclNorm_mono
    intro j
    have := hx j
    rw [abs_le]
    by_cases hj : 0 ≤ v j
    · rw [abs_of_nonneg hj]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have he (x : Lattice) (i : Fin 2)
      (hx : ∀ j, min 0 (v j) ≤ x j ∧ x j ≤ max 0 (v j)) :
      ‖f (x + unitStep i) - f x‖ ≤ (1 + r) ^ 10 * S := by
    let e : EdgeOf G := (o + T.proj x, i)
    have ht : T.tip e = o + T.proj (x + unitStep i) := by
      simp [e, Periods.tip, Periods.step, map_add, add_assoc]
    have hh : (1 + T.dist o e.1)⁻¹ ^ 10 * ‖F (T.tip e) - F e.1‖ ≤ S :=
      Finset.single_le_sum (f := fun j : EdgeOf G =>
        (1 + T.dist o j.1)⁻¹ ^ 10 * ‖F (T.tip j) - F j.1‖)
        (fun j _ => by positivity) (Finset.mem_univ e)
    have hp : 0 < 1 + T.dist o e.1 := by linarith [Tools.dist_nonneg T o e.1]
    have hpow : (1 + T.dist o e.1) ^ 10 ≤ (1 + r) ^ 10 :=
      pow_le_pow_left₀ hp.le (by linarith [hd' x hx]) _
    change ‖F (o + T.proj (x + unitStep i)) - F e.1‖ ≤ _
    rw [← ht]
    calc
      _ ≤ (1 + T.dist o e.1) ^ 10 * S := by
        rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hp _)] at hh
        simpa [mul_comm] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hS
  have h := box_chord f v (u := (1 + r) ^ 10 * S) (mul_nonneg (by positivity) hS)
    (fun x i hx _ => he x i hx)
  have hcast : (stepNorm v : ℝ) ≤ 2 * r := by
    change (stepNorm v : ℝ) ≤ 2 * T.dist o y
    rw [← hd]
    exact DriftHighPrediction.stepNorm_le_two_eucl v
  have hh : f v = F y := by dsimp [f]; rw [hv]; congr 1; abel
  rw [hh, show f 0 = F o by simp [f]] at h
  calc
    _ ≤ (1 + r) ^ 10 * S * stepNorm v := h
    _ ≤ (1 + r) ^ 10 * S * (2 * (1 + r)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) hS)
    _ = _ := by change _ = 2 * (1 + r) ^ 11 * S; ring

end SigmaModel.LiftEdge

