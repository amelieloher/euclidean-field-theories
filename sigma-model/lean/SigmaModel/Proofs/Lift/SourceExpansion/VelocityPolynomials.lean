module

public import SigmaModel.Proofs.Lift.SourceExpansion.BlockQuadratic
public import SigmaModel.Proofs.Lift.SourceExpansion.FlatCoordinates

/-!
# Polynomial rotation velocity (L4028–L4035)

The common graph velocity has a constant singular coefficient, a linear
coefficient and a quadratic height correction.
-/

public section

open scoped RealInnerProductSpace
namespace SigmaModel.LiftSource

open MvPolynomial Bg LiftFlatScore

noncomputable section

variable {X Y : Type} {n : ℕ}

@[expose] def siteCoords (z : JointLabel X Y n → ℝ) (s : X ⊕ Y) : Amb n :=
  WithLp.toLp 2 (fun j => z (siteLabel s j))

@[expose] def linearCoord (A : Amb n →L[ℝ] Amb n) (s : X ⊕ Y) (j : Fin n) :
    MvPolynomial (JointLabel X Y n) ℝ :=
  ∑ k : Fin n, C (A (EuclideanSpace.single k 1) j) * MvPolynomial.X (siteLabel s k)

theorem linearCoord_eval (A : Amb n →L[ℝ] Amb n) (s : X ⊕ Y) (j : Fin n)
    (z : JointLabel X Y n → ℝ) :
    (linearCoord A s j).eval z = A (siteCoords z s) j := by
  classical
  have he : siteCoords z s = ∑ k : Fin n, z (siteLabel s k) • EuclideanSpace.single k 1 := by
    ext i
    simp [siteCoords, Pi.single_apply]
  rw [he, map_sum]
  simp [linearCoord, mul_comm]

theorem linearCoord_degree (A : Amb n →L[ℝ] Amb n) (s : X ⊕ Y) (j : Fin n) :
    (linearCoord A s j).totalDegree ≤ 1 := by
  unfold linearCoord
  exact LiftFlat.degree_sum_le _ _ _ (fun k _ =>
    (LiftFlat.degree_C_mul_le _ _).trans (by simp))

private theorem axis_entry_bound (A : Amb n →L[ℝ] Amb n) (hA : ‖A‖ ≤ 1) (j k : Fin n) :
    |A (EuclideanSpace.single k 1) j| ≤ 1 := by
  exact (PiLp.norm_apply_le _ _).trans ((A.le_opNorm _).trans (by simpa using hA))

/-- The norm of a local linear coordinate costs the number of spin components. -/
theorem linearCoord_norm (A : Amb n →L[ℝ] Amb n) (hA : ‖A‖ ≤ 1)
    (w : X ⊕ Y → ℝ) (hw : ∀ s, 0 ≤ w s) (s : X ⊕ Y) (j : Fin n) :
    liftPolyNorm (w ∘ labelSite) (linearCoord A s j) ≤ n * w s := by
  unfold linearCoord
  have hsite (k : Fin n) : labelSite (siteLabel (n := n) s k) = s := by cases s <;> rfl
  refine (LiftFlat.polyNorm_sum _ (fun i => hw _) _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, w s := by
      refine Finset.sum_le_sum fun k _ =>
        (LiftFlat.polyNorm_C_mul_le _ (fun i => hw _) _ _).trans ?_
      rw [LiftFlat.polyNorm_X, hsite]
      exact mul_le_of_le_one_left (hw s) (axis_entry_bound A hA j k)
    _ = _ := by simp [nsmul_eq_mul]

@[expose] def radiusPoly (e : Sph n) (s : X ⊕ Y) :
    MvPolynomial (JointLabel X Y n) ℝ :=
  ∑ j : Fin n, linearCoord (projection e) s j ^ 2

theorem radiusPoly_eval (e : Sph n) (s : X ⊕ Y) (z : JointLabel X Y n → ℝ) :
    (radiusPoly e s).eval z = ‖projection e (siteCoords z s)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [radiusPoly, linearCoord_eval]

theorem radiusPoly_degree (e : Sph n) (s : X ⊕ Y) : (radiusPoly e s).totalDegree ≤ 2 := by
  unfold radiusPoly
  exact LiftFlat.degree_sum_le _ _ _ (fun j _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (linearCoord_degree _ _ _)))

theorem radiusPoly_norm (e : Sph n) (w : X ⊕ Y → ℝ) (hw : ∀ s, 0 ≤ w s) (s : X ⊕ Y) :
    liftPolyNorm (w ∘ labelSite) (radiusPoly (n := n) e s) ≤ (n : ℝ) ^ 3 * w s ^ 2 := by
  unfold radiusPoly
  refine (LiftFlat.polyNorm_sum _ (fun i => hw _) _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (n * w s) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [pow_two]
      refine (LiftFlat.polyNorm_mul _ (fun i => hw _) _ _).trans ?_
      rw [← pow_two]
      exact pow_le_pow_left₀ (LiftFlat.polyNorm_nonneg _ (fun i => hw _) _)
        (linearCoord_norm _ (projection_norm e) w hw s j) _
    _ = _ := by simp [nsmul_eq_mul]; ring

@[expose] def velocity₀ (e : Sph n) (A : Amb n →L[ℝ] Amb n) (ρ : X ⊕ Y → ℝ)
    (i : JointLabel X Y n) : MvPolynomial (JointLabel X Y n) ℝ :=
  C (ρ (labelSite i) * projection e (A e) (labelComponent i))

@[expose] def velocity₁ (e : Sph n) (A : Amb n →L[ℝ] Amb n) (ρ : X ⊕ Y → ℝ)
    (i : JointLabel X Y n) : MvPolynomial (JointLabel X Y n) ℝ :=
  C (ρ (labelSite i)) * linearCoord ((projection e).comp (A.comp (projection e)))
    (labelSite i) (labelComponent i)

@[expose] def velocity₂ (e : Sph n) (A : Amb n →L[ℝ] Amb n) (ρ : X ⊕ Y → ℝ)
    (i : JointLabel X Y n) : MvPolynomial (JointLabel X Y n) ℝ :=
  C (-(1 / 2 : ℝ) * ρ (labelSite i) * projection e (A e) (labelComponent i)) *
    radiusPoly e (labelSite i)

theorem velocityDegrees (e : Sph n) (A : Amb n →L[ℝ] Amb n) (ρ : X ⊕ Y → ℝ)
    (i : JointLabel X Y n) :
    (velocity₀ e A ρ i).totalDegree ≤ 0 ∧ (velocity₁ e A ρ i).totalDegree ≤ 1 ∧
      (velocity₂ e A ρ i).totalDegree ≤ 2 := by
  exact ⟨by rw [velocity₀, totalDegree_C],
    (LiftFlat.degree_C_mul_le _ _).trans (linearCoord_degree _ _ _),
    (LiftFlat.degree_C_mul_le _ _).trans (radiusPoly_degree _ _)⟩

/-- Uniform local coefficient budgets of the velocity terms, with a factor
of the prediction coefficient on each site. -/
theorem velocityNorms (e : Sph n) (A : Amb n →L[ℝ] Amb n) (hA : ‖A‖ ≤ 1)
    (ρ : X ⊕ Y → ℝ) (w : X ⊕ Y → ℝ) (hw : ∀ s, 0 ≤ w s) (i : JointLabel X Y n) :
    let N := ((n : ℝ) + 1) ^ 3
    let s := labelSite i
    liftPolyNorm (w ∘ labelSite) (velocity₀ e A ρ i) ≤ N * |ρ s| ∧
      liftPolyNorm (w ∘ labelSite) (velocity₁ e A ρ i) ≤ N * |ρ s| * w s ∧
      liftPolyNorm (w ∘ labelSite) (velocity₂ e A ρ i) ≤ N * |ρ s| * w s ^ 2 := by
  intro N s
  have hN : 1 ≤ N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hn : (n : ℝ) ≤ N := by
    exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide))
  have hn₃ : (n : ℝ) ^ 3 ≤ N :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) _
  have he : |projection e (A e) (labelComponent i)| ≤ 1 := by
    refine (PiLp.norm_apply_le (projection e (A e) : Amb n) (labelComponent i)).trans ?_
    exact ((projection e).le_opNorm _).trans (by
      have h := (A.le_opNorm (e : Amb n)).trans (by simpa using hA)
      exact (mul_le_mul (projection_norm e) h (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
  have hcomp : ‖(projection e).comp (A.comp (projection e))‖ ≤ 1 := by
    have h : ‖A.comp (projection e)‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hA (projection_norm e) (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (projection_norm e) h (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rw [velocity₀, LiftFlat.polyNorm_C, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans
      (le_mul_of_one_le_left (abs_nonneg _) hN)
  · refine (LiftFlat.polyNorm_C_mul_le _ (fun i => hw _) _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (linearCoord_norm _ hcomp w hw s _)
      (abs_nonneg _)).trans ?_
    calc
      _ = (n : ℝ) * |ρ s| * w s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (abs_nonneg _)) (hw s)
  · refine (LiftFlat.polyNorm_C_mul_le _ (fun i => hw _) _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-(1 / 2) : ℝ) ≤ 0), neg_neg]
    calc
      _ ≤ (1 / 2 * |ρ s| * 1) * ((n : ℝ) ^ 3 * w s ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
          (radiusPoly_norm e w hw s) (LiftFlat.polyNorm_nonneg _ (fun i => hw _) _)
          (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        calc
          _ = (1 / 2 : ℝ) * ((n : ℝ) ^ 3 * |ρ s| * w s ^ 2) := by ring
          _ ≤ _ := (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (by gcongr)

/-- Leading linear coordinate substitution of L4032. -/
@[expose] def leadingSubst (e : Sph n) (parent : X → Y)
    (i : JointLabel X Y n) : MvPolynomial (JointLabel X Y n) ℝ :=
  match i with
  | Sum.inl j => linearCoord (projection e) (Sum.inl j.1) j.2 +
      linearCoord (projection e) (Sum.inr (parent j.1)) j.2
  | Sum.inr j => MvPolynomial.X (Sum.inr j)

/-- Anchor a polynomial by setting every fine argument to zero. -/
@[expose] def anchorSubst (i : JointLabel X Y n) : MvPolynomial (JointLabel X Y n) ℝ :=
  i.elim (fun _ => 0) (fun j => MvPolynomial.X (Sum.inr j))

/-- Evaluate a substituted polynomial. -/
theorem eval_substitution {I J : Type*} (P : MvPolynomial I ℝ)
    (v : I → MvPolynomial J ℝ) (z : J → ℝ) :
    (aeval v P).eval z = P.eval (fun i => (v i).eval z) := by
  have he : (aeval z : MvPolynomial J ℝ →ₐ[ℝ] ℝ).comp (aeval v) =
      aeval (fun i => (v i).eval z) := by
    ext i
    simp [aeval_eq_eval]
  exact DFunLike.congr_fun he P

variable [Fintype X] [Fintype Y]

theorem leadingSubst_eval (e : Sph n) (parent : X → Y) (p : Coords X Y n)
    (i : JointLabel X Y n) :
    (leadingSubst e parent i).eval (Sum.elim p.2 p.1) = leadingRead e parent p i := by
  cases i with
  | inl j =>
    have hx : siteCoords (Sum.elim p.2 p.1) (Sum.inl j.1) = siteVector j.1 p.2 := by
      ext k
      rw [siteVector_apply]
      rfl
    have hy : siteCoords (Sum.elim p.2 p.1) (Sum.inr (parent j.1)) =
        siteVector (parent j.1) p.1 := by
      ext k
      rw [siteVector_apply]
      rfl
    simp only [leadingSubst, eval_add, linearCoord_eval, hx, hy, leadingRead, Sum.elim_inl]
    exact add_comm _ _
  | inr j => simp [leadingSubst, leadingRead]

omit [Fintype X] [Fintype Y] in
theorem anchorSubst_eval (p : Coords X Y n) (i : JointLabel X Y n) :
    (anchorSubst i).eval (Sum.elim p.2 p.1) = Sum.elim (0 : X × Fin n → ℝ) p.1 i := by
  cases i <;> simp [anchorSubst]

/-- The final polynomials are evaluated in the common parent coordinates and
anchored at zero input. -/
@[expose] def centeredPoly (e : Sph n) (parent : X → Y)
    (P : MvPolynomial (JointLabel X Y n) ℝ) : MvPolynomial (JointLabel X Y n) ℝ :=
  let Q := aeval (leadingSubst e parent) P
  Q - aeval anchorSubst Q

theorem centeredPoly_eval (e : Sph n) (parent : X → Y)
    (P : MvPolynomial (JointLabel X Y n) ℝ) (p : Coords X Y n) :
    (centeredPoly e parent P).eval (Sum.elim p.2 p.1) =
      P.eval (leadingRead e parent p) - P.eval (leadingRead e parent (p.1, 0)) := by
  simp only [centeredPoly, eval_sub, eval_substitution, leadingSubst_eval, anchorSubst_eval]
  rw [show (fun i => (leadingSubst e parent i).eval
      (Sum.elim (0 : X × Fin n → ℝ) p.1)) = leadingRead e parent (p.1, 0) by
    funext i
    exact leadingSubst_eval e parent (p.1, 0) i]

omit [Fintype X] [Fintype Y] in
theorem centeredPoly_degree (e : Sph n) (parent : X → Y)
    (P : MvPolynomial (JointLabel X Y n) ℝ) :
    (centeredPoly e parent P).totalDegree ≤ P.totalDegree := by
  have h (i : JointLabel X Y n) : (leadingSubst e parent i).totalDegree ≤ 1 := by
    cases i with
    | inl j => exact (totalDegree_add _ _).trans (max_le
        (linearCoord_degree _ _ _) (linearCoord_degree _ _ _))
    | inr j => simp [leadingSubst]
  have h' (i : JointLabel X Y n) : (anchorSubst i).totalDegree ≤ 1 := by
    cases i <;> simp [anchorSubst]
  have hQ := degree_aeval (leadingSubst e parent) P 1 h
  have hR := degree_aeval anchorSubst (aeval (leadingSubst e parent) P) 1 h'
  simp only [mul_one] at hQ hR
  exact (totalDegree_sub _ _).trans (max_le hQ (hR.trans hQ))

/-- Substitution of the linear common coordinates preserves exponential
coefficient sums, up to a degree-dependent constant. -/
theorem centeredPoly_norm (e : Sph n) (parent : X → Y)
    (P : MvPolynomial (JointLabel X Y n) ℝ) (d : ℕ) (hd : P.totalDegree ≤ d)
    (w : X ⊕ Y → ℝ) (hw : ∀ s, 0 ≤ w s) (T : ℝ) (hT : 1 ≤ T)
    (hp : ∀ x, w (Sum.inr (parent x)) ≤ T * w (Sum.inl x)) :
    liftPolyNorm (w ∘ labelSite) (centeredPoly e parent P) ≤
      2 * (((n : ℝ) + 1) * (1 + T)) ^ d * liftPolyNorm (w ∘ labelSite) P := by
  let W := w ∘ labelSite (n := n)
  let N := ((n : ℝ) + 1) * (1 + T)
  have hW (i : JointLabel X Y n) : 0 ≤ W i := hw _
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  have hsub (i : JointLabel X Y n) : liftPolyNorm W (leadingSubst e parent i) ≤ N * W i := by
    cases i with
    | inl j =>
      refine (LiftFlat.polyNorm_add W hW _ _).trans ((add_le_add
        (linearCoord_norm _ (projection_norm e) w hw _ _)
        (linearCoord_norm _ (projection_norm e) w hw _ _)).trans ?_)
      have h := hp j.1
      change (n : ℝ) * w (Sum.inl j.1) + n * w (Sum.inr (parent j.1)) ≤
        N * w (Sum.inl j.1)
      calc
        _ ≤ (n : ℝ) * w (Sum.inl j.1) + n * (T * w (Sum.inl j.1)) := by gcongr
        _ = n * (1 + T) * w (Sum.inl j.1) := by ring
        _ ≤ _ := by
          dsimp [N]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (by linarith)) (hw _)
    | inr j => rw [leadingSubst, LiftFlat.polyNorm_X]; exact le_mul_of_one_le_left (hW _) hN
  let Q := aeval (leadingSubst e parent) P
  have hQ : liftPolyNorm W Q ≤ N ^ d * liftPolyNorm W P :=
    (polyNorm_aeval W hW _ P).trans
      ((LiftFlat.polyNorm_mono (fun i => LiftFlat.polyNorm_nonneg _ hW _) hsub P).trans
        (polyNorm_scaleWeight W hW N hN P d hd))
  have hanchor (i : JointLabel X Y n) : liftPolyNorm W (anchorSubst i) ≤ W i := by
    cases i with
    | inl j => simpa [anchorSubst, liftPolyNorm] using hW (Sum.inl j)
    | inr j =>
      change liftPolyNorm W (MvPolynomial.X (Sum.inr j)) ≤ _
      rw [LiftFlat.polyNorm_X]
  have hR : liftPolyNorm W (aeval anchorSubst Q) ≤ liftPolyNorm W Q :=
    (polyNorm_aeval W hW _ Q).trans
      (LiftFlat.polyNorm_mono (fun _ => LiftFlat.polyNorm_nonneg _ hW _) hanchor Q)
  refine (LiftFlat.polyNorm_sub W hW Q _).trans ((add_le_add hQ (hR.trans hQ)).trans_eq ?_)
  ring

end
end SigmaModel.LiftSource


