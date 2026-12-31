module

public import SigmaModel.Proofs.Exp.Integrands.CutoffBase
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
public import SigmaModel.Proofs.Exp.Integrands.SmoothLocal

/-!
# Inherited smooth and polynomial factors for IntegrandBounded (L1467–L1468, L1642–L1656)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

theorem bm_graphMask (E : Finset (EdgeOf G)) :
    BoundedMeasurable (fun q => X.graphMask ⟨B,m,V,q⟩ E) := by
  classical
  change BoundedMeasurable (fun q => if ∀ e ∈ E, ¬ X.Near m 14 (X.T.bondPlace e) then
    ∏ e ∈ E, Bg.descendingCutoff ((X.u / 2)^2) (X.u^2) (‖X.T.diff q e‖^2)
    else if X.T.Short X.u E q then 1 else 0)
  have hp : MeasurableSet {q : Config G n | ∀ e ∈ E, ¬ X.Near m 14 (X.T.bondPlace e)} := by
    exact MeasurableSet.const _
  have hf : BoundedMeasurable (fun q : Config G n => ∏ e ∈ E,
      Bg.descendingCutoff ((X.u / 2)^2) (X.u^2) (‖X.T.diff q e‖^2)) :=
    BoundedMeasurable.finsetProd E fun e _ =>
      ((bounded_diff (n := n) X.T e).norm.pow 2).comp_continuous (cutoff_continuous _ _)
  exact BoundedMeasurable.ite hp hf
    (BoundedMeasurable.ite (short_measurable X.T X.u E) (const 1) (const 0))

theorem graphMask_range (E : Finset (EdgeOf G)) (q : Config G n) :
    0 ≤ X.graphMask ⟨B,m,V,q⟩ E ∧ X.graphMask ⟨B,m,V,q⟩ E ≤ 1 := by
  classical
  unfold StepOn.graphMask
  split
  · exact ⟨Finset.prod_nonneg fun _ _ => (cutoff_range _ _ _).1,
      Finset.prod_le_one₀ (fun _ _ => (cutoff_range _ _ _).1)
        (fun _ _ => (cutoff_range _ _ _).2)⟩
  · split <;> norm_num

theorem graphMask_zero (hu : 0 < X.u) {E : Finset (EdgeOf G)} {q : Config G n}
    (h : ¬ X.T.Short X.u E q) : X.graphMask ⟨B,m,V,q⟩ E = 0 := by
  classical
  unfold StepOn.graphMask
  split
  · unfold Periods.Short at h
    push Not at h
    obtain ⟨e, he, hh⟩ := h
    apply Finset.prod_eq_zero he
    exact cutoff_zero ((sq_lt_sq₀ (by linarith) hu.le).2 (by linarith))
      ((sq_le_sq₀ hu.le (norm_nonneg _)).2 hh.le)
  · simp

private theorem continuous_polyTerm (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) (o : G) :
    Continuous (fun q : Config G n => polyTermOn sym r (toPlane (X.T.lift o)) (X.T.extend q)) := by
  let x := toPlane (X.T.lift o)
  have ht (y : Site 0 0) : Continuous (fun q : Config G n => tangAt (X.T.extend q) x y) := by
    unfold tangAt tang Periods.extend
    let cx := continuous_spin (n := n) (X.T.proj (toLattice x))
    let cy := continuous_spin (n := n) (X.T.proj (toLattice y))
    exact cy.sub ((cx.inner (𝕜 := ℝ) cy).smul cx)
  have hu : Continuous (fun q : Config G n => unitSquare (X.T.extend q) x) := by
    unfold unitSquare
    exact (continuous_finsetSum _ fun i _ =>
      (((ht _).norm.pow 2).add ((ht _).norm.pow 2))).div_const 4
  unfold polyTermOn
  apply Continuous.sub
  · exact (continuous_finsetSum _ fun g _ => continuous_finsetProd _ fun i _ =>
      (ht _).inner (ht _)).div_const _
  · split_ifs
    · exact continuous_const.mul hu
    · exact continuous_const

open Classical in
private theorem bm_polyRoot {σ : ℕ → ℕ → ℝ} {a : ℝ} (ha : CoefBound X.poly σ a)
    (h : ℕ × ℕ) (horder : h ∈ polyOrders) (x : G) (P : Finset G') :
    BoundedMeasurable (fun q => ∑' r : Fin h.2 → Site 0 0 × Site 0 0,
      if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
        X.poly h.1 h.2 r * X.graphMask ⟨B,m,V,q⟩ (X.polyEdges r x) *
          polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend q) else 0) := by
  classical
  let : Countable G := Function.Surjective.countable (f := X.T.proj)
    fun x => ⟨X.T.lift x, X.T.proj_lift x⟩
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  let W (r : Fin h.2 → Site 0 0 × Site 0 0) :=
    |X.poly h.1 h.2 r| * LocSiteSums.displacementFactor r ^ 3
  have hW : Summable W := by
    refine summable_of_sum_le (c := a) (fun r => ?_) fun s => ?_
    · have := LocSiteSums.displacement_one_le r
      positivity
    · refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha h horder).2 s)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (LocSiteSums.displacement_cubed_le r (ha h horder).1.le).trans
      apply le_add_of_nonneg_right
      split <;> positivity
  apply BoundedMeasurable.tsum (D := fun r => 2 * W r) (hD := hW.mul_left 2)
  · intro r
    split
    · exact (measurable_const.mul (bm_graphMask X B m V (X.polyEdges r x)).1).mul
        (continuous_polyTerm X X.sym r x).measurable
    · exact measurable_const
  · intro r q
    split
    · simp only [Real.norm_eq_abs, abs_mul]
      have hmask := graphMask_range X B m V (X.polyEdges r x) q
      rw [abs_of_nonneg hmask.1]
      have hdisp := LocSiteSums.displacement_one_le r
      have hp := LocSiteSums.polyTermOn_bound X.sym r (toPlane (X.T.lift x)) (X.T.extend q)
      dsimp only [W]
      calc
        _ ≤ |X.poly h.1 h.2 r| * 1 * (2 * LocSiteSums.displacementFactor r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmask.2 (abs_nonneg _)) hp
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
        _ ≤ _ := by
          rw [mul_one, mul_left_comm 2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (by simpa only [pow_one] using pow_le_pow_right₀ hdisp (by decide : 1 ≤ 3))
              (by norm_num)) (abs_nonneg _)
    · have := LocSiteSums.displacement_one_le r
      simp only [norm_zero, W]
      positivity

theorem bm_polyExp {σ : ℕ → ℕ → ℝ} {a : ℝ} (ha : CoefBound X.poly σ a) (j : ℕ)
    (o : G') (P : Finset G') :
    BoundedMeasurable (fun q => X.polyExp ⟨B,m,V,q⟩ j o P) := by
  classical
  have hf (h : ℕ × ℕ) (hh : h ∈ polyOrders.filter (·.1 = j)) :
      BoundedMeasurable (fun q => X.b ^ ((h.2 : ℤ) - h.1) * ∑ x ∈ X.sites {o},
        ∑' r : Fin h.2 → Site 0 0 × Site 0 0,
          if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
            X.poly h.1 h.2 r * X.graphMask ⟨B,m,V,q⟩ (X.polyEdges r x) *
              polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend q) else 0) :=
    (const (X.b ^ ((h.2 : ℤ) - h.1))).mul (BoundedMeasurable.finsetSum (X.sites {o})
      fun x _ => bm_polyRoot X B m V ha h (Finset.mem_filter.mp hh).1 x P)
  exact (BoundedMeasurable.finsetSum (polyOrders.filter (·.1 = j)) hf).neg

theorem bm_smoothExp {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hu : 0 < X.u) (o : G') (P : Finset G') :
    BoundedMeasurable (fun q => X.smoothExp ⟨B,m,V,q⟩ o P) := by
  classical
  unfold StepOn.smoothExp
  apply BoundedMeasurable.neg
  refine BoundedMeasurable.finsetSum _ fun x _ =>
    BoundedMeasurable.finsetSum _ fun Q _ => BoundedMeasurable.finsetSum _ fun E _ => ?_
  have he : (fun q => (X.graphMask ⟨B,m,V,q⟩ E : 𝕜) * X.F x Q E q) =
      fun q => (X.graphMask ⟨B,m,V,q⟩ E : 𝕜) *
        (if X.T.Short X.u E q then X.F x Q E q else 0) := by
    funext q
    split_ifs with h
    · rfl
    · simp [graphMask_zero X B m V hu h]
  rw [he]
  exact (bm_graphMask X B m V E).ofReal.mul (bm_smoothTerm X hF hu x Q E)

end SigmaModel.IntegrandBounded


