module

public import SigmaModel.Proofs.Stiff.LocalMinimum.ForceDifference

/-!
# Weighted estimate from stationarity
ConditionalLocalMinimum, P2:L3122–3125. The first derivative of the cutoff multiplies
the remainder force, which has a small weighted Lipschitz constant.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactMinimumComparison Filter Set ContinuousLinearMap

noncomputable section

variable {g : Grid} {n : ℕ} {T : Config g.X n}

theorem weighted_stationarity (z u : TangentCoords T)
    (Q R : TangentCoords T → ℝ) (L : TangentCoords T →L[ℝ] TangentCoords T)
    (w F : g.X → ℝ) (K : g.X → g.X → ℝ) {a A B : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hsmall : A*B ≤ a/2)
    (hw : ∀ x, 0 < w x) (hu : ∀ x, ‖u x‖ ≤ ‖z x‖)
    (hL : ∀ v x, ‖L v x‖ ≤ A*‖v x‖)
    (hF : ∀ x, 0 ≤ F x) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y * (w x / w y) ≤ B)
    (hcol : ∀ y, ∑ x, K x y * (w x / w y) ≤ B)
    (hforce : ∀ x (v : Bg.SpinTangent (T x)),
      |fderiv ℝ R u (Pi.single x v)| ≤ (F x + ∑ y, K x y * ‖u y‖) * ‖v‖)
    (hquad : a * ∑ x, (w x * ‖z x‖)^2 ≤
      fderiv ℝ Q z (fun x => w x^2 • z x))
    (hstat : ∀ v : TangentCoords T, fderiv ℝ Q z v = -fderiv ℝ R u (L v)) :
    ∀ x, w x * ‖z x‖ ≤ 2*A/a * ∑ y, w y * F y := by
  classical
  let v : TangentCoords T := fun x => w x^2 • z x
  let t (x : g.X) := w x * ‖z x‖
  let S := ∑ x, t x ^ 2
  let J := ∑ x, w x * F x
  have hJ : 0 ≤ J := Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (hF x)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htn (x : g.X) : 0 ≤ t x := mul_nonneg (hw x).le (norm_nonneg _)
  have ht (x : g.X) : t x ≤ Real.sqrt S :=
    (Real.le_sqrt (htn x) hS).mpr (Finset.single_le_sum
      (f := fun y => t y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  have hq : a*S ≤ -fderiv ℝ R u (L v) := hquad.trans_eq (hstat v)
  have hv (x : g.X) : ‖v x‖ = w x ^ 2 * ‖z x‖ := by
    simp [v, norm_smul, Real.norm_eq_abs]
  have hbound :
      -fderiv ℝ R u (L v) ≤ A * (Real.sqrt S * J + B*S) := by
    have he : L v = ∑ x, Pi.single x (L v x) := by funext x; simp
    rw [he, map_sum]
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc
      _ ≤ ∑ x, A * (t x * (w x * F x) +
          ∑ y, (K x y * (w x/w y)) * t x * t y) := by
        refine Finset.sum_le_sum fun x _ => (hforce x (L v x)).trans ?_
        have hnon : 0 ≤ F x + ∑ y, K x y * ‖u y‖ :=
          add_nonneg (hF x) (Finset.sum_nonneg fun y _ => mul_nonneg (hK x y) (norm_nonneg _))
        refine (mul_le_mul_of_nonneg_left (hL v x) hnon).trans ?_
        rw [hv]
        calc
          _ ≤ (F x + ∑ y, K x y * ‖z y‖) * (A * (w x^2 * ‖z x‖)) := by
            gcongr with y
            · exact hK x y
            · exact hu y
          _ = _ := by
            rw [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
            congr 1
            · dsimp [t]
              ring
            · refine Finset.sum_congr rfl fun y _ => ?_
              dsimp [t]
              field_simp [(hw y).ne']
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ hA
        refine add_le_add ?_ (sum_pair_le_sq _ B
          (fun x y => mul_nonneg (hK x y) (div_nonneg (hw x).le (hw y).le)) hrow hcol t)
        rw [show J = ∑ y, w y * F y by rfl, Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (ht y) (mul_nonneg (hw y).le (hF y))
  have helim : (a/2)*S ≤ A * (Real.sqrt S * J) := by
    have hs := mul_le_mul_of_nonneg_right hsmall hS
    nlinarith [hq.trans hbound]
  intro x
  refine (ht x).trans ?_
  by_cases h : S = 0
  · rw [h, Real.sqrt_zero]
    exact mul_nonneg (div_nonneg (by positivity) ha.le) hJ
  have hp : 0 < Real.sqrt S := Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm h))
  have hc : (a/2)*Real.sqrt S ≤ A*J := by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    nlinarith [Real.sq_sqrt hS]
  change Real.sqrt S ≤ (2*A/a)*J
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).mpr
  nlinarith

end

end SigmaModel.ConditionalLocalMinimum
