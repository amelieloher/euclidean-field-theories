module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameter calculus at mixture endpoints

The affine paths in paper lines 1425–1435 and 1453–1458 are mixtures
on closed intervals. Uniform convexity persists on a neighbourhood
of each endpoint because the perturbing factor has bounded Hessian.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem ordFive_iterated_two_eq {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    (x u v : X → ℝ) :
    iteratedFDeriv ℝ 2 W x ![u, v] =
      fderiv ℝ (fun y => fderiv ℝ W y v) x u := by
  have hd := hW.differentiable_iteratedFDeriv (m := 1) (by simp)
  rw [(hd x).iteratedFDeriv_succ_apply_left' (m := ![u, v])]
  simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, iteratedFDeriv_one_apply]

private theorem ordFive_hessian_form {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    (x u : X → ℝ) :
    iteratedFDeriv ℝ 2 W x (fun _ => u) =
      ∑ i, ∑ j, u i * sitePartial i (sitePartial j W) x * u j := by
  calc
    _ = iteratedFDeriv ℝ 2 W x ![u, u] := by
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := by
      let A := iteratedFDeriv ℝ 2 W x
      have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' u
      rw [hu]
      conv_rhs => rw [← hu]
      change A (![(∑ i, u i • Pi.single i 1), (∑ i, u i • Pi.single i 1)]) = _
      have hA (v w : X → ℝ) : A ![v, w] = fderiv ℝ (fun y => fderiv ℝ W y w) x v :=
        ordFive_iterated_two_eq hW x v w
      let e : (Fin 2 → X) ≃ X × X := piFinTwoEquiv (fun _ => X)
      have hys : ![(∑ i, u i • Pi.single i (1 : ℝ)), (∑ i, u i • Pi.single i (1 : ℝ))] =
          fun _ : Fin 2 => ∑ i, u i • Pi.single i (1 : ℝ) := by
        funext i
        fin_cases i <;> rfl
      rw [hys]
      change A.toMultilinearMap (fun _ => ∑ i, u i • Pi.single i 1) = _
      rw [MultilinearMap.map_sum, ← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change A (fun k => u (e.symm (i, j) k) • Pi.single (e.symm (i, j) k) 1) = _
      rw [A.map_smul_univ, Fin.prod_univ_two]
      have hpair : e.symm (i, j) = ![i, j] := by
        funext k
        fin_cases k <;> rfl
      have hv : (fun k : Fin 2 => Pi.single (![i, j] k) (1 : ℝ)) =
          ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)] := by
        funext k
        fin_cases k <;> rfl
      rw [hpair, hv, hA]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      unfold sitePartial
      ring

omit [DecidableEq X] in
private theorem ordFive_norm_sq_le (u : X → ℝ) : ‖u‖ ^ 2 ≤ ∑ i, u i ^ 2 := by
  have hsum : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖u‖ ≤ √(∑ i, u i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hi : u i ^ 2 ≤ ∑ j, u j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
  simpa only [Real.sq_sqrt hsum] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- Bounded Hessians let the parameter differentiation rule apply at a
parameter where a closed interpolation interval meets its endpoint. -/
public theorem ordFive_hessian_near {W G : (X → ℝ) → ℝ} {c t : ℝ}
    (hW : ContDiff ℝ ∞ W) (hG : HasBoundedHigherDerivs G) (hc : 0 < c)
    (ht : HessianGE c (fun x => W x + t * G x)) :
    ∀ᶠ s in nhds t, HessianGE (c / 2) (fun x => W x + s * G x) := by
  obtain ⟨B, hB⟩ := hG.bounded 2 le_rfl
  let K := max 1 B
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left 1 B)
  filter_upwards [Metric.ball_mem_nhds t (show 0 < c / (2 * K) from by positivity)] with s hs
  have hs' : |s - t| * K ≤ c / 2 := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact (lt_div_iff₀ hK).mp (by rwa [div_div] : |s - t| < c / 2 / K) |>.le
  intro x u
  let v : Fin 2 → X → ℝ := fun _ => u
  have hH (r : ℝ) : ContDiff ℝ ∞ (fun x => W x + r * G x) :=
    hW.add (contDiff_const.mul hG.contDiff)
  have he (r : ℝ) :
      iteratedFDeriv ℝ 2 (fun x => W x + r * G x) x v =
        iteratedFDeriv ℝ 2 W x v + r * iteratedFDeriv ℝ 2 G x v := by
    have hw := (hW.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := x)
    have hg := (hG.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := x)
    rw [show (fun x => W x + r * G x) = (fun x => W x + r • G x) from rfl,
      fun_iteratedFDeriv_add_apply hw (hg.const_smul r),
      iteratedFDeriv_const_smul_apply' hg, add_apply, smul_apply, smul_eq_mul]
  have hD : |iteratedFDeriv ℝ 2 G x v| ≤ K * ∑ i, u i ^ 2 := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 G x‖ * ‖u‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, v, Fin.prod_univ_two, pow_two] using
          (iteratedFDeriv ℝ 2 G x).le_opNorm v
      _ ≤ K * ∑ i, u i ^ 2 := mul_le_mul ((hB x).trans (le_max_right 1 B)) (ordFive_norm_sq_le u)
        (sq_nonneg _) hK.le
  have hl := ht x u
  rw [← ordFive_hessian_form (hH t)] at hl
  rw [← ordFive_hessian_form (hH s)]
  change c * (∑ i, u i ^ 2) ≤ iteratedFDeriv ℝ 2 (fun x => W x + t * G x) x v at hl
  change c / 2 * (∑ i, u i ^ 2) ≤ iteratedFDeriv ℝ 2 (fun x => W x + s * G x) x v
  rw [he] at hl ⊢
  have hdiff : |(s - t) * iteratedFDeriv ℝ 2 G x v| ≤ (c / 2) * ∑ i, u i ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hD (abs_nonneg _)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs' (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [hl, (abs_le.mp hdiff).1]

/-- The parameter derivative, with the neighbourhood supplied by uniform
convexity at the parameter and bounded Hessian of the perturbation. -/
public theorem ordFive_cumulant_parameter (hparam : JointCumulant.DerivParameter.Stmt)
    {W G : (X → ℝ) → ℝ} {c t : ℝ}
    (hW : ContDiff ℝ ∞ W) (hG : HasBoundedHigherDerivs G) (hGexp : HasExpGrowth G)
    (hc : 0 < c) (ht : HessianGE c (fun x => W x + t * G x)) {l : ℕ} (hl : 1 ≤ l)
    (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ j, HasExpGrowth (F j)) :
    HasDerivAt (fun s => jointCumulant (gibbsLaw fun x => W x + s * G x) F)
      (-jointCumulant (gibbsLaw fun x => W x + t * G x) (Fin.cons G F)) t := by
  exact (hparam X W G (c / 2) t (half_pos hc) (hW.of_le (by simp))
    (hG.contDiff.of_le (by simp)) hGexp (ordFive_hessian_near hW hG hc ht) l hl F hF).2.2

end Phi44.Proofs
