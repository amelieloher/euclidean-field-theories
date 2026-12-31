module

public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Taylor
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Expansion

/-!
# Polynomial continuity bounds for the observables in (2.4)
-/

namespace KPZ.Foundations.ItoMean

variable {m : ℕ} {ψ : (Fin m → ℝ) → ℝ} {C : ℝ} {N : ℕ}
local notation "V" => Fin m → ℝ

/-- The test satisfies the polynomially weighted Lipschitz bound
`|ψ(y) - ψ(x)| ≤ C (1 + ‖x‖ + ‖y‖)^{N+1} ‖y - x‖`. -/
public theorem test_lipschitz (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    (hgr : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N)
    (x y : V) :
    ‖ψ y - ψ x‖ ≤ C * (1 + ‖x‖ + ‖y‖) ^ (N + 1) * ‖y - x‖ := by
  let L := iteratedFDeriv ℝ 0 ψ y - iteratedFDeriv ℝ 0 ψ x
  have he := L.le_opNorm (fun i => Fin.elim0 i)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at he
  have hl : L (fun i => Fin.elim0 i) = ψ y - ψ x := by
    simp [L, iteratedFDeriv_zero_apply]
  rw [hl] at he
  refine he.trans ((derivative_diff_bound hψ hC (j := 0) (by decide)
    (hgr 1 (by decide)) x y).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : 1 ≤ 1 + ‖x‖ + ‖y‖ := by linarith [norm_nonneg x, norm_nonneg y]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.le_succ N)) hC

/-- The Itô generator evaluated at the state and drift is a continuous
observable with a polynomially weighted Lipschitz bound. -/
public theorem generator_lipschitz (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    (hgr : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N)
    (S : Fin m → Fin m → ℝ) :
    let A (z : V × V) := fderiv ℝ ψ z.1 z.2 + (∑ i, ∑ j, S i j *
      iteratedFDeriv ℝ 2 ψ z.1 ![Pi.single i 1, Pi.single j 1]) / 2
    Continuous A ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x y,
      ‖A y - A x‖ ≤ K * (1 + ‖x‖ + ‖y‖) ^ (N + 1) * ‖y - x‖ := by
  classical
  let L (z : V × V) := fderiv ℝ ψ z.1 z.2
  let H (z : V) (i j : Fin m) :=
    iteratedFDeriv ℝ 2 ψ z ![Pi.single i 1, Pi.single j 1]
  let Q (z : V × V) := ∑ i, ∑ j, S i j * H z.1 i j
  change Continuous (fun z => L z + Q z / 2) ∧ _
  have hL : Continuous L := ((hψ.continuous_fderiv (by decide)).comp continuous_fst).clm_apply
    continuous_snd
  have hH (i j : Fin m) : Continuous (fun z : V × V => H z.1 i j) := by
    simpa only [H, Function.comp_def] using (continuous_hessian hψ).comp
      (continuous_fst.prodMk (continuous_const (y := ((Pi.single i 1 : V),
        (Pi.single j 1 : V)))) : Continuous (fun z : V × V =>
          (z.1, (Pi.single i 1 : V), (Pi.single j 1 : V))))
  have hQ : Continuous Q := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (hH i j)
  refine ⟨hL.add (hQ.div_const 2), 2 * C + (∑ i, ∑ j, ‖S i j‖) * C, by positivity, ?_⟩
  intro x y
  let W := 1 + ‖x‖ + ‖y‖
  let b := W ^ (N + 1) * ‖y - x‖
  have hW : 1 ≤ W := by dsimp [W]; linarith [norm_nonneg x, norm_nonneg y]
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hy : ‖y.2‖ ≤ W := by
    dsimp [W]
    linarith [norm_snd_le y, norm_nonneg x]
  have hx : 1 + ‖x.1‖ ≤ W := by
    dsimp [W]
    linarith [norm_fst_le x, norm_nonneg y]
  have hxy : 1 + ‖x.1‖ + ‖y.1‖ ≤ W := by
    dsimp [W]
    linarith [norm_fst_le x, norm_fst_le y]
  have hdiff (j : ℕ) (hj : j + 1 ≤ 3) :
      ‖iteratedFDeriv ℝ j ψ y.1 - iteratedFDeriv ℝ j ψ x.1‖ ≤
        C * W ^ N * ‖y - x‖ := by
    refine (derivative_diff_bound hψ hC hj (hgr _ hj) _ _).trans ?_
    have hfst : ‖y.1 - x.1‖ ≤ ‖y - x‖ := norm_fst_le (y - x)
    gcongr
  have hlin : ‖L y - L x‖ ≤ 2 * C * b := by
    let B := iteratedFDeriv ℝ 1 ψ y.1 - iteratedFDeriv ℝ 1 ψ x.1
    have e₁ := B.le_opNorm (fun _ => y.2)
    simp only [sub_apply, iteratedFDeriv_one_apply,
      Fin.prod_univ_one, B] at e₁
    have e₂ := (fderiv ℝ ψ x.1).le_opNorm (y.2 - x.2)
    rw [map_sub] at e₂
    have h₁ : ‖fderiv ℝ ψ y.1 y.2 - fderiv ℝ ψ x.1 y.2‖ ≤ C * b := by
      refine e₁.trans ?_
      calc
        _ ≤ C * W ^ N * ‖y - x‖ * W := by
          exact mul_le_mul (hdiff 1 (by decide)) hy (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [b]; rw [pow_succ]; ring
    have h₂ : ‖fderiv ℝ ψ x.1 y.2 - fderiv ℝ ψ x.1 x.2‖ ≤ C * b := by
      refine e₂.trans ?_
      have hl : ‖fderiv ℝ ψ x.1‖ ≤ C * W ^ N := by
        rw [← norm_iteratedFDeriv_one]
        exact (hgr 1 (by decide) _).trans (by gcongr)
      have hs : ‖y.2 - x.2‖ ≤ ‖y - x‖ := norm_snd_le (y - x)
      calc
        _ ≤ C * W ^ N * ‖y - x‖ := by gcongr
        _ ≤ _ := by dsimp only [b]; rw [← mul_assoc]; gcongr; omega
    dsimp [L]
    rw [← sub_add_sub_cancel (fderiv ℝ ψ y.1 y.2) (fderiv ℝ ψ x.1 y.2)
      (fderiv ℝ ψ x.1 x.2)]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hquad (i j : Fin m) : ‖H y.1 i j - H x.1 i j‖ ≤ C * b := by
    have he := (iteratedFDeriv ℝ 2 ψ y.1 - iteratedFDeriv ℝ 2 ψ x.1).le_opNorm
      ![Pi.single i 1, Pi.single j 1]
    simp only [sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.norm_single, norm_one, mul_one] at he
    exact he.trans ((hdiff 2 (by decide)).trans (by
      dsimp only [b]; rw [← mul_assoc]; gcongr; omega))
  have hQ' : ‖Q y - Q x‖ ≤ (∑ i, ∑ j, ‖S i j‖) * C * b := by
    dsimp only [Q]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [mul_assoc, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    gcongr
    exact hquad i j
  rw [show L y + Q y / 2 - (L x + Q x / 2) = (L y - L x) + (Q y - Q x) / 2 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, show ‖(2 : ℝ)‖ = 2 by norm_num]
  have hnon := norm_nonneg (Q y - Q x)
  rw [mul_assoc]
  change _ ≤ (2 * C + (∑ i, ∑ j, ‖S i j‖) * C) * b
  linarith only [hlin, hQ', hnon]

end KPZ.Foundations.ItoMean
