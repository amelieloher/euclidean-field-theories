module

public import Phi44.Proofs.S7.Entry.Jets
public import Phi44.Proofs.S7.Entry.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entrywise, form and envelope bounds for the diagonal derivatives of the
first energy, as used in lines 914 and 944–946. -/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs.Entry

public theorem firstEnergy_eq_siteEnergy (L : ℕ) [NeZero L] (mass g : ℝ) :
    firstEnergy L mass g = siteEnergy (entryPrecision L) (singleSitePotential mass g) := by
  funext x
  unfold firstEnergy siteEnergy entryPrecision
  ring

public theorem hessian_siteEnergy {L : ℕ} [NeZero L]
    (M : Matrix (TorusSite L) (TorusSite L) ℝ) (hM : Mᵀ = M)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (φ : TorusField L) :
    hessian (siteEnergy M v) φ =
      M + Matrix.diagonal (fun x => iteratedDeriv 2 v (φ x)) := by
  classical
  ext x y
  simp only [hessian, Matrix.of_apply, derivEntry, siteEnergy_second M hv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
    Fin.prod_univ_two, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  have hxy : M y x = M x y := congrFun (congrFun hM x) y
  rw [hxy, add_halves]
  congr 1
  by_cases he : x = y
  · subst y
    simp [Pi.single_apply]
  · have hh (i : TorusSite L) :
        (Pi.single x (1 : ℝ) : TorusField L) i * (Pi.single y (1 : ℝ) : TorusField L) i = 0 := by
      by_cases hi : i = x
      · subst i; simp [he]
      · simp [Pi.single_apply, hi]
    simp [hh, he]

public theorem diagonal_sub_eq {L : ℕ} [NeZero L]
    (M : Matrix (TorusSite L) (TorusSite L) ℝ) (a b : TorusField L) :
    (M + diagonal a) - (M + diagonal b) = diagonal (fun x => a x - b x) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_ne _ h]

private theorem torusDist_self {L : ℕ} (x : TorusSite L) : torusDist x x = 0 := by
  simp [torusDist, cdist]

private theorem env_nonneg {L k : ℕ} [NeZero L] (r : ℝ) (w : TorusField L)
    (hw : ∀ i, 0 ≤ w i) (xs : Fin k → TorusSite L) : 0 ≤ env r w xs :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le

public theorem env_le_growth {L k : ℕ} [NeZero L] (r : ℝ) (w : TorusField L)
    (hw : ∀ i, 0 ≤ w i) (xs : Fin k → TorusSite L) (z : TorusField L) :
    env r w xs ≤ envGrowth r w xs z := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ : 1 ≤ ∑ j, Real.exp (-r * torusDist i j + |z j|) :=
    ((Real.one_le_exp_iff.mpr (abs_nonneg (z i))).trans_eq (by rw [torusDist_self, mul_zero, zero_add])).trans
      (Finset.single_le_sum (f := fun j => Real.exp (-r * torusDist i j + |z j|))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i))
  exact le_mul_of_one_le_right (mul_nonneg (hw i) (Real.exp_pos _).le) h₁

public theorem diagonalJet_bound {L k : ℕ} [NeZero L] (r : ℝ) (w d : TorusField L)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |d i| ≤ C * w i)
    (xs : Fin k → TorusSite L) :
    |∑ i, d i * ∏ j, (Pi.single (xs j) (1 : ℝ) : TorusField L) i| ≤ C * env r w xs := by
  classical
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  unfold env
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ∀ j, xs j = i
  · simp only [hi, Pi.single_eq_same, Finset.prod_const_one, mul_one, torusDist_self,
      Finset.sum_const_zero, mul_zero, Real.exp_zero]
    exact h i
  · obtain ⟨j, hj⟩ := not_forall.mp hi
    have hz : (∏ j, (Pi.single (xs j) (1 : ℝ) : TorusField L) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne (Ne.symm hj) _)
    rw [hz, mul_zero, abs_zero]
    exact mul_nonneg hC (mul_nonneg (hw i) (Real.exp_pos _).le)

public theorem diagonal_entry_bound {L : ℕ} [NeZero L] (r : ℝ) (w d : TorusField L)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |d i| ≤ C * w i) (x y : TorusSite L) :
    |diagonal d x y| ≤ C * env r w ![x, y] := by
  classical
  by_cases he : x = y
  · subst y
    have hx : w x ≤ env r w ![x, x] := by
      have hh := Finset.single_le_sum (f := fun i =>
        w i * Real.exp (-r * ∑ j : Fin 2, torusDist i (![x, x] j)))
          (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ x)
      simpa only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, torusDist_self, add_zero, mul_zero, Real.exp_zero, mul_one] using hh
    rw [diagonal_apply_eq]
    exact (h x).trans (mul_le_mul_of_nonneg_left hx hC)
  · rw [Matrix.diagonal_apply_ne _ he, abs_zero]
    exact mul_nonneg hC (env_nonneg r w hw _)

public theorem diagonal_curvature {L : ℕ} [NeZero L] (r : ℝ) (w d : TorusField L)
    (hw : ∀ i, 0 ≤ w i) {γ δ Λ : ℝ} (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ)
    (hlo : ∀ i, γ * w i ≤ d i) (hhi : ∀ i, |d i| ≤ Λ * w i) :
    CurvatureBounds γ δ Λ r (diagonal d) w := by
  refine ⟨fun f => ?_, diagonal_entry_bound r w d hw hΛ hhi⟩
  have hwlap : f ⬝ᵥ (weightedLaplacian r w *ᵥ f) ≤ 0 := by
    rw [weightedLaplacian_form]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) (sq_nonneg _))
  have hd : γ * (f ⬝ᵥ (diagonal w *ᵥ f)) ≤ f ⬝ᵥ (diagonal d *ᵥ f) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    simp only [Matrix.mulVec_diagonal]
    exact Finset.sum_le_sum fun i _ => by
      have hi := mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg (f i))
      linarith only [hi]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith only [hd, mul_nonpos_of_nonneg_of_nonpos hδ hwlap]

public theorem diagonal_fourth_form {L : ℕ} [NeZero L] (r : ℝ) (w d f : TorusField L)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, d i ≤ C * w i) :
    ∑ i, d i * (∏ _j : Fin 4, f i) ≤
      C * ∑ i, ∑ j, w i * Real.exp (-r * torusDist i j) * f j ^ 4 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (h i) (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hh := Finset.single_le_sum
    (f := fun j => w i * Real.exp (-r * torusDist i j) * f j ^ 4)
    (fun j _ => mul_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) (by positivity))
    (Finset.mem_univ i)
  simpa only [torusDist_self, mul_zero, Real.exp_zero, mul_one] using hh

end Phi44.Proofs.Entry
