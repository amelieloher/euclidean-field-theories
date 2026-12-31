module

public import Phi44.Statements.S7.WeightedLaplacianBound
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Convex.Laplacian

/-! Conversion from the variation envelope to a quadratic form (paper lines 1638–1642). -/

public section

open scoped Matrix
open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem weighted_cauchy {X : Type*} [Fintype X] (q g : X → ℝ)
    (hq : ∀ x, 0 ≤ q x) :
    (∑ x, q x * g x) ^ 2 ≤ (∑ x, q x) * ∑ x, q x * g x ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
    (fun x => √(q x)) (fun x => √(q x) * g x)
  simpa only [← mul_assoc, Real.mul_self_sqrt (hq _), mul_pow, Real.sq_sqrt (hq _)] using h

/-- Step 5's estimate with the weighted and unweighted Laplacian energies kept explicit. -/
theorem shift_quadratic_of_envelope (hdeltaw : BoundsAtEveryField.deltaw.Stmt)
    {r : ℝ} (hr : 0 < r) :
    ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w : TorusField N), IsWeight w →
      ∀ (B : ℝ), 0 ≤ B → ∀ A : Matrix (TorusSite N) (TorusSite N) ℝ,
      (∀ x y, |A x y| ≤ B * envGrowth r (fun u => √(w u)) ![x, y] 0) →
      ∀ f : TorusField N,
        f ⬝ᵥ (A *ᵥ f) ≤ K * B * √(∑ x, f x ^ 2) *
          √((∑ x, w x * f x ^ 2) + (f ⬝ᵥ (-laplacian N *ᵥ f))) := by
  obtain ⟨D, hD, hdelta⟩ := hdeltaw r hr
  let M := coerciveExpMass r
  have hM : 0 < M := coerciveExpMass_pos hr
  refine ⟨M ^ 2 * √(M * (2 * (M + D))), by positivity, ?_⟩
  intro N _ w hw B hB A hA f
  let q := fun u x : TorusSite N => Real.exp (-r * torusDist u x)
  let g := fun u => ∑ x, q u x * |f x|
  let s := ∑ x, f x ^ 2
  let t := ∑ x, w x * f x ^ 2
  let l := f ⬝ᵥ (-laplacian N *ᵥ f)
  have hq (u x) : 0 ≤ q u x := Real.exp_nonneg _
  have hm (u) : ∑ x, q u x ≤ M := coercive_sum_exp r hr u
  have hm' (x) : ∑ u, q u x ≤ M := by
    simpa only [q, torusDist_comm] using coercive_sum_exp r hr x
  have ht : 0 ≤ t := sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _)
  have hl : 0 ≤ l := by
    have hh := hdelta N (fun _ => 1) f (fun _ => ⟨zero_le_one, le_rfl⟩)
    rw [weightedLaplacian_form] at hh
    simp only [neg_neg] at hh
    exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ ∑ x, ∑ y,
      (fun _ : TorusSite N => (1 : ℝ)) x * Real.exp (-r * torusDist x y) *
        (f x - f y) ^ 2).trans hh) hD
  have hgs (u) : g u ^ 2 ≤ M * ∑ x, q u x * f x ^ 2 := by
    apply (weighted_cauchy (q u) (fun x => |f x|) (hq u)).trans
    simp only [sq_abs]
    exact mul_le_mul_of_nonneg_right (hm u) (sum_nonneg fun x _ => by positivity)
  have hsum : ∑ u, g u ^ 2 ≤ M ^ 2 * s := by
    calc
      _ ≤ ∑ u, M * ∑ x, q u x * f x ^ 2 := sum_le_sum fun u _ => hgs u
      _ = M * ∑ x, (∑ u, q u x) * f x ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
      _ ≤ M * ∑ x, M * f x ^ 2 := by gcongr with x; exact hm' x
      _ = _ := by rw [← mul_sum, ← mul_assoc, ← sq]
  have hweighted : ∑ u, w u * g u ^ 2 ≤ M * (2 * (M + D)) * (t + l) := by
    have he := hdelta N w f hw
    rw [weightedLaplacian_form] at he
    simp only [neg_neg] at he
    calc
      _ ≤ ∑ u, w u * (M * ∑ x, q u x * f x ^ 2) :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hgs u) (hw u).1
      _ = M * ∑ u, ∑ x, w u * q u x * f x ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro u _
        rw [mul_left_comm]
        simp only [mul_sum]
        exact sum_congr rfl (fun x _ => by ring)
      _ ≤ M * ∑ u, ∑ x, w u * q u x * (2 * f u ^ 2 + 2 * (f u - f x) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hM.le
        exact sum_le_sum fun u _ => sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (2 * f u - f x)])
            (mul_nonneg (hw u).1 (hq u x))
      _ = M * (2 * (∑ u, w u * f u ^ 2 * ∑ x, q u x) +
          2 * ∑ u, ∑ x, w u * q u x * (f u - f x) ^ 2) := by
        congr 1
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        · apply sum_congr rfl
          intro u _
          exact sum_congr rfl (fun x _ => by ring)
        · exact sum_congr rfl (fun u _ => sum_congr rfl (fun x _ => by ring))
      _ ≤ M * (2 * (M * t) + 2 * (D * l)) := by
        have hwt : (∑ u, w u * f u ^ 2 * ∑ x, q u x) ≤ M * t := by
          rw [mul_sum]
          exact sum_le_sum fun u _ => (mul_le_mul_of_nonneg_left (hm u)
            (mul_nonneg (hw u).1 (sq_nonneg _))).trans_eq (mul_comm _ _)
        exact mul_le_mul_of_nonneg_left (add_le_add (by gcongr) (by gcongr)) hM.le
      _ ≤ _ := by
        rw [mul_assoc M]
        apply mul_le_mul_of_nonneg_left _ hM.le
        nlinarith only [mul_nonneg hD.le ht, mul_nonneg hM.le hl]
  have hentries (x y) : |A x y| ≤ B * (M * ∑ u, √(w u) * q u x * q u y) := by
    apply (hA x y).trans
    apply mul_le_mul_of_nonneg_left _ hB
    unfold envGrowth
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, abs_zero,
      add_zero, mul_add, Real.exp_add]
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    change (√(w u) * (q u x * q u y)) * ∑ x, q u x ≤ M * (√(w u) * q u x * q u y)
    calc
      _ ≤ (√(w u) * (q u x * q u y)) * M := mul_le_mul_of_nonneg_left (hm u) (by positivity)
      _ = _ := by ring
  have hmain : f ⬝ᵥ (A *ᵥ f) ≤ B * M * ∑ u, √(w u) * g u ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    calc
      _ ≤ ∑ x, ∑ y, |f x| * (B * (M * ∑ u, √(w u) * q u x * q u y)) * |f y| := by
        apply sum_le_sum
        intro x _
        exact sum_le_sum fun y _ => calc
          f x * (A x y * f y) ≤ |f x * (A x y * f y)| := le_abs_self _
          _ = |f x| * |A x y| * |f y| := by rw [abs_mul, abs_mul, mul_assoc]
          _ ≤ _ := by gcongr; exact hentries x y
      _ = _ := by
        unfold g
        simp only [mul_sum, sum_mul, pow_two]
        calc
          _ = ∑ x, ∑ u, ∑ y, |f x| * (B * (M * (√(w u) * q u x * q u y))) * |f y| := by
            exact sum_congr rfl fun x _ => sum_comm
          _ = _ := by
            rw [sum_comm]
            apply sum_congr rfl
            intro u _
            exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (TorusSite N))
    g (fun u => √(w u) * g u)
  simp only [mul_pow, Real.sq_sqrt (hw _).1] at hcs
  have hcs' : ∑ u, √(w u) * g u ^ 2 ≤ √(M ^ 2 * s) * √(M * (2 * (M + D)) * (t + l)) := by
    have heq : (∑ u, √(w u) * g u ^ 2) = ∑ u, g u * (√(w u) * g u) :=
      sum_congr rfl fun u _ => by ring
    rw [heq]
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hsum) (Real.sqrt_le_sqrt hweighted)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply hmain.trans
  calc
    _ ≤ B * M * (√(M ^ 2 * s) * √(M * (2 * (M + D)) * (t + l))) :=
      mul_le_mul_of_nonneg_left hcs' (mul_nonneg hB hM.le)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le, Real.sqrt_mul (by positivity : 0 ≤ M * (2 * (M + D)))]
      ring

/-- The sum of the weight and Laplacian energies is controlled by the shifted Hessian. -/
theorem shift_energy_le {r γ δ Λ c C a t : ℝ} (hdeltaw : BoundsAtEveryField.deltaw.Stmt)
    (hr : 0 < r) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hc : 0 < c) (ht : 0 ≤ t) :
    ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w : TorusField N), IsWeight w →
      ∀ A A₀ : Matrix (TorusSite N) (TorusSite N) ℝ,
      CurvatureBounds γ δ Λ r (A - A₀) w →
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
        (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) A →
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
        (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) A₀ →
      FormLE 0 (A + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) ∧
      ∀ f : TorusField N,
        (∑ x, w x * f x ^ 2) + (f ⬝ᵥ (-laplacian N *ᵥ f)) ≤
          K * (f ⬝ᵥ ((A + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f)) := by
  obtain ⟨D, hD, hdelta⟩ := hdeltaw r hr
  let K := γ⁻¹ + (1 + γ⁻¹ * (δ * D)) * c⁻¹
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro N _ w hw A A₀ hcurv hA hA₀
  have hle (f : TorusField N) :
      c * (f ⬝ᵥ (-laplacian N *ᵥ f)) ≤
        f ⬝ᵥ ((A + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f) := by
    have h := hA f
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h ⊢
    have hdot : 0 ≤ f ⬝ᵥ f := by
      unfold dotProduct
      exact sum_nonneg fun x _ => mul_self_nonneg (f x)
    linarith only [h, mul_nonneg hc.le (mul_nonneg ht hdot)]
  have hl (f : TorusField N) : 0 ≤ f ⬝ᵥ (-laplacian N *ᵥ f) := by
    rw [convex_laplacian_energy]
    positivity
  refine ⟨fun f => ?_, fun f => ?_⟩
  · simpa only [Matrix.zero_mulVec, dotProduct_zero] using
      (mul_nonneg hc.le (hl f)).trans (hle f)
  let L := f ⬝ᵥ (-laplacian N *ᵥ f)
  let R := f ⬝ᵥ ((A + (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f)
  let U := ∑ x, w x * f x ^ 2
  have hL : L ≤ c⁻¹ * R := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using
      mul_le_mul_of_nonneg_left (hle f) (inv_nonneg.mpr hc.le)
  have hdiag : f ⬝ᵥ (Matrix.diagonal w *ᵥ f) = U := by
    simp only [dotProduct, Matrix.mulVec_diagonal, U]
    exact sum_congr rfl fun _ _ => by ring
  have hweighted := mul_le_mul_of_nonneg_left (hdelta N w f hw) hδ
  rw [mul_neg, ← mul_assoc] at hweighted
  have hbase := hA₀ f
  have hcurv' := hcurv.1 f
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdiag] at hbase hcurv'
  have hR : R = f ⬝ᵥ (A *ᵥ f) + (C * a) * (f ⬝ᵥ f) := by
    simp only [R, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hdot : 0 ≤ f ⬝ᵥ f := sum_nonneg fun x _ => mul_self_nonneg (f x)
  have hU : γ * U ≤ R + δ * D * L := by
    have hp : 0 ≤ c * L := mul_nonneg hc.le (hl f)
    linarith only [hcurv', hbase, hweighted, hR, hp, mul_nonneg hc.le (mul_nonneg ht hdot)]
  have hU' := mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hγ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hU'
  change U + L ≤ K * R
  calc
    _ ≤ γ⁻¹ * R + (1 + γ⁻¹ * (δ * D)) * L := by linarith only [hU']
    _ ≤ γ⁻¹ * R + (1 + γ⁻¹ * (δ * D)) * (c⁻¹ * R) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hL (by positivity))
    _ = _ := by unfold K; ring

end Phi44.Proofs
