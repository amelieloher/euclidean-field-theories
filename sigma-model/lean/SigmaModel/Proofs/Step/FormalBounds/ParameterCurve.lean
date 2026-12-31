module

public import SigmaModel.Proofs.Step.FormalBounds.CoefficientNorm
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Polynomial dependence on a scalar replacement parameter (L2050–L2056)

Finite interpolation gives a linear change estimate from a uniform norm bound
at finitely many parameters. It also preserves polynomial dependence under
absolutely convergent coefficientwise sums.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open Polynomial

/-- A real-valued curve with an indicated upper bound on its polynomial degree. -/
@[expose] def ParameterCurve (D : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ D ∧ ∀ t, P.eval t = f t

theorem curve_const (a : ℝ) (D : ℕ) : ParameterCurve D (fun _ => a) :=
  ⟨C a, by simp, fun _ => eval_C⟩

theorem curve_id : ParameterCurve 1 id :=
  ⟨X, by simp, fun _ => eval_X⟩

theorem curve_mono {D E : ℕ} {f : ℝ → ℝ} (h : ParameterCurve D f) (hle : D ≤ E) :
    ParameterCurve E f := by
  obtain ⟨P, hp, hP⟩ := h
  exact ⟨P, hp.trans hle, hP⟩

theorem curve_add {D : ℕ} {f g : ℝ → ℝ} (hf : ParameterCurve D f) (hg : ParameterCurve D g) :
    ParameterCurve D (fun t => f t + g t) := by
  obtain ⟨P, hp, hP⟩ := hf
  obtain ⟨Q, hq, hQ⟩ := hg
  exact ⟨P + Q, (natDegree_add_le _ _).trans (max_le hp hq), fun t => by rw [eval_add, hP, hQ]⟩

theorem curve_sub {D : ℕ} {f g : ℝ → ℝ} (hf : ParameterCurve D f) (hg : ParameterCurve D g) :
    ParameterCurve D (fun t => f t - g t) := by
  obtain ⟨P, hp, hP⟩ := hf
  obtain ⟨Q, hq, hQ⟩ := hg
  exact ⟨P - Q, (natDegree_sub_le _ _).trans (max_le hp hq), fun t => by rw [eval_sub, hP, hQ]⟩

theorem curve_neg {D : ℕ} {f : ℝ → ℝ} (hf : ParameterCurve D f) :
    ParameterCurve D (fun t => -f t) := by
  obtain ⟨P, hp, hP⟩ := hf
  exact ⟨-P, by simpa using hp, fun t => by rw [eval_neg, hP]⟩

theorem curve_mul {D E : ℕ} {f g : ℝ → ℝ} (hf : ParameterCurve D f) (hg : ParameterCurve E g) :
    ParameterCurve (D + E) (fun t => f t * g t) := by
  obtain ⟨P, hp, hP⟩ := hf
  obtain ⟨Q, hq, hQ⟩ := hg
  exact ⟨P * Q, natDegree_mul_le.trans (add_le_add hp hq), fun t => by rw [eval_mul, hP, hQ]⟩

theorem curve_sum {ι : Type*} {D : ℕ} {f : ι → ℝ → ℝ} (S : Finset ι)
    (hf : ∀ i ∈ S, ParameterCurve D (f i)) : ParameterCurve D (fun t => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using curve_const 0 D
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact curve_add (hf i (Finset.mem_insert_self _ _)) (ih fun j hj =>
      hf j (Finset.mem_insert_of_mem hj))

private theorem nodes_injective (D : ℕ) :
    Set.InjOn (fun i : ℕ => (i : ℝ)) (Finset.range (D + 1)) :=
  (Nat.cast_injective (R := ℝ)).injOn

theorem curve_interpolation {D : ℕ} {f : ℝ → ℝ} (hf : ParameterCurve D f) (t : ℝ) :
    f t = ∑ i ∈ Finset.range (D + 1), f i *
      (Lagrange.basis (Finset.range (D + 1)) (fun i : ℕ => (i : ℝ)) i).eval t := by
  obtain ⟨P, hp, hP⟩ := hf
  have hd : P.degree < (Finset.range (D + 1)).card := by
    rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have he := Lagrange.eq_interpolate_of_eval_eq (fun i : ℕ => f i) (nodes_injective D) hd
    (fun i _ => hP i)
  rw [← hP t, he, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C]

theorem curve_tsum {ι : Type*} {D : ℕ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ParameterCurve D (f i))
    (hs : ∀ j : ℕ, j ≤ D → Summable (fun i => f i j)) :
    ParameterCurve D (fun t => ∑' i, f i t) := by
  let S := Finset.range (D + 1)
  let P := Lagrange.interpolate S (fun j : ℕ => (j : ℝ)) (fun j => ∑' i, f i j)
  refine ⟨P, ?_, fun t => ?_⟩
  · apply natDegree_le_iff_degree_le.mpr
    exact (Lagrange.degree_interpolate_le _ (nodes_injective D)).trans (by simp)
  · dsimp [P]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C]
    calc
      _ = ∑ j ∈ S, ∑' i, f i j * (Lagrange.basis S (fun j : ℕ => (j : ℝ)) j).eval t := by
        apply Finset.sum_congr rfl
        intro j _
        rw [tsum_mul_right]
      _ = ∑' i, ∑ j ∈ S, f i j * (Lagrange.basis S (fun j : ℕ => (j : ℝ)) j).eval t := by
        rw [Summable.tsum_finsetSum]
        intro j hj
        exact (hs j (by simpa [S] using hj)).mul_right _
      _ = _ := tsum_congr fun i => (curve_interpolation (hf i) t).symm

private theorem polynomial_lip (P : ℝ[X]) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |P.eval t - P.eval 0| ≤ t * ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  by_cases hk' : k = 0
  · subst k
    simp only [pow_zero, mul_one, sub_self, abs_zero]
    positivity
  · rw [zero_pow hk', mul_zero, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg ht _), mul_comm t]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_of_le_one ht ht' (Nat.one_le_iff_ne_zero.mpr hk'))
      (abs_nonneg _)

/-- A uniform linear modulus for interpolation at the integer nodes up to degree D. -/
@[expose] noncomputable def interpolationConstant (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (D + 1),
    ∑ k ∈ Finset.range ((Lagrange.basis (Finset.range (D + 1))
      (fun j : ℕ => (j : ℝ)) j).natDegree + 1),
      |(Lagrange.basis (Finset.range (D + 1)) (fun j : ℕ => (j : ℝ)) j).coeff k|

theorem interpolationConstant_nonneg (D : ℕ) : 0 ≤ interpolationConstant D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

variable {X X' : Type}

/-- A polynomial curve in each coefficient of a series. -/
@[expose] def GramCurve (D : ℕ) (F : ℝ → Gram X X') : Prop :=
  ∀ m, ParameterCurve D (fun t => MvPowerSeries.coeff m (F t))

theorem gramCurve_lip {D : ℕ} {F : ℝ → Gram X X'} (hF : GramCurve D F)
    {ω : Leg X X' → ℝ} (hω : ∀ l, 0 ≤ ω l) {N : ℝ}
    (hN : 0 ≤ N) (h : ∀ j : ℕ, j ≤ D → (F j).NormLe ω N)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (F t - F 0).NormLe ω (t * interpolationConstant D * N) := by
  let S := Finset.range (D + 1)
  let P := fun j => Lagrange.basis S (fun j : ℕ => (j : ℝ)) j
  have he : F t - F 0 = ∑ j ∈ S, ((P j).eval t - (P j).eval 0) • F j := by
    apply MvPowerSeries.ext
    intro m
    rw [map_sub, curve_interpolation (hF m) t, curve_interpolation (hF m) 0,
      ← Finset.sum_sub_distrib, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [MvPowerSeries.coeff_smul]
    dsimp [P, S]
    ring
  rw [he]
  apply normLe_mono (normLe_sum hω S (fun j hj => normLe_smul (h j (by simpa [S] using hj)) _))
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hN
  rw [interpolationConstant, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => polynomial_lip (P j) ht ht'

end SigmaModel.FormalBoundsEstimates
