module

public import SigmaModel.Defs.Compact.Energy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coercivity of the conditional Hessian (P2:L1046–1051)

Scalar coercivity extends to spin-valued arrays. A symmetric absolute row
bound controls the Hessian error in the quadratic form.
-/

public section

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem spin_quadratic_lower {X : Type*} [Fintype X] {n : ℕ}
    (A : Matrix X X ℝ) {γ : ℝ}
    (h : ∀ f : X → ℝ, γ * ∑ x, f x ^ 2 ≤ quadratic A f)
    (v : X → Amb n) :
    γ * ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ∑ y, A x y * inner ℝ (v x) (v y) := by
  have hnorm (x : X) : ‖v x‖ ^ 2 = ∑ i : Fin n, v x i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs]
  simp only [hnorm, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ x : X, ∑ i : Fin n, v x i ^ 2) = ∑ i, ∑ x, v x i ^ 2 :=
    Finset.sum_comm
  rw [hsum, Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin n, quadratic A (fun x => v x i) :=
      Finset.sum_le_sum fun i _ => h _
    _ = _ := by
      simp only [quadratic, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem symmetric_row_quadratic {X : Type*} [Fintype X] (w : X → X → ℝ)
    {N : ℝ} (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hN : ∀ x, ∑ y, w x y ≤ N) (v : X → ℝ) :
    ∑ x, ∑ y, w x y * (v x * v y) ≤ N * ∑ x, v x ^ 2 := by
  calc
    _ ≤ ∑ x, ∑ y, w x y * ((v x ^ 2 + v y ^ 2) / 2) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v x - v y)]) (hw x y)
    _ = (∑ x, (∑ y, w x y) * v x ^ 2) := by
      have he : (∑ x, ∑ y, w x y * v y ^ 2) = ∑ x, ∑ y, w x y * v x ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]
      calc
        _ = ∑ x, ∑ y, (w x y * v x ^ 2 + w x y * v y ^ 2) / 2 := by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ((∑ x, ∑ y, w x y * v x ^ 2) + ∑ x, ∑ y, w x y * v y ^ 2) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = _ := by rw [he]; simp_rw [← Finset.sum_mul]; ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hN x) (sq_nonneg _)

/-- A critical point is the unique minimum on a convex set if its Hessian is
positive in every nonzero direction throughout the set. -/
theorem strict_min_of_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hs : Convex ℝ s) (f : E → ℝ)
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    (hessian : ∀ z ∈ s, ∀ d : E, d ≠ 0 → 0 < iteratedFDeriv ℝ 2 f z ![d, d])
    (x : E) (hx : x ∈ s) (hcrit : fderiv ℝ f x = 0) :
    ∀ y ∈ s, y ≠ x → f x < f y := by
  intro y hy hne
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let line (t : ℝ) := x + t • d
  have hline (t : ℝ) : HasDerivAt line d t := by
    simpa only [one_smul, id_eq, line] using ((hasDerivAt_id t).smul_const d).const_add x
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : line t ∈ s := by
    have he : line t = (1 - t) • x + t • y := by
      simp only [line, d, smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let g (t : ℝ) := fderiv ℝ f (line t) d
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ line) (g t) t :=
    ((hf _ (hmem t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (hline t)
  have hgder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt g (iteratedFDeriv ℝ 2 f (line t) ![d, d]) t := by
    have hdif := ((hf _ (hmem t ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
    rw [iteratedFDeriv_two_apply]
    exact ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (line t)
      hdif.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgmono : StrictMonoOn g (Set.Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (hgder t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hgder t ht').deriv]
      exact hessian _ (hmem t ht') _ hd
  obtain ⟨t, ht, hmean⟩ := exists_deriv_eq_slope (f ∘ line) (by norm_num : (0 : ℝ) < 1)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  have hgt : 0 < g t := by
    have h := hgmono (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) ⟨ht.1.le, ht.2.le⟩ ht.1
    simpa [g, line, hcrit] using h
  rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv] at hmean
  have h0 : line 0 = x := by simp [line]
  have h1 : line 1 = y := by simp [line, d]
  simp only [Function.comp_apply, h0, h1, sub_zero, div_one] at hmean
  linarith

theorem scalar_quadratic_perturbation {X : Type*} [Fintype X] (A B : Matrix X X ℝ)
    (w : X → X → ℝ) {γ N : ℝ} (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hN : ∀ x, ∑ y, w x y ≤ N)
    (hA : ∀ v : X → ℝ, γ * ∑ x, v x ^ 2 ≤ quadratic A v)
    (hB : ∀ x y, |B x y - A x y| ≤ w x y) (v : X → ℝ) :
    (γ - N) * ∑ x, v x ^ 2 ≤ quadratic B v := by
  have he : quadratic A v - quadratic B v =
      ∑ x, ∑ y, v x * (A x y - B x y) * v y := by
    unfold quadratic
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h : quadratic A v - quadratic B v ≤ N * ∑ x, v x ^ 2 := by
    rw [he]
    calc
      _ ≤ ∑ x, ∑ y, |v x * (A x y - B x y) * v y| :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => le_abs_self _
      _ ≤ ∑ x, ∑ y, w x y * (|v x| * |v y|) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        simp only [abs_mul]
        rw [abs_sub_comm]
        calc
          _ = |B x y - A x y| * (|v x| * |v y|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hB x y) (by positivity)
      _ ≤ N * ∑ x, |v x| ^ 2 := symmetric_row_quadratic w hw hs hN _
      _ = _ := by simp
  linarith [hA v]

theorem scalar_hessian_eval {X : Type*} [Fintype X] [DecidableEq X]
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X → ℝ) ℝ) (v : X → ℝ) :
    H ![v, v] = quadratic (fun x y => H ![Pi.single x 1, Pi.single y 1]) v := by
  classical
  have hv : v = ∑ x, v x • Pi.single x (1 : ℝ) := by
    ext x
    simp [Pi.single_apply]
  calc
    _ = H (fun _ => ∑ x, v x • Pi.single x 1) := by
      rw [← hv]
      congr
      funext i
      fin_cases i <;> rfl
    _ = ∑ f : Fin 2 → X, H (fun i => v (f i) • Pi.single (f i) 1) := H.map_sum _
    _ = quadratic (fun x y => H ![Pi.single x 1, Pi.single y 1]) v := by
      unfold quadratic
      rw [← Fintype.sum_prod_type (fun xy : X × X =>
        v xy.1 * H ![Pi.single xy.1 1, Pi.single xy.2 1] * v xy.2)]
      apply Fintype.sum_equiv (finTwoArrowEquiv X)
      intro f
      rw [ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two]
      have he : (fun i => Pi.single (f i) (1 : ℝ)) =
          ![Pi.single (f 0) 1, Pi.single (f 1) 1] := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      change (v (f 0) * v (f 1)) * H ![Pi.single (f 0) 1, Pi.single (f 1) 1] =
        v (f 0) * H ![Pi.single (f 0) 1, Pi.single (f 1) 1] * v (f 1)
      ring


end

end SigmaModel.CompactMinimumTools

