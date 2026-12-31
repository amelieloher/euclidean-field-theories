module

public import SigmaModel.Defs.Obs.Edges
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-! Gram identities on finitely supported fields for `PrecisionBounds` (L1239–L1242). -/

public section

namespace SigmaModel.ObsEnergy

/-- The Gram kernel of one family of rows. -/
noncomputable abbrev gramOf {R X : Type} (D : R → X → ℝ) : X → X → ℝ := kerMul (kerT D) D

/-- For nonzero kernel products, some term in the sum is nonzero. -/
theorem kerMul_ne_zero {X Y Z : Type} {K : X → Y → ℝ} {J : Y → Z → ℝ} {x : X} {z : Z}
    (h : kerMul K J x z ≠ 0) : ∃ y, K x y ≠ 0 ∧ J y z ≠ 0 := by
  by_contra! hn
  exact h ((tsum_congr fun y => by
    by_cases hy : K x y = 0
    · rw [hy, zero_mul]
    · rw [hn y hy, mul_zero]).trans tsum_zero)

/-- A Gram kernel is symmetric. -/
theorem gram_symm {R X : Type} (D : R → X → ℝ) (x y : X) :
    gramOf D x y = gramOf D y x :=
  tsum_congr fun _ => mul_comm _ _

/-- Absolute summability permits splitting the two types of edge rows of the step. -/
theorem gram_split {G G' : Type} [AddCommGroup G] (O : StepOps G G')
    (s : Fin 2 → G) (c₀ : ℝ)
    (h₀ : ∀ x y, Summable fun e => (√c₀ * gradKer s e x) * (√c₀ * gradKer s e y))
    (h₁ : ∀ x y, Summable fun e =>
      kerMul O.root (gradKer s) e x * kerMul O.root (gradKer s) e y) :
    O.gram s c₀ = fun x y =>
      (gramOf (fun e z => √c₀ * gradKer s e z) x y +
        gramOf (kerMul O.root (gradKer s)) x y) + gramOf O.avg x y := by
  funext x y
  let F (p : RowOf G) := rowKer s c₀ O.root p x * rowKer s c₀ O.root p y
  have hF : Summable F := by
    have hn : Summable (fun p => ‖F p‖) := by
      apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      refine ⟨fun i => ?_, Summable.of_finite⟩
      fin_cases i
      · simpa [F, rowKer] using (h₀ x y).norm
      · simpa [F, rowKer] using (h₁ x y).norm
    exact hn.of_norm
  change (∑' p, F p) + _ = _
  rw [hF.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  simp [F, rowKer]
  rfl

private theorem sum_summable {X R : Type} (S : Finset X) (b : X → R → ℝ)
    (h : ∀ x ∈ S, Summable (b x)) : Summable fun r => ∑ x ∈ S, b x r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- The Gram quadratic form on a finite set equals the sum of the squared row actions. -/
theorem gram_quadratic {X R : Type} (D : R → X → ℝ)
    (hD : ∀ x y, Summable fun r => D r x * D r y) (S : Finset X) (f : X → ℝ) :
    let q := fun r => ∑ x ∈ S, D r x * f x
    (Summable fun r => q r ^ 2) ∧
      (∑ x ∈ S, ∑ y ∈ S, f x * gramOf D x y * f y) = ∑' r, q r ^ 2 := by
  intro q
  let b (x y : X) (r : R) := f x * (D r x * D r y) * f y
  have hb (x y : X) : Summable (b x y) := ((hD x y).mul_left (f x)).mul_right (f y)
  have hrow (x : X) : Summable (fun r => ∑ y ∈ S, b x y r) :=
    sum_summable S (b x) (fun y _ => hb x y)
  have hs : Summable (fun r => ∑ x ∈ S, ∑ y ∈ S, b x y r) :=
    sum_summable S _ (fun x _ => hrow x)
  have he (r : R) : (∑ x ∈ S, ∑ y ∈ S, b x y r) = q r ^ 2 := by
    simp only [q, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      dsimp [b]
      ring
  refine ⟨by simpa only [he] using hs, ?_⟩
  simp_rw [← he, Summable.tsum_finsetSum (fun x _ => hrow x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Summable.tsum_finsetSum (fun y _ => hb x y)]
  apply Finset.sum_congr rfl
  intro y _
  simp only [b, tsum_mul_left, tsum_mul_right, kerMul, kerT]

end SigmaModel.ObsEnergy
