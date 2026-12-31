module

public import SigmaModel.Proofs.Pred.WeightedInverse.SquareSums
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Extension of the plane coercivity estimate to counting ℓ², P2:L2406–2418. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold Filter
open scoped Topology

private noncomputable def truncate (s : Finset Lattice) (f : Lattice → ℝ) (x : Lattice) : ℝ :=
  if x ∈ s then f x else 0

private theorem truncate_support (s : Finset Lattice) (f : Lattice → ℝ) :
    (Function.support (truncate s f)).Finite :=
  s.finite_toSet.subset fun x hx => by
    by_contra hn
    have hn' : x ∉ s := hn
    exact hx (by simp [truncate, hn'])

private theorem truncate_tendsto (f : Lattice → ℝ) (x : Lattice) :
    Tendsto (fun s : Finset Lattice => truncate s f x) atTop (𝓝 (f x)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop ({x} : Finset Lattice)).mono
    fun s hs => by simp [truncate, hs (by simp : x ∈ ({x} : Finset Lattice))])

private theorem truncate_abs (s : Finset Lattice) (f : Lattice → ℝ) (x : Lattice) :
    |truncate s f x| ≤ |f x| := by
  unfold truncate
  split_ifs <;> simp

/-- The row and column bounds of a plane precision. -/
theorem precision_abs {L : ℕ} {A : Lattice → Lattice → ℝ} {c B rate : ℝ}
    (hA : PlanePrecision L c B rate A) (hB : 0 ≤ B) : AbsBound A := by
  refine ⟨B, B, hB, hB, ?_, ?_⟩
  · simpa [Bg.KernelBound, Real.norm_eq_abs] using hA.2.1
  · simpa [Bg.KernelBound, Real.norm_eq_abs, hA.1] using hA.2.1

/-- The quadratic form equals the absolutely convergent double series. -/
theorem quadratic_pair {A : Lattice → Lattice → ℝ} {f : Lattice → ℝ}
    (hA : AbsBound A) (hf : Summable (fun x => f x^2)) :
    planeQuadratic A f = ∑' p : Lattice × Lattice, f p.1 * A p.1 p.2 * f p.2 := by
  rw [(bilinear_summable hA hf hf).of_norm.tsum_prod]
  simp only [planeQuadratic, mul_assoc, tsum_mul_left]

private theorem truncate_quadratic {A : Lattice → Lattice → ℝ} {f : Lattice → ℝ}
    (hA : AbsBound A) (hf : Summable (fun x => f x^2)) :
    Tendsto (fun s : Finset Lattice => planeQuadratic A (truncate s f)) atTop
      (𝓝 (planeQuadratic A f)) := by
  have hs (s : Finset Lattice) : Summable (fun x => truncate s f x ^ 2) :=
    summable_of_ne_finset_zero (s := s) fun x hx => by simp [truncate, hx]
  simp_rw [quadratic_pair hA (hs _)]
  rw [quadratic_pair hA hf]
  apply tendsto_tsum_of_dominated_convergence (bilinear_summable hA hf hf)
  · intro p
    exact ((truncate_tendsto f p.1).mul_const _).mul (truncate_tendsto f p.2)
  · apply Eventually.of_forall
    intro s p
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (truncate_abs s f p.1) (abs_nonneg _))
      (truncate_abs s f p.2) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem truncate_dirichlet {f : Lattice → ℝ} (hf : Summable (fun x => f x^2)) :
    Tendsto (fun s : Finset Lattice => planeDirichlet (truncate s f)) atTop
      (𝓝 (planeDirichlet f)) := by
  unfold planeDirichlet
  apply tendsto_tsum_of_dominated_convergence (((square_edges hf).1.add
    (square_edges hf).2).mul_left 2)
  · intro e
    exact ((truncate_tendsto f (e.1 + unitStep e.2)).sub (truncate_tendsto f e.1)).pow 2
  · apply Eventually.of_forall
    intro s e
    have h₁ := truncate_abs s f e.1
    have h₂ := truncate_abs s f (e.1 + unitStep e.2)
    have h₁' := sq_le_sq.mpr h₁
    have h₂' := sq_le_sq.mpr h₂
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), grad]
    nlinarith [sq_nonneg (truncate s f e.1 + truncate s f (e.1 + unitStep e.2))]

/-- Extend coercivity from finite supports by dominated convergence. -/
theorem precision_l2 {L : ℕ} {A : Lattice → Lattice → ℝ} {c B rate : ℝ}
    (hA : PlanePrecision L c B rate A) (hB : 0 ≤ B)
    {f : Lattice → ℝ} (hf : Summable (fun x => f x^2)) :
    c * (planeDirichlet f + (∑' x, f x^2) / (L : ℝ)^2) ≤ planeQuadratic A f := by
  have ht : Tendsto (fun s : Finset Lattice => ∑' x, truncate s f x ^ 2) atTop
      (𝓝 (∑' x, f x^2)) := by
    apply tendsto_tsum_of_dominated_convergence hf
    · intro x
      exact (truncate_tendsto f x).pow 2
    · exact Eventually.of_forall fun s x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (truncate_abs s f x)
  have hl := ((truncate_dirichlet hf).add (ht.div_const ((L : ℝ)^2))).const_mul c
  exact le_of_tendsto_of_tendsto hl (truncate_quadratic (precision_abs hA hB) hf)
    (Eventually.of_forall fun s => hA.2.2.2 (truncate s f) (truncate_support s f))

end SigmaModel.CutInverse

