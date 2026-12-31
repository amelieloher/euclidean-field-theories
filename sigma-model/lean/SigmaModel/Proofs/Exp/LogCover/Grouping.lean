module

public import SigmaModel.Statements.Exp.Assembly

/-!
# Absolute grouping for LogCoverBounds (L1729–L1741)

A finite set of grouped keys is bounded by the ungrouped site norm.
-/

public section

namespace SigmaModel.LogCover

open Classical

variable {G I J : Type} [AddCommGroup G] {T : Periods G} {M : ℕ} {s B : ℝ}
variable (key : I → Finset G × J) (a : I → ℝ)

/-- The ungrouped majorant restricted to one output key. -/
@[expose] noncomputable def fiberMajorant (p : Finset G × J) (i : I) : ℝ :=
  if key i = p then a i else 0

omit [AddCommGroup G] in
private theorem fiber_nonneg (ha : ∀ i, 0 ≤ a i) (p : Finset G × J) (i : I) :
    0 ≤ fiberMajorant key a p i := by
  unfold fiberMajorant
  split_ifs
  · exact ha i
  · exact le_rfl

private theorem fiber_sum_le
    (hSite : SiteLe T M s (fun i => (key i).1) a B)
    (y : G) (P : Finset (Finset G × J)) (hP : ∀ p ∈ P, y ∈ p.1)
    (D : Finset I) :
    ∑ i ∈ D, ∑ p ∈ P, Real.exp (s * T.load M p.1) * fiberMajorant key a p i ≤ B := by
  have heq (i : I) :
      ∑ p ∈ P, Real.exp (s * T.load M p.1) * fiberMajorant key a p i =
        if key i ∈ P then Real.exp (s * T.load M (key i).1) * a i else 0 := by
    by_cases hi : key i ∈ P
    · rw [ite_eq_left hi, Finset.sum_eq_single (key i)]
      · simp [fiberMajorant]
      · intro p _ hp
        simp [fiberMajorant, Ne.symm hp]
      · exact fun h => (h hi).elim
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro p hp
      have hn : key i ≠ p := fun h => hi (h.symm ▸ hp)
      simp [fiberMajorant, hn]
  simp_rw [heq]
  rw [← Finset.sum_filter]
  exact hSite y _ fun i hi => hP _ (Finset.mem_filter.mp hi).2

theorem fiber_summable (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (hSite : SiteLe T M s (fun i => (key i).1) a B)
    (p : Finset G × J) (hp : p.1.Nonempty) :
    Summable (fiberMajorant key a p) := by
  obtain ⟨y, hy⟩ := hp
  apply summable_of_sum_le (fiber_nonneg key a ha p) (c := B)
  intro D
  have hh := fiber_sum_le key a hSite y {p} (by simpa) D
  simp only [Finset.sum_singleton] at hh
  refine (Finset.sum_le_sum fun i _ => ?_).trans hh
  exact le_mul_of_one_le_left (fiber_nonneg key a ha p i)
    (Real.one_le_exp (mul_nonneg hs (Nat.cast_nonneg _)))

/-- The grouped weighted sum inherits the same bound as the original site norm. -/
theorem grouped_site (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (hSite : SiteLe T M s (fun i => (key i).1) a B)
    (y : G) (P : Finset (Finset G × J)) (hP : ∀ p ∈ P, y ∈ p.1) :
    ∑ p ∈ P, Real.exp (s * T.load M p.1) * (∑' i, fiberMajorant key a p i) ≤ B := by
  have hsum (p : Finset G × J) (hp : p ∈ P) :
      Summable fun i => Real.exp (s * T.load M p.1) * fiberMajorant key a p i :=
    (fiber_summable key a ha hs hSite p ⟨y, hP p hp⟩).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  apply Real.tsum_le_of_sum_le
  · intro i
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (Real.exp_nonneg _) (fiber_nonneg key a ha p i)
  · exact fiber_sum_le key a hSite y P hP

end SigmaModel.LogCover
