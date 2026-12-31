module

public import YMFlow.M1.Defs.Event

/-!
# SmallFine, helper: the union bound and the counting of Step 1 (note:1509)

The measure of a finite union of the events `{|U(p)| > θ}` and `{|ζ_e| > θ}` under the product law
`μ ⊗ (ν ⊗ ω)` of one step, and the number of plaquettes with vertices in a cube and of links of a cube.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

open MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The union bound for the events of the plaquettes and of the noise. -/
theorem union_bound {Lc Lf : ℕ+} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure (Field (Torus Lf) (SU N))) (ν : Measure (Field (Torus Lc) (SU N)))
    (ωm : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ωm]
    (Ps : Finset (Plaq (Torus Lf))) (Es : Finset (Link (Torus Lc))) (θ : ℝ) (a b : ℝ≥0∞)
    (ha : ∀ p ∈ Ps, μ {U | θ < absSU (hol U p)} ≤ a)
    (hb : ∀ e ∈ Es, ν {ζ | θ < absSU (ζ e)} ≤ b) :
    (μ.prod (ν.prod ωm))
      ({q | ∃ p ∈ Ps, θ < absSU (hol q.1 p)} ∪ {q | ∃ e ∈ Es, θ < absSU (q.2.1 e)}) ≤
      Ps.card * a + Es.card * b := by
  have h1 : {q : Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω) |
      ∃ p ∈ Ps, θ < absSU (hol q.1 p)} = ⋃ p ∈ Ps,
        ({U | θ < absSU (hol U p)} ×ˢ Set.univ) := by
    ext q; simp
  have h2 : {q : Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω) |
      ∃ e ∈ Es, θ < absSU (q.2.1 e)} = ⋃ e ∈ Es,
        (Set.univ ×ˢ ({ζ | θ < absSU (ζ e)} ×ˢ Set.univ)) := by
    ext q; simp
  rw [h1, h2]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ p ∈ Ps, a := Finset.sum_le_sum fun p hp => by
          rw [Measure.prod_prod, measure_univ, mul_one]; exact ha p hp
      _ = Ps.card * a := by simp [Finset.sum_const, nsmul_eq_mul]
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ e ∈ Es, b := Finset.sum_le_sum fun e he => by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
          exact hb e he
      _ = Es.card * b := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ## Counting -/

theorem card_cube (Lc : ℕ+) (o : Pt (Torus Lc)) (R : ℕ) (Pr : Pt (Torus Lc) → Prop)
    [DecidablePred Pr] (hPr : ∀ y, Pr y → InCubeT o R y) :
    (Finset.univ.filter Pr).card ≤ (2 * R + 1) ^ 4 := by
  classical
  have hpts : ∀ y : Pt (Torus Lc), InCubeT o R y →
      y ∈ Finset.univ.image (fun k : Dir → Fin (2 * R + 1) =>
        o + proj Lc (fun α => ((k α : ℕ) : ℤ) - R)) := by
    rintro y ⟨z, hz, rfl⟩
    refine Finset.mem_image.2 ⟨fun α => ⟨(z α + R).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := abs_le.1 (hz α); omega
    · congr 1
      funext α
      have := abs_le.1 (hz α)
      simp only [proj]
      congr 1
      have : (((z α + R).toNat : ℕ) : ℤ) = z α + R := Int.toNat_of_nonneg (by omega)
      simp [this]
  have hsub : (Finset.univ.filter Pr) ⊆ Finset.univ.image (fun k : Dir → Fin (2 * R + 1) =>
        o + proj Lc (fun α => ((k α : ℕ) : ℤ) - R)) := fun y hy =>
    hpts y (hPr y (Finset.mem_filter.1 hy).2)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

end YMFlow.M1.SmallFine
