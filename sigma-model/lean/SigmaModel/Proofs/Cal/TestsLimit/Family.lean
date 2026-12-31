module

public import SigmaModel.Proofs.Cal.TestsLimit.Average

/-!
# One test family at fixed data, for `CalTestsLimit` (P2:L5174–5189)

The comparison of the polynomial of the posteriors under `T` with the polynomial of the averages
under `T₀`, from the locality of the posteriors, the local dependence of the posterior means, the
moments, the scalar tail and the rarity of a move of the appended cutoff.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)} {t n : ℕ}

/-- The bound for one test at fixed levels and sites. -/
theorem abs_family_le (hE : E.Valid r) (T S : Measure (Run s true))
    [IsProbabilityMeasure T] [IsProbabilityMeasure S] (hT : T ≪ E.P)
    (hS : S.map (fun z => (z.M E.samplers i, z.v i)) =
      ((E.T0 T).map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i)
    (levels : Fin t → Fin (s.J+1)) (hle : ∀ h, i ≤ levels h)
    (site : ∀ h, s.LevelSite true (levels h)) (hn : s.n = n)
    (f : MvPolynomial (Fin t × Fin n) ℝ) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hpoly : ∀ B : ℝ, 1 ≤ B → ∀ g g' : Fin t × Fin n → ℝ, (∀ q, |g q| ≤ B) →
      (∀ q, |g' q| ≤ B) → |MvPolynomial.eval g f| ≤ C * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤ C * B ^ d * ∑ q, |g q - g' q|)
    (k : ℕ) {Ba N NW η ηA p τ : ℝ} (hBa : 1 ≤ Ba) (hN : 0 ≤ N) (hNBa : N ≤ Ba)
    (hNW : 0 ≤ NW) (hη : 0 ≤ η) (hηA : 0 ≤ ηA) (hp : 0 ≤ p)
    (hYm : ∀ h, Measurable fun V => E.Y i (levels h) V (site h))
    (hloc : letI := s.levelNeZero hs true i
      ∀ h, ∀ V ∈ outputSupport s true i r.a₂ r.cut,
      ∀ V' ∈ outputSupport s true i r.a₂ r.cut,
      Set.EqOn V V' (Compact.neighbourhood (descendants s hs true i (levels h) {site h}) k) →
      ‖E.Y i (levels h) V (site h) - E.Y i (levels h) V' (site h)‖ ≤ η)
    (hag : letI := s.levelNeZero hs true i
      ∀ y, ∀ V ∈ levelSupport D r.t true i, ∀ V' ∈ levelSupport D r.t true i,
      Set.EqOn V V' (Compact.neighbourhood {y} k) →
      ‖E.meanX i i V y - E.meanX i i V' y‖ ≤ ηA)
    (hmove : ∀ V ∈ outputSupport s true i r.a₂ r.cut, ∀ x,
      E.appendReverse i V {V' | V' x ≠ V x} ≤ ENNReal.ofReal p)
    (hmom : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) N)
    (hmomW : ∀ h, ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) ((2*d+2 : ℕ) : ℝ≥0)
        (fun z x => z.X hs (levels h) x) NW)
    (htail : ∀ h, fieldLpLe (E.T0 T) 2
      (fun z x => z.X hs (levels h) x - E.meanX i (levels h) (z.v i) x) τ) :
    let W := window hs i levels site k
    |(∫ w, MvPolynomial.eval (fun q =>
          E.Y i (levels q.1) (w.M E.samplers i) (site q.1) (Fin.cast hn.symm q.2)) f ∂T) -
      ∫ w, MvPolynomial.eval (fun q =>
          w.X hs (levels q.1) (site q.1) (Fin.cast hn.symm q.2)) f ∂E.T0 T| ≤
      C * Ba ^ d * (Fintype.card (Fin t × Fin n) * η) + 2 * (C * Ba ^ d + 1) *
        (Bg.tv (T.map fun w => restrictField W (w.M E.samplers i))
          ((E.T0 T).map fun w => restrictField W (w.M E.samplers i))).toReal +
      C * Ba ^ d * Real.sqrt ((Fintype.card (Fin t × Fin n) + 1 : ℝ) ^ (2*d+1) *
        (1 + Fintype.card (Fin t × Fin n) * NW ^ (2*d+2))) *
        (Fintype.card (Fin t × Fin n) * Real.sqrt (2*(2*N*(ηA + 4*N*((2*k+1 : ℝ)^2*p)) +
          4*N^2 * (Bg.tv
            ((E.T0 T).map fun z =>
              (restrictField W (z.M E.samplers i), restrictField W (z.v i)))
            (S.map fun z =>
              (restrictField W (z.M E.samplers i), restrictField W (z.v i)))).toReal) +
          2*τ^2)) := by
  intro W
  have _ := s.levelNeZero hs true i
  obtain ⟨h0p, h0ac, -, -⟩ := T0_facts hE T hT
  have hYb : ∀ h, ∀ V ∈ outputSupport s true i r.a₂ r.cut,
      ‖E.Y i (levels h) V (site h)‖ ≤ Ba := fun h V hV =>
    (norm_Y_le_moment hE hmom (levels h) (hle h) (site h) V hV).trans hNBa
  have h1 := abs_eval_posterior_sub_le hE T (E.T0 T) hT h0ac levels site hn f hC hpoly hBa hη
    hYm hYb W (fun h V hV V' hV' heq => hloc h V hV V' hV'
      (heq.mono (Finset.coe_subset.2 (block_near_subset_window i levels site k h))))
  have hu : ∀ h, ∫ z, ‖E.Y i (levels h) (z.M E.samplers i) (site h) -
      E.meanX i (levels h) (z.v i) (site h)‖^2 ∂E.T0 T ≤
      2*N*(ηA + 4*N*((2*k+1 : ℝ)^2*p)) + 4*N^2 * (Bg.tv
        ((E.T0 T).map fun z =>
          (restrictField W (z.M E.samplers i), restrictField W (z.v i)))
        (S.map fun z =>
          (restrictField W (z.M E.samplers i), restrictField W (z.v i)))).toReal := fun h =>
    integral_norm_Y_sub_sq_le hE (E.T0 T) S h0ac hS W hN hηA hp k hmom hag hmove (levels h)
      (hle h) (site h) (fun y hy => near_subset_window i levels site k h y hy)
  have h2 := abs_eval_posterior_average_le hE T hT levels site hn f hC hpoly hBa hNW hYm hYb
    hmomW htail hu
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end SigmaModel.CalTestsLimit
