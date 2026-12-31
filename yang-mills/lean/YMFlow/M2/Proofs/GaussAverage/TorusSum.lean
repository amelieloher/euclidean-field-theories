module

public import YMFlow.M2.Proofs.GaussAverage.Abstract
public import YMFlow.M2.Proofs.GaussAverage.TorusGeo

/-!
# l.gaussaverage, helper: the row sums on the torus (09:23-25, 09:37-41)

If the size of each torus derivative is at most the sum over the lifts of the sizes of the derivatives on
`ℤ⁴` (the first lift `e` fixed) and the torus weights are at most the weights of the lifts, the pointwise
bounds on `ℤ⁴` add up over the lifts (the bad event depends on `e` only), and the sum over the torus tuples
of the sums over their lifts is the sum over the tuples of `ℤ⁴`: the bound of `ℤ⁴`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β u ε D V CRp a₀ Λ : ℝ}

/-- The pointwise bound summed over the lifts. -/
theorem lifts_point (hev : EveryFieldFam c₀ C₀ β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j < 6) (hΛ : 0 ≤ Λ) {G : ℝ≥0∞} (e : Link ℤ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e es : Fin (j + 1) → Link ℤ) Xs) ≤ G)
    (R : ℕ) (L : ℕ+) (es : Fin j → Link (Torus L)) (F : Field ℤ (Lie N)) :
    ∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) F
        (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) Xs) ≤
      (∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
        alphaB G c₀ C₀ β R e (fun i => (fs i).1)) +
      (badSet e R Λ).indicator (fun _ => ∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
        betaB c₀ C₀ β R e (fun i => (fs i).1)) F := by
  refine (ENNReal.tsum_le_tsum fun fs => point_bound hev hdep hj hΛ e hgood R F _).trans (le_of_eq ?_)
  rw [ENNReal.tsum_add]
  by_cases h : F ∈ badSet e R Λ
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, tsum_zero]

/-- **The torus row sums.** -/
theorem torus_rows (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hε : 0 < ε) (hD : 0 ≤ D) (hV : 0 < V)
    (hCR : 0 ≤ CRp) (hβ : 3 ≤ β) (hev : EveryFieldFam c₀ C₀ β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j ≤ 2) (e : Link ℤ) (ha₀ : 0 ≤ a₀) (hΛ : a₀ + Real.log β / 2 ≤ Λ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e es : Fin (j + 1) → Link ℤ) Xs) ≤
        ENNReal.ofReal (CRp * β ^ (-u + ε / 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ a₀) (Y : Ω → Field ℤ (Lie N))
    (htail : ∀ f a (s : ℝ), 0 ≤ s →
      P {ω | s < |inner ℝ (lieBasis N a) (Y ω f)|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V)))))
    (L : ℕ+) (Gt : (Fin j → Link (Torus L)) → Ω → ℝ≥0∞)
    (hG : ∀ es ω, Gt es ω ≤ ∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) (A + Y ω)
        (Fin.cons e (fun i => (fs i).1) : Fin (j + 1) → Link ℤ) Xs))
    (wT : (Fin j → Link (Torus L)) → ℝ≥0∞)
    (hwT : ∀ es (fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i}),
      wT es ≤ wt D e (fun i => (fs i).1)) :
    ∑' es, wT es * (∫⁻ ω, Gt es ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (Cfin N c₀ C₀ u ε D V CRp * β ^ (-u + ε)) := by
  have hl : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  set R := Rr c₀ C₀ u β
  set G0 := ENNReal.ofReal (CRp * β ^ (-u + ε / 2))
  set s := P {ω | A + Y ω ∈ badSet e R Λ}
  have hrow : ∀ es : Fin j → Link (Torus L), (∫⁻ ω, Gt es ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤
      ∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
        (alphaB G0 c₀ C₀ β R e (fun i => (fs i).1) +
          betaB c₀ C₀ β R e (fun i => (fs i).1) * s ^ ((1 : ℝ) / 2)) := by
    intro es
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    refine lintegral_sq_le fun ω => (hG es ω).trans ?_
    refine (lifts_point hev hdep (by omega) (by linarith) e hgood R L es (A + Y ω)).trans ?_
    by_cases h : A + Y ω ∈ badSet e R Λ
    · have h' : ω ∈ {ω | A + Y ω ∈ badSet e R Λ} := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : ω ∉ {ω | A + Y ω ∈ badSet e R Λ} := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  calc ∑' es, wT es * (∫⁻ ω, Gt es ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2)
      ≤ ∑' es : Fin j → Link (Torus L), ∑' fs : (i : Fin j) → {f : Link ℤ // projLink L f = es i},
          wt D e (fun i => (fs i).1) * (alphaB G0 c₀ C₀ β R e (fun i => (fs i).1) +
            betaB c₀ C₀ β R e (fun i => (fs i).1) * s ^ ((1 : ℝ) / 2)) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        refine (mul_le_mul_right (hrow es) _).trans ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun fs => mul_le_mul_left (hwT es fs) _
    _ = ∑' E : Fin j → Link ℤ, wt D e E * (alphaB G0 c₀ C₀ β R e E +
          betaB c₀ C₀ β R e E * s ^ ((1 : ℝ) / 2)) :=
        tsum_lifts L (fun E => wt D e E * (alphaB G0 c₀ C₀ β R e E +
          betaB c₀ C₀ β R e E * s ^ ((1 : ℝ) / 2)))
    _ ≤ _ := rows_final hc₀ hC₀ hu hε hD hV hCR hβ hj e hΛ (prob_bad hA (by linarith) htail e R)

end YMFlow.M2.Proofs.GaussAverage
