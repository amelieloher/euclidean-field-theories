module

public import YMFlow.M2.Proofs.GaussAverage.Var
public import YMFlow.M2.Proofs.GaussAverage.Arith2

/-!
# l.gaussaverage, helper: (e.gaussaverage) for an abstract family of terms (09:37-41)

For a family of terms with (e.everyfield), finite supports, the bound `C' β^{-u+ε/2}` of the norm at the
fields `|·| ≤ Λ`, a field `|A| ≤ a₀` with `Λ ≥ a₀ + (log β)/2` and a random field with Gaussian tails of
variance `V`: the weighted row sums of the `L²` (and `L¹`) norms of the derivatives at `A + Y` are at most
`C β^{-u+ε}`, `C` depending on `c₀, C₀, u, ε, D, V, C'` only.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β u ε D V CRp a₀ Λ : ℝ}

/-- The common bound of the two row sums. -/
theorem rows_final (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hε : 0 < ε) (hD : 0 ≤ D) (hV : 0 < V)
    (hCR : 0 ≤ CRp) (hβ : 3 ≤ β) {j : ℕ} (hj : j ≤ 2) (e₁ : Link ℤ) (hΛ : a₀ + Real.log β / 2 ≤ Λ)
    {s : ℝ≥0∞} (hs : s ≤ ENNReal.ofReal (tauB N (Rr c₀ C₀ u β) V (Λ - a₀))) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es * (alphaB (ENNReal.ofReal (CRp * β ^ (-u + ε / 2))) c₀ C₀ β
        (Rr c₀ C₀ u β) e₁ es + betaB c₀ C₀ β (Rr c₀ C₀ u β) e₁ es * s ^ ((1 : ℝ) / 2)) ≤
      ENNReal.ofReal (Cfin N c₀ C₀ u ε D V CRp * β ^ (-u + ε)) := by
  have hβ0 : 0 ≤ β := by linarith
  have hτ := tauB_nonneg N (Rr c₀ C₀ u β) V (Λ - a₀)
  have hs' : s ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (tauB N (Rr c₀ C₀ u β) V (Λ - a₀) ^ ((1 : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hτ (by norm_num)]
    exact ENNReal.rpow_le_rpow hs (by norm_num)
  refine (rowsum_le hc₀ hC₀ hβ0 hD (by positivity) (Real.rpow_nonneg hτ _) e₁ hj _ hs').trans ?_
  exact ENNReal.ofReal_le_ofReal (final_le hc₀ hC₀ hu hε hD hV hCR hβ (by linarith))

/-- **The `L²` row sums** for an abstract family. -/
theorem l2_final (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hε : 0 < ε) (hD : 0 ≤ D) (hV : 0 < V)
    (hCR : 0 ≤ CRp) (hβ : 3 ≤ β) (hev : EveryFieldFam c₀ C₀ β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j ≤ 2) (e₁ : Link ℤ) (ha₀ : 0 ≤ a₀) (hΛ : a₀ + Real.log β / 2 ≤ Λ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤
        ENNReal.ofReal (CRp * β ^ (-u + ε / 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ a₀) (Y : Ω → Field ℤ (Lie N))
    (htail : ∀ f a (s : ℝ), 0 ≤ s →
      P {ω | s < |inner ℝ (lieBasis N a) (Y ω f)|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V))))) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es *
        (∫⁻ ω, coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) (A + Y ω)
          (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (Cfin N c₀ C₀ u ε D V CRp * β ^ (-u + ε)) := by
  have hl : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  refine (l2_sum_le hev hdep (by omega) (by linarith) e₁ hgood (Rr c₀ C₀ u β) D P A Y).trans ?_
  exact rows_final hc₀ hC₀ hu hε hD hV hCR hβ hj e₁ hΛ
    (prob_bad hA (by linarith) htail e₁ (Rr c₀ C₀ u β))

/-- **The `L¹` row sums** for an abstract family. -/
theorem l1_final (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hε : 0 < ε) (hD : 0 ≤ D) (hV : 0 < V)
    (hCR : 0 ≤ CRp) (hβ : 3 ≤ β) (hev : EveryFieldFam c₀ C₀ β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j ≤ 2) (e₁ : Link ℤ) (ha₀ : 0 ≤ a₀) (hΛ : a₀ + Real.log β / 2 ≤ Λ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤
        ENNReal.ofReal (CRp * β ^ (-u + ε / 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ a₀) (Y : Ω → Field ℤ (Lie N))
    (htail : ∀ f a (s : ℝ), 0 ≤ s →
      P {ω | s < |inner ℝ (lieBasis N a) (Y ω f)|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V))))) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es *
        ∫⁻ ω, coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) (A + Y ω)
          (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ∂P ≤
      ENNReal.ofReal (Cfin N c₀ C₀ u ε D V CRp * β ^ (-u + ε)) := by
  have hl : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  refine (l1_sum_le hev hdep (by omega) (by linarith) e₁ hgood (Rr c₀ C₀ u β) D P A Y).trans ?_
  exact rows_final hc₀ hC₀ hu hε hD hV hCR hβ hj e₁ hΛ
    (prob_bad hA (by linarith) htail e₁ (Rr c₀ C₀ u β))

end YMFlow.M2.Proofs.GaussAverage
