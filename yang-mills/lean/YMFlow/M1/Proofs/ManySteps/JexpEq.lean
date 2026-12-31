module

public import YMFlow.M1.Proofs.ManySteps.Bounds2
public import YMFlow.M1.Proofs.ManySteps.Gauge

/-!
# `Jexp` as the expectation over a realization
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- `𝒥_{m,j}P(B) = E[P(J_{m,j}B + Y)]` for every centred Gaussian field `Y` with the covariance
`covMulti p m j` (for example `Z_{m,j}` of a realization). -/
theorem Jexp_eq_integral {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C)
    (hMo : _root_.YMFlow.Facts.Gauss.MomentStmt) {m j : ℕ} {V : ℝ}
    (hV : ∀ e, covMulti p m j e e ≤ V) {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {Y : Ω₀ → Field ℤ (Lie N)} (hY : IsCentredGaussianField μ Y (scalarCov (covMulti p m j)))
    {d : ℕ} (P : Poly N d) {ν : ℝ} (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤) {B : Field ℤ (Lie N)}
    (hB : GrowsPoly B) :
    Jexp p m j P B = ∫ ω, P.eval ((Jmulti p m j).act B + Y ω) ∂μ := by
  obtain ⟨CB, q, hBb⟩ := hB
  have hCB0 : 0 ≤ CB := GrowsPoly.const_nonneg hBb
  obtain ⟨R, hR⟩ := jrowQ hJ m j q
  have hA := fun e => (act_bound hR B hCB0 hBb e).2
  have hV' : ∀ (e : Link ℤ) (a : LieIdx N), scalarCov (covMulti p m j) (e, a) (e, a) ≤ V := by
    intro e a
    simpa [scalarCov] using hV e
  exact gaussPolyExpGen_eq hY (gauss_momBound hMo hY hV') hν hP (mul_nonneg hCB0 hR.nonneg) hA

end YMFlow.M1.ManySteps
