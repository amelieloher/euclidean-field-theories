module

public import YMFlow.Paper.Defs.AppBGraph

/-!
# l.fieldenergy, stage A1: the kernels of a gauge condition along finite slices

From `IsGaugeCondOn` (AppBGraph): the kernels `𝔨_U` and `(𝔨_U𝒟_U(0))⁻¹` are analytic at `A = 0` in the chart `A ↦ exp(A)U` on the
bounded fields (`ℓ^∞`); composed with the linear map `t ↦ Σ_r t_r (Y_r at e_r)` they are smooth along every finite slice
(`SmoothSlicesAt`), around every field with small plaquettes. At the flat field `exp(A)·1 = exp(A)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The finite slice `t ↦ Σ_r t_r (Y_r at e_r)` as a continuous linear map into the bounded fields. -/
def sliceL {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) :
    (Fin k → ℝ) →L[ℝ] lp (fun _ : Link R => Lie N) ∞ :=
  ∑ r, (ContinuousLinearMap.proj r).smulRight (lp.single ∞ (es r) (Ys r))

omit [CommRing R] in
theorem sliceL_apply {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (t : Fin k → ℝ) :
    (fun e => sliceL es Ys t e) = ∑ r, t r • atLink (es r) (Ys r) := by
  funext e
  simp only [sliceL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, atLink]

omit [CommRing R] in
/-- A function of the fields which is analytic at `0` on the bounded fields is smooth along every finite slice at `0`. -/
theorem smoothSlicesAt_of_analytic (F : Field R (Lie N) → ℝ)
    (hF : AnalyticAt ℝ (fun A : lp (fun _ : Link R => Lie N) ∞ => F fun e => A e) 0) (j : ℕ) :
    SmoothSlicesAt j F 0 := by
  intro k es Ys
  have hL : AnalyticAt ℝ (sliceL es Ys) 0 := (sliceL es Ys).analyticAt 0
  have hc : AnalyticAt ℝ ((fun A : lp (fun _ : Link R => Lie N) ∞ => F fun e => A e) ∘ sliceL es Ys) 0 := by
    refine AnalyticAt.comp ?_ hL
    simpa using hF
  have heq : (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Ys i))) =
      (fun A : lp (fun _ : Link R => Lie N) ∞ => F fun e => A e) ∘ sliceL es Ys := by
    funext t
    simp only [Function.comp_apply, zero_add]
    rw [sliceL_apply]
  rw [heq]
  exact hc.contDiffAt

variable [CoordAbs R] {T : Type} {coarse : Pt R → Prop} {tg : GaugeTarget R N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels R N T}

/-- The kernel of `𝔨_U` is smooth along every finite slice of `A ↦ exp(A)U` at `A = 0`. -/
theorem slice_k (hG : IsGaugeCondOn coarse tg δ c C G) {U : Field R (SU N)} (hU : ∀ p : Plaq R, absSU (hol U p) ≤ δ)
    (τ : T) (i : Link R × LieIdx N) (j : ℕ) : SmoothSlicesAt j (fun A => G.k (expMul A U) τ i) 0 :=
  smoothSlicesAt_of_analytic _ ((hG U hU).2.2.2.2.1 τ i) j

/-- The kernel of `(𝔨_U𝒟_U(0))⁻¹` is smooth along every finite slice of `A ↦ exp(A)U` at `A = 0`. -/
theorem slice_inv (hG : IsGaugeCondOn coarse tg δ c C G) {U : Field R (SU N)} (hU : ∀ p : Plaq R, absSU (hol U p) ≤ δ)
    (φ : Pt R × LieIdx N) (τ : T) (j : ℕ) : SmoothSlicesAt j (fun A => G.inv (expMul A U) φ τ) 0 :=
  smoothSlicesAt_of_analytic _ ((hG U hU).2.2.2.2.2.1 φ τ) j

end YMFlow.M3.Proofs.FieldEnergyS
