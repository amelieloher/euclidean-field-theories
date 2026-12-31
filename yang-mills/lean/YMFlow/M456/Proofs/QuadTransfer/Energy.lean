module

public import YMFlow.Lib.Haar.Haar05

/-!
# l.quadtransfer, step 1: the residual through Bochner's formula (13:366, 13:371-373)

For a law `μ = e^{-H}·Haar` with smooth `H` and a smooth vector field `𝖷`, Bochner's formula (M2 x.hsform (f))
gives `𝖷 ∈ 𝔡(μ)` with a divergence `g = ∂*𝖷`, and the identity of x.hssquare gives
`E(g - (f - Ef))² ≤ Var f - 2E[fg] + B⁺` and `E g² ≤ B⁺`, `B = E[|∇𝖷|² + Hess H(𝖷,𝖷) + N²/2‖𝖷‖²]`,
`B⁺ = max B 0` (the energy is `ofReal B`).
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Bochner integrand `|∇𝖷|² + Hess H(𝖷,𝖷) + N²/2‖𝖷‖²`. -/
@[expose] def bochnerInt (H : (ι → SU N) → ℝ) (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : ℝ :=
  _root_.YMFlow.M2.HSForm.covDerivSq X U + HS.vHess H U (X U) + (N : ℝ) ^ 2 / 2 * HS.vNormSq (X U)

/-- **Step 1.** The divergence of a smooth vector field and the bounds of its residual. -/
theorem energy_bound (hB : _root_.YMFlow.M2.HSForm.Bochner N) (hS : _root_.YMFlow.M2.HSSquare.Stmt N)
    {μ : Measure (ι → SU N)} [hprob : IsProbabilityMeasure μ] {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H)
    (hμ : μ = (HS.haar ι N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))))
    {X : (ι → SU N) → (ι → Lie N)}
    (hX : ∀ a : HS.VecIdx ι N, HS.IsSmooth (fun U => inner ℝ (X U a.1) (lieBasis N a.2)))
    (f : (ι → SU N) → ℝ) (hf : MemLp f 2 μ) :
    ∃ g : (ι → SU N) → ℝ, HS.IsDivergence μ X g ∧
      ∫ U, g U ^ 2 ∂μ ≤ max (∫ U, bochnerInt H X U ∂μ) 0 ∧
      ∫ U, (g U - (f U - ∫ V, f V ∂μ)) ^ 2 ∂μ ≤
        (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) - 2 * ∫ U, f U * g U ∂μ +
          max (∫ U, bochnerInt H X U ∂μ) 0 := by
  obtain ⟨hFd, hE⟩ := hB ι μ H hH hprob hμ X hX
  obtain ⟨⟨d, -⟩⟩ := YMFlow.Lib.Haar.integral_rho hH hμ
  obtain ⟨g, hg⟩ := hFd.2.2.1
  obtain ⟨G, hG, hG2⟩ := hFd.2.2.2
  have hlaw : HS.IsLaw μ := ⟨hprob, d.w, d.a, d.A, d.ha, d.hw, d.hb, d.hμ⟩
  have e1 := YMFlow.Lib.Haar.energy_eq d hFd hg hG hG2
  have ig2 : Integrable (fun U => g U ^ 2) μ := (memLp_two_iff_integrable_sq hg.2.1.1).1 hg.2.1
  have iG : Integrable (fun U => HS.twoNormSq (G U)) μ := YMFlow.Lib.Haar.integrable_twoNormSq hG2
  have hGn : ∀ U, 0 ≤ HS.twoNormSq (G U) := fun U => by unfold HS.twoNormSq; positivity
  have hsum : ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ = max (∫ U, bochnerInt H X U ∂μ) 0 := by
    have h0 : 0 ≤ ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ :=
      integral_nonneg fun U => add_nonneg (sq_nonneg _) (hGn U)
    have h1 : ENNReal.ofReal (∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ) =
        ENNReal.ofReal (∫ U, bochnerInt H X U ∂μ) := by
      have iS : Integrable (fun U => g U ^ 2 + HS.twoNormSq (G U)) μ := ig2.add iG
      rw [ofReal_integral_eq_lintegral_ofReal iS
        (Filter.Eventually.of_forall fun U => add_nonneg (sq_nonneg _) (hGn U)), ← e1, hE]
      rfl
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal'] at h2
  obtain ⟨-, hid⟩ := (hS ι μ hlaw f hf).2 X g G hFd hg hG hG2
  have hT : 0 ≤ ∫ U, HS.twoNormSq (G U) ∂μ := integral_nonneg hGn
  have hsplit : ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
      ∫ U, g U ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ := integral_add ig2 iG
  refine ⟨g, hg, by linarith, ?_⟩
  have hc : ∫ U, (g U - (f U - ∫ V, f V ∂μ)) ^ 2 ∂μ = ∫ U, (g U - f U + ∫ V, f V ∂μ) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  rw [hc]
  linarith

end YMFlow.M456.Proofs.QuadTransfer
