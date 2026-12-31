module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Chain.Disintegration
import Phi44Eps.Proofs.S20.Identity.Cond
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Conditional means at two levels

The product of two squares in line 9008 has a conditional mean given the
initial observation. The mean is a measurable function of that observation:
use the pair law twice and the disintegration of the observation chain.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock}

private theorem step_lintegral {R : ℝ≥0∞} {k : B.Fld} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)
    (hb : IsChainBase R k) (hch : IsTorusChain B.N B.ε B.g B.lam R k φ H P)
    {s t : ℝ} (hst : s ≤ t) (hR : ENNReal.ofReal (B.len s) ≤ R)
    {u v : B.Fld → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, u (B.path H ω s) * v (B.path H ω t) ∂P =
      ∫⁻ z, u z * ∫⁻ z', v z' ∂B.stepLaw s t z ∂torusObsLaw B.N B.ε B.g B.lam (B.len s) R k := by
  have hs : B.len s ∈ chainLengths R := ⟨B.len_pos hr s, hR⟩
  have ht : B.len t ∈ chainLengths R := ⟨B.len_pos hr t, (ENNReal.ofReal_le_ofReal (LowerKernel.len_anti hr hst)).trans hR⟩
  have hj := ObsLaws.joint_law hε.le hε1 hg hb hch ht.1 (LowerKernel.len_anti hr hst) hR
  have he := congrArg (fun μ : Measure (B.Fld × B.Fld × B.Fld) => ∫⁻ p, u p.1 * v p.2.2 ∂μ) hj
  have hm := (hch.measurable_obs _ hs).prodMk (hch.measurable_field.prodMk (hch.measurable_obs _ ht))
  have huv : Measurable fun p : B.Fld × B.Fld × B.Fld => u p.1 * v p.2.2 :=
    (hu.comp measurable_fst).mul (hv.comp (measurable_snd.comp measurable_snd))
  simp only [lintegral_map huv hm] at he
  change (∫⁻ ω, u (H (B.len s) ω) * v (H (B.len t) ω) ∂P) = _
  rw [he, Measure.lintegral_bind (ObsLaws.measurable_pairLaw_mk hg.1 _ hs.1).aemeasurable huv.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_map huv measurable_prodMk_left]
  change ∫⁻ a : B.Fld × B.Fld, u z * v a.2 ∂_ = _
  rw [LowerBlock.stepLaw, torusObsLaw, lintegral_map hv measurable_snd]
  exact lintegral_const_mul _ (hv.comp measurable_snd)

/-- A nonnegative two-level product has a measurable conditional mean, with
its value characterized by any chain with the fixed initial observation. -/
theorem two_time_mean (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {u v : B.Fld → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hu0 : ∀ z, 0 ≤ u z) (hv0 : ∀ z, 0 ≤ v z)
    (hi : ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld),
      B.IsChainFrom 0 k φ H P → Integrable (fun ω => u (B.path H ω s) * v (B.path H ω t)) P) :
    ∃ m : B.Fld → ℝ, Measurable m ∧
      (∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld),
        B.IsChainFrom 0 k φ H P → ∫ ω, u (B.path H ω s) * v (B.path H ω t) ∂P = m k) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld),
        B.IsChain φ H P → Integrable (fun ω => u (B.path H ω s) * v (B.path H ω t)) P →
        P[fun ω => u (B.path H ω s) * v (B.path H ω t) | obsSigma H (coarseLengths (B.len 0) ⊤)] =ᵐ[P]
          fun ω => m (B.path H ω 0) := by
  obtain ⟨κ₁, hκ₁, h1⟩ := ObsLaws.exists_pairKernel (N := B.N) (ε := B.ε) (lam := B.lam) hg.1 (B.len s) (B.len_pos hr 0)
  obtain ⟨κ₂, hκ₂, h2⟩ := ObsLaws.exists_pairKernel (N := B.N) (ε := B.ε) (lam := B.lam) hg.1 (B.len t) (B.len_pos hr s)
  let K₁ := κ₁.map Prod.snd
  let K₂ := κ₂.map Prod.snd
  have hK₁ : IsMarkovKernel K₁ := Kernel.IsMarkovKernel.map _ measurable_snd
  have hK₂ : IsMarkovKernel K₂ := Kernel.IsMarkovKernel.map _ measurable_snd
  have e1 (k : B.Fld) : K₁ k = B.stepLaw 0 s k := by change (κ₁.map Prod.snd) k = _; rw [Kernel.map_apply _ measurable_snd, h1, LowerBlock.stepLaw, torusObsLaw]
  have e2 (k : B.Fld) : K₂ k = B.stepLaw s t k := by change (κ₂.map Prod.snd) k = _; rw [Kernel.map_apply _ measurable_snd, h2, LowerBlock.stepLaw, torusObsLaw]
  let M : B.Fld → ℝ≥0∞ := fun k => ∫⁻ z, ENNReal.ofReal (u z) * ∫⁻ z', ENNReal.ofReal (v z') ∂K₂ z ∂K₁ k
  have hM : Measurable M := (hu.ennreal_ofReal.mul hv.ennreal_ofReal.lintegral_kernel).lintegral_kernel
  let m := fun k => (M k).toReal
  have hbase (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld)
      (hch : B.IsChainFrom 0 k φ H P) : ∫ ω, u (B.path H ω s) * v (B.path H ω t) ∂P = m k := by
    have hb : IsChainBase (ENNReal.ofReal (B.len 0)) k := ⟨ENNReal.ofReal_pos.2 (B.len_pos hr 0), fun h => absurd h ENNReal.ofReal_ne_top⟩
    have he := step_lintegral hε hε1 hg hr hb hch hst (ENNReal.ofReal_le_ofReal (LowerKernel.len_anti hr hs)) hu.ennreal_ofReal hv.ennreal_ofReal
    have e : (∫⁻ ω, ENNReal.ofReal (u (B.path H ω s) * v (B.path H ω t)) ∂P) = M k := by
      simp_rw [ENNReal.ofReal_mul (hu0 _)]
      rw [he]
      simp only [M, e1, e2, LowerBlock.stepLaw]
    have hp := hi k Ω P φ H hch
    rw [← ofReal_integral_eq_lintegral_ofReal hp (.of_forall fun ω => mul_nonneg (hu0 _) (hv0 _))] at e
    change _ = (M k).toReal
    rw [← e, ENNReal.toReal_ofReal (integral_nonneg fun ω => mul_nonneg (hu0 _) (hv0 _))]
  refine ⟨m, hM.ennreal_toReal, hbase, fun Ω _ P φ H hch hI => ?_⟩
  have h0 := B.len_pos hr 0
  let i : Ioc 0 (B.len 0) := ⟨B.len s, B.len_pos hr s, LowerKernel.len_anti hr hs⟩
  let j : Ioc 0 (B.len 0) := ⟨B.len t, B.len_pos hr t, LowerKernel.len_anti hr (hs.trans hst)⟩
  let Φ : B.Fld × (Ioc 0 (B.len 0) → B.Fld) → ℝ := fun q => u (q.2 i) * v (q.2 j)
  have hΦ : Measurable Φ := (hu.comp ((measurable_pi_apply i).comp measurable_snd)).mul
    (hv.comp ((measurable_pi_apply j).comp measurable_snd))
  exact (chainDisintegration B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg ⟨ENNReal.zero_lt_top, fun _ => rfl⟩ Ω P φ H hch
    (B.len 0) ⟨h0, le_top⟩).2 Φ m hΦ hI hbase

end Phi44Eps.Proofs.LowerSquare
