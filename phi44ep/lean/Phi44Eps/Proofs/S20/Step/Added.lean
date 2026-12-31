module

public import Phi44Eps.Statements.S20.BlockStatement
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Next
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Step.Terms
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# Proposition 20.4, the function that is added

Paper `paper/phi44eps.tex`, line 9272: "The last claim follows from Lemma 20.13 with `a = w̄` and (e.lower.weights)."
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

private theorem added_le (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) (h : E ^ 3 * B.ε ≤ 1) (hch : B.IsChain φ H P) :
    Integrable (fun ω => B.added F (B.path H ω) ^ 2) P ∧ ∫ ω, B.added F (B.path H ω) ^ 2 ∂P ≤ B.ε * B.r₀ ^ B.α * 𝒩 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have ha := Real.rpow_nonneg hr.le B.α
  have hl := last_nonneg (B := B) hε
  obtain ⟨L, V, hd, M⟩ := exists_model hF hch
  let Ψ : Pth B → ℝ := fun q => B.added F (traj q)
  have hΨ : Measurable Ψ := by
    refine Finset.measurable_fun_sum _ fun x _ => ((measurable_wbar hC.trial x).comp (continuous_traj_at 0).measurable).mul ?_
    exact (measurable_psi hε hF.ε_le hr measurable_traj x).sub ((measurable_psiBar hε hF.ε_le hr hF.param x).comp (continuous_traj_at 0).measurable)
  have he : (fun ω => Ψ (L (H (B.len B.last) ω) + V ω) ^ 2) =ᵐ[P] fun ω => B.added F (B.path H ω) ^ 2 := by
    filter_upwards [hd.path] with ω hω
    have h0 : traj (L (H (B.len B.last) ω) + V ω) 0 = B.path H ω 0 := hω 0 ⟨by norm_num, hl⟩
    have hp (x : TorusSite B.N) := psi_congr hε (p := traj (L (H (B.len B.last) ω) + V ω)) (p' := B.path H ω) (fun t ht => hω t ⟨by linarith [ht.1], ht.2⟩) x
    simp only [Ψ, LowerBlock.added, h0, hp]
  have h1 := fluct_le M hF hD (a := fun k => B.wbar F k) (fun x => measurable_wbar hC.trial x) (j := 0) zero_le_one 0
  simp only [pow_zero, mul_one] at h1
  have h2 : ∫⁻ ω, ENNReal.ofReal (Ψ (L (H (B.len B.last) ω) + V ω) ^ 2) ∂P ≤ ENNReal.ofReal (B.ε * B.r₀ ^ B.α * 𝒩) := by
    refine h1.trans ?_
    have h0 : 0 ≤ E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α := by positivity
    simp only [ENNReal.ofReal_mul h0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hC.weight _).trans ?_
    rw [← ENNReal.ofReal_mul h0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = E ^ 3 * B.ε * (B.ε * B.r₀ ^ B.α * 𝒩) := by ring
      _ ≤ 1 * (B.ε * B.r₀ ^ B.α * 𝒩) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := one_mul _
  obtain ⟨h3, h4⟩ := integral_le_of_lintegral (fun ω => sq_nonneg _) ((hΨ.comp M.meas).pow_const 2).aestronglyMeasurable (by positivity) h2
  exact ⟨h3.congr he, (integral_congr_ae he).symm.trans_le h4⟩

end LowerStep

open LowerStep MovingWeights in
/-- **Proposition 20.4, the function that is added** (line 9272). -/
theorem lowerBlockStepAdded_of (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (_h3 : Phi44Eps.LowerGain.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt)
    (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt) (h6 : Phi44Eps.LowerTermNorms.Stmt) : Phi44Eps.LowerBlockStep.partAdded.Stmt := by
  filter_upwards [eventually_data h1 h2 h4 h5 h6] with Cw h G
  refine (h G).mono fun S _ h => ?_
  obtain ⟨c, C, -, -, h⟩ := h
  intro C₁ C₂
  obtain ⟨A, hA, h⟩ := h C₁
  filter_upwards [Ioo_mem_nhdsGT one_pos, eventually_small hA 3 one_pos one_pos, eventually_input C₂] with cΞ hc ⟨e₁, he₁, s₁⟩ ⟨e₂, he₂, s₂⟩
  obtain ⟨e, he, h⟩ := h cΞ hc
  refine ⟨min e (min e₁ e₂), by positivity, fun ε g R => ?_⟩
  obtain ⟨n₀, h⟩ := h ε g R
  refine ⟨n₀, fun B hBε hBg hBc hBn hB F 𝒩 hadm Ω _ P φ H hch => ?_⟩
  obtain ⟨hF, hD, hC⟩ := h B hBε hBg hBc hBn (hB.mono (min_le_left _ _))
  have hlt := hB.ε_lt
  have p1 := s₁ B hBc hF.ε_pos (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have p2 := s₂ B hBc hF.ε_pos (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.rpow_one] at p1
  exact added_le hF hD (hC F 𝒩 ⟨C₂, p2, hadm⟩) p1 hch

end Phi44Eps.Proofs
