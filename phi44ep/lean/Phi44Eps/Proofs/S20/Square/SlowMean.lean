module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Square.Slow
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The squared gradient of the mean of the truncated field

Line 9014: the squared gradient contracts under the conditional mean. The
first and third admissibility bounds then control its expectation uniformly.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ}

open MovingWeights

private theorem map_obs (hB : Facts S G c C B R) (hch : B.IsChain φ H P) (t : ℝ) :
    P.map (H (B.len t)) = B.obsLaw t :=
  Fluctuations.chain_map_obs hB.ε_pos.le hB.ε_le hB.param (⟨ENNReal.zero_lt_top, fun _ => rfl⟩ : IsChainBase ⊤ (0 : B.Fld)) hch (mem_chainLengths hB t)

private theorem trunc_measurable {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) :
    Measurable fun k => trunc F k x := by
  have h : Continuous bump := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  exact (h.measurable.comp ((measurable_rho B (-1) x).div_const _)).mul (measurable_tilde hF (-1) x)

private theorem trunc_sq_le (F : B.Fld → ℝ) (k : B.Fld) (x : TorusSite B.N) :
    trunc F k x ^ 2 ≤ B.tilde (-1) F k x ^ 2 := by
  have h0 : 0 ≤ bump (B.ρ (-1) k x / B.Ξ) := Real.smoothTransition.nonneg _
  have h1 : bump (B.ρ (-1) k x / B.Ξ) ≤ 1 := Real.smoothTransition.le_one _
  simp only [trunc, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [h0, h1, sq_nonneg (bump (B.ρ (-1) k x / B.Ξ) - 1)])

private theorem condExp_sq_le {f g : Ω → ℝ} (m : MeasurableSpace Ω) [IsFiniteMeasure P]
    (hf : MemLp f 2 P) (hg : g =ᵐ[P] P[f | m]) :
    Integrable (fun ω => g ω ^ 2) P ∧ ∫ ω, g ω ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hG : MemLp g 2 P := (hf.condExp (m := m) one_le_two).ae_eq hg.symm
  refine ⟨(memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG, ?_⟩
  have h := integral_norm_condExp_rpow_le (μ := P) (m := m) (p := 2) (by norm_num)
    (f := f) (by simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact (integral_congr_ae (hg.mono fun ω hω => congrArg (· ^ 2) hω)).trans_le h

/-- The averaged gradient estimate of line 9014. -/
theorem slow_mean : ∃ K : ℝ, 0 < K ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants)
    (c C : ℝ), 0 < c → ∀ (B : LowerBlock) (R : ℝ), Facts S G c C B R → 0 < B.Ξ →
    ∀ (F : B.Fld → ℝ) (C₁ 𝒩 : ℝ), B.HasInput C₁ F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld),
      B.IsChain φ H P → Integrable (fun k => B.sqGrad (B.wbar F k)) (B.obsLaw 0) ∧
        B.r₀ ^ 2 * ∫ k, B.sqGrad (B.wbar F k) ∂B.obsLaw 0 ≤ K * 𝒩 := by
  obtain ⟨K, hK, hgrad⟩ := truncated_gradient
  refine ⟨2 + K, by positivity, fun S G c C hc B R hB hΞ F C₁ 𝒩 hIn Ω mΩ P φ H hch => ?_⟩
  obtain ⟨C₂, hsmall, hF⟩ := hIn
  have := hch.isProbabilityMeasure
  have hl : 0 ≤ B.last := by
    have h : 1 ≤ B.K := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hB.ε_pos _)
    have h' : (1 : ℝ) ≤ B.K := by exact_mod_cast h
    rw [LowerBlock.last]; linarith
  have hm (t : ℝ) : Measurable (H (B.len t)) := hch.measurable_obs _ (mem_chainLengths hB t)
  have ht2 (x : TorusSite B.N) : Integrable (fun k => B.tilde (-1) F k x ^ 2) (B.obsLaw (-1)) :=
    integrable_sq_tilde hc hB ⟨le_rfl, by linarith⟩ hF.trial x
  have hT (x : TorusSite B.N) : MemLp (fun k => trunc F k x) 2 (B.obsLaw (-1)) := by
    refine (memLp_two_iff_integrable_sq (trunc_measurable hF.trial x).aestronglyMeasurable).2 ?_
    exact (ht2 x).mono' ((trunc_measurable hF.trial x).pow_const 2).aestronglyMeasurable
      (.of_forall fun k => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact trunc_sq_le F k x)
  have htilde2 (x : TorusSite B.N) : MemLp (fun k => B.tilde (-1) F k x) 2 (B.obsLaw (-1)) :=
    (memLp_two_iff_integrable_sq (measurable_tilde hF.trial (-1) x).aestronglyMeasurable).2 (ht2 x)
  have hT' (x : TorusSite B.N) : MemLp (fun ω => trunc F (B.path H ω (-1)) x) 2 P := by
    rw [← map_obs hB hch (-1)] at hT
    exact (hT x).comp_of_map (hm (-1)).aemeasurable
  let m := MeasurableSpace.comap (obsPath H (Set.Ioc 0 (B.len 0))) inferInstance
  let instSlowMeanAmbient : MeasurableSpace Ω := mΩ
  have hbar (x : TorusSite B.N) : P[fun ω => trunc F (B.path H ω (-1)) x | m] =ᵐ[P]
      fun ω => B.wbar F (B.path H ω 0) x :=
    (blockIdentity B hB.ε_pos hB.ε_le hB.param hB.r_pos F hF.trial Ω P φ H hch).2.1 x
  have hEdge (i : Fin 3) (x : TorusSite B.N) :
      Integrable (fun k => torusDiff i (B.wbar F k) x ^ 2) (B.obsLaw 0) ∧
      ∫ k, torusDiff i (B.wbar F k) x ^ 2 ∂B.obsLaw 0 ≤
        ∫ k, torusDiff i (trunc F k) x ^ 2 ∂B.obsLaw (-1) := by
    let y := x + Pi.single i 1
    let f := fun ω => trunc F (B.path H ω (-1)) y - trunc F (B.path H ω (-1)) x
    let g := fun ω => B.wbar F (B.path H ω 0) y - B.wbar F (B.path H ω 0) x
    have hf : MemLp f 2 P := (hT' y).sub (hT' x)
    have he : g =ᵐ[P] P[f | m] := by
      refine ((condExp_sub ((hT' y).integrable one_le_two) ((hT' x).integrable one_le_two) m).trans ((hbar y).sub (hbar x))).symm
    have hw := condExp_sq_le m hf he
    rw [← map_obs hB hch 0, ← map_obs hB hch (-1)]
    have hw0 : Measurable fun k => torusDiff i (B.wbar F k) x ^ 2 :=
      ((measurable_wbar hF.trial y).sub (measurable_wbar hF.trial x)).pow_const 2
    have hw1 : Measurable fun k => torusDiff i (trunc F k) x ^ 2 :=
      ((trunc_measurable hF.trial y).sub (trunc_measurable hF.trial x)).pow_const 2
    rw [integral_map (hm 0).aemeasurable hw0.aestronglyMeasurable,
      integral_map (hm (-1)).aemeasurable hw1.aestronglyMeasurable]
    exact ⟨(integrable_map_measure hw0.aestronglyMeasurable (hm 0).aemeasurable).2 hw.1, hw.2⟩
  have hI (i : Fin 3) (x : TorusSite B.N) : Integrable (fun k => torusDiff i (trunc F k) x ^ 2) (B.obsLaw (-1)) := by
    have h := (hT (x + Pi.single i 1)).sub (hT x)
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  have hI' (i : Fin 3) (x : TorusSite B.N) : Integrable (fun k => torusDiff i (B.tilde (-1) F k) x ^ 2) (B.obsLaw (-1)) := by
    have h := (htilde2 (x + Pi.single i 1)).sub (htilde2 x)
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  have hJ : Integrable (fun k => B.sqGrad (B.wbar F k)) (B.obsLaw 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun x _ => (hEdge i x).1
  have hJ₀ : Integrable (fun k => B.sqGrad (trunc F k)) (B.obsLaw (-1)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun x _ => hI i x
  have hJ₁ : Integrable (fun k => B.sqGrad (B.tilde (-1) F k)) (B.obsLaw (-1)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun x _ => hI' i x
  have hJ₂ : Integrable (fun k => sqNorm (B.tilde (-1) F k)) (B.obsLaw (-1)) :=
    integrable_finsetSum _ fun x _ => ht2 x
  refine ⟨hJ, ?_⟩
  have hle : (∫ k, B.sqGrad (B.wbar F k) ∂B.obsLaw 0) ≤ ∫ k, B.sqGrad (trunc F k) ∂B.obsLaw (-1) := by
    simp only [LowerBlock.sqGrad, sqNorm]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun x _ => (hEdge i x).1),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun x _ => hI i x)]
    refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ (fun x _ => (hEdge i x).1), integral_finsetSum _ (fun x _ => hI i x)]
    exact sum_le_sum fun x _ => (hEdge i x).2
  have hslow := hF.slow
  rw [show (-1 : ℝ) + 1 = 0 by norm_num, B.len_zero] at hslow
  calc
    _ ≤ B.r₀ ^ 2 * (∫ k, B.sqGrad (trunc F k) ∂B.obsLaw (-1)) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ ≤ 2 * B.r₀ ^ 2 * (∫ k, B.sqGrad (B.tilde (-1) F k) ∂B.obsLaw (-1)) +
        K * (∫ k, sqNorm (B.tilde (-1) F k) ∂B.obsLaw (-1)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hJ₁).const_mul _) (hJ₂.const_mul _)]
      exact integral_mono (hJ₀.const_mul _) ((hJ₁.const_mul _).add (hJ₂.const_mul _))
        (hgrad B hB.r_pos hΞ F)
    _ ≤ (2 + K) * 𝒩 := by
      have h := hslow.trans (mul_le_of_le_one_left hF.pos.le hsmall)
      nlinarith only [h, mul_le_mul_of_nonneg_left hF.energy hK.le]

end Phi44Eps.Proofs.LowerSquare
