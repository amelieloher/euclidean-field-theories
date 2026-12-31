module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Statements.S8.Insertion
import Phi44Eps.Proofs.S10.Data.Late
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.S1112.CutoffData.Trees
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Formula
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Attach

/-!
# The response over a fixed ratio of lengths, at late lengths

Paper `paper/phi44eps.tex`, lines 5273–5281 (Step 1 of the proof of Proposition 14.4). In e.therm.explicit with `R = N` and `r = N/ℓ` the sum is an integral against `μ_{2,N}`, up to `O((ℓ/N)²)`, since `r³K_r(rz)` is
close to the heat kernel of `ℝ³`. So along the sequences of Proposition 10.1 the response converges to a number that depends on `ε` and `ℓ` only.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowthRate

/-- The test function `(4π)^{-3/2} e^{-ℓ²|z₃-z₄|²/4}`. -/
@[expose] noncomputable def pairHeat (l : ℝ) (z : Fin (2 * 2) → Space) : ℝ := spaceHeatKernel 1 (l • (z (2 : Fin 4) - z (3 : Fin 4)))

/-- `θ_*(ℓ)` (line 5277). -/
@[expose] noncomputable def thetaStar (ε l : ℝ) : ℝ :=
  alphaExp ε * l ^ alphaExp ε * fixedMass ε * (1 - l ^ 3 * fixedMass ε ^ 2 / (2 * cutMass ε 1 ^ 2) * ∫ z, pairHeat l z ∂fixedShape ε 2)

private theorem continuous_pairHeat (l : ℝ) : Continuous (pairHeat l) := by
  unfold pairHeat spaceHeatKernel
  fun_prop

private theorem abs_pairHeat_le (l : ℝ) (z : Fin (2 * 2) → Space) : |pairHeat l z| ≤ (4 * Real.pi * 1 ^ 2) ^ (-(3 / 2) : ℝ) := by
  rw [pairHeat, abs_of_nonneg (spaceHeatKernel_nonneg _ _)]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

/-- The powers of the lengths in e.therm.explicit. -/
private theorem power_identity {ε N l X G Z : ℝ} (hN : 0 < N) (hl : 0 < l) (hX : 0 < X) (hG : 0 < G) :
    alphaExp ε * ((N / l) ^ (-alphaExp ε) / G) * X - 1 / (2 * X) * (alphaExp ε * ((N / l) ^ (-alphaExp ε) / G) * Z) =
      alphaExp ε * l ^ alphaExp ε * (N ^ (-alphaExp ε) / G * X) *
        (1 - l ^ 3 * (N ^ (-alphaExp ε) / G * X) ^ 2 / (2 * ((1 : ℝ) ^ (-alphaExp ε) / G) ^ 2) * (N ^ ε / X ^ (2 * 2) * ((N / l) ^ 3 * Z))) := by
  have e1 : (N / l) ^ (-alphaExp ε) = N ^ (-alphaExp ε) * l ^ alphaExp ε := by
    rw [Real.div_rpow hN.le hl.le, Real.rpow_neg hl.le, div_inv_eq_mul]
  have e2 : (N ^ (-alphaExp ε)) ^ 2 * N ^ ε * N ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_natCast N 3, ← Real.rpow_add hN, ← Real.rpow_add hN]
    rw [show -alphaExp ε * ((2 : ℕ) : ℝ) + ε + ((3 : ℕ) : ℝ) = 0 by unfold alphaExp; push_cast; ring, Real.rpow_zero]
  rw [e1, Real.one_rpow]
  generalize N ^ (-alphaExp ε) = u at *
  generalize N ^ ε = v at *
  generalize l ^ alphaExp ε = w at *
  have e3 : l ^ 3 * (u / G * X) ^ 2 / (2 * (1 / G) ^ 2) * (v / X ^ (2 * 2) * ((N / l) ^ 3 * Z)) = (u ^ 2 * v * N ^ 3) * (Z / (2 * X ^ 2)) := by
    field_simp
    ring
  rw [e3, e2]
  field_simp

variable {ε : ℝ} {g : ℝ≥0∞} {lam N : ℝ}

/-- e.therm.explicit with `r = N/ℓ` in units of `N`. -/
private theorem response_eq (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (hgb : IsFerroParam g (-lam)) (hN : 0 < N) (hχ : cutSusceptibility ε g lam N < ⊤) {l : ℝ} (hl : 0 < l) :
    response ε g lam N (N / l) = alphaExp ε * l ^ alphaExp ε * runningMass ε g lam N * (1 - l ^ 3 * runningMass ε g lam N ^ 2 / (2 * cutMass ε 1 ^ 2) *
      ∑' x : PinnedFamily Site (2 * 2), shapeWeight ε g lam N x.1 * ((N / l) ^ 3 * smoothingKernel (N / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4)))) := by
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
  have hX := (shapeSeries ε g lam N ⟨h0.le, h1, hgb⟩ hN hχ).chi_pos
  have e1 := (responseFormula ε ⟨h0.le, h1⟩ g lam hgb (N / l) N (div_pos hN hl) hN hχ).2
  have e2 : (∑' p : PinnedFamily Site 2 × Site × Site,
      flowKernel ε (N / l) (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam N 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2)) =
      alphaExp ε * cutMass ε (N / l) * ∑' x : PinnedFamily Site (2 * 2), InsertionResponse.wKer (N / l) x.1 * signedCumulant (cutLaw ε g lam N 0) x.1 := by
    rw [← (InsertionResponse.attachEquiv (n := 1) le_rfl).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [InsertionResponse.wKer_attach, InsertionResponse.signedCumulant_attach, flowKernel]
    ring
  have e3 : (∑' x : PinnedFamily Site (2 * 2), shapeWeight ε g lam N x.1 * ((N / l) ^ 3 * smoothingKernel (N / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4)))) =
      N ^ ε / cutChi ε g lam N ^ (2 * 2) * ((N / l) ^ 3 * ∑' x : PinnedFamily Site (2 * 2), InsertionResponse.wKer (N / l) x.1 * signedCumulant (cutLaw ε g lam N 0) x.1) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [shapeWeight_fin, runningShape_two_exponent, InsertionResponse.wKer]
    ring
  rw [e1, e2, e3]
  exact power_identity hN hl hX hG

/-- The sum over the lattice configurations is close to the integral of `pairHeat`. -/
private theorem abs_sum_sub_le {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → ∀ x : Site, |r ^ 3 * smoothingKernel r x - spaceHeatKernel 1 (scaledSite r x)| ≤ C * r⁻¹ ^ 2 * Real.exp (-‖scaledSite r x‖))
    (hC0 : 0 ≤ C) (H : ShapeSeriesConverge ε g lam N) (hN : 0 < N) {l : ℝ} (hl : 0 < l) (hlN : l ≤ N) (hi : Integrable (pairHeat l) (runningShape ε g lam N 2))
    (hi1 : Integrable (fun _ => (1 : ℝ)) (runningShape ε g lam N 2)) :
    |(∑' x : PinnedFamily Site (2 * 2), shapeWeight ε g lam N x.1 * ((N / l) ^ 3 * smoothingKernel (N / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4)))) -
      ∫ z, pairHeat l z ∂runningShape ε g lam N 2| ≤ C * (l / N) ^ 2 * ∫ _, (1 : ℝ) ∂runningShape ε g lam N 2 := by
  have h1 := CutoffData.hasSum_shape H hN (n := 2) (by norm_num) (continuous_pairHeat l) hi
  have h2 := CutoffData.hasSum_shape H hN (n := 2) (by norm_num) continuous_const hi1
  simp only [mul_one] at h2
  have hw : ∀ x : PinnedFamily Site (2 * 2), 0 ≤ shapeWeight ε g lam N x.1 := fun x => by
    rw [shapeWeight_fin]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hN.le _) (pow_nonneg H.chi_pos.le _)) ((H.shape 2 (by norm_num)).1 x.1)
  have hr : 1 ≤ N / l := (one_le_div hl).2 hlN
  have hd : ∀ x : PinnedFamily Site (2 * 2), ‖shapeWeight ε g lam N x.1 * ((N / l) ^ 3 * smoothingKernel (N / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4))) -
      shapeWeight ε g lam N x.1 * pairHeat l fun i => scaledSite N (x.1 i)‖ ≤ C * (l / N) ^ 2 * shapeWeight ε g lam N x.1 := by
    intro x
    have e : l • (scaledSite N (x.1 (2 : Fin 4)) - scaledSite N (x.1 (3 : Fin 4))) = scaledSite (N / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4)) := by
      rw [← LatticeOps.scaledSite_sub, scaledSite, scaledSite, smul_smul, inv_div, div_eq_mul_inv]
    have h3 := (hC (N / l) hr (x.1 (2 : Fin 4) - x.1 (3 : Fin 4))).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))))
    rw [pairHeat, e, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x), mul_comm]
    rw [inv_div] at h3
    exact mul_le_mul_of_nonneg_right h3 (hw x)
  have h4 : Summable fun x : PinnedFamily Site (2 * 2) => shapeWeight ε g lam N x.1 * ((N / l) ^ 3 * smoothingKernel (N / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4))) -
      shapeWeight ε g lam N x.1 * pairHeat l fun i => scaledSite N (x.1 i) := Summable.of_norm_bounded (h2.summable.mul_left _) hd
  have h5 := (h4.add h1.summable).congr fun x => (sub_add_cancel _ _)
  rw [← h1.tsum_eq, ← h5.tsum_sub h1.summable, ← h2.tsum_eq, ← tsum_mul_left]
  exact tsum_of_norm_bounded (h2.summable.mul_left _).hasSum hd

/-- **The response over a fixed ratio converges** (line 5277): Step 1 for the sequences of Proposition 10.1. -/
theorem tendsto_response (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) {g : ℕ → ℝ≥0∞} {lam N : ℕ → ℝ} (hgb : ∀ k, IsFerroParam (g k) (-lam k)) (hN : Tendsto N atTop atTop)
    (hχ : ∀ᶠ k in atTop, cutSusceptibility ε (g k) (lam k) (N k) < ⊤) (hy : Tendsto (fun k => runningMass ε (g k) (lam k) (N k)) atTop (𝓝 (fixedMass ε)))
    (hs : ConvergesPolynomially (fun k => runningShape ε (g k) (lam k) (N k) 2) (fixedShape ε 2)) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => response ε (g k) (lam k) (N k) (N k / l)) atTop (𝓝 (thetaStar ε l)) := by
  obtain ⟨C, hC0, hC⟩ := LocalLimit.exists_scaled_pointwise
  obtain ⟨-, i1, t1⟩ := hs (pairHeat l) (continuous_pairHeat l) ⟨_, 0, fun z => by rw [pow_zero, mul_one]; exact abs_pairHeat_le l z⟩
  obtain ⟨-, i2, t2⟩ := hs (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩
  have t3 : Tendsto (fun k => l / N k) atTop (𝓝 0) := hN.const_div_atTop l
  have t4 := (((t3.pow 2).const_mul C).mul t2)
  rw [zero_pow two_ne_zero, mul_zero, zero_mul] at t4
  have t5 : Tendsto (fun k => (∑' x : PinnedFamily Site (2 * 2), shapeWeight ε (g k) (lam k) (N k) x.1 *
      ((N k / l) ^ 3 * smoothingKernel (N k / l) (x.1 (2 : Fin 4) - x.1 (3 : Fin 4)))) - ∫ z, pairHeat l z ∂runningShape ε (g k) (lam k) (N k) 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t4
    filter_upwards [hχ, i1, i2, hN.eventually_ge_atTop l] with k k1 k2 k3 k4
    have hNk := hl.trans_le k4
    exact abs_sum_sub_le hC hC0.le (shapeSeries ε (g k) (lam k) (N k) ⟨h0.le, h1, hgb k⟩ hNk k1) hNk hl k4 k2 k3
  have t6 := t5.add t1
  simp only [sub_add_cancel, zero_add] at t6
  refine ((hy.const_mul (alphaExp ε * l ^ alphaExp ε)).mul (tendsto_const_nhds.sub ((((hy.pow 2).const_mul (l ^ 3)).div_const (2 * cutMass ε 1 ^ 2)).mul t6))).congr' ?_
  filter_upwards [hχ, hN.eventually_ge_atTop l] with k k1 k2
  exact (response_eq h0 h1 (hgb k) (hl.trans_le k2) k1 hl).symm

end Phi44Eps.Proofs.GrowthRate
