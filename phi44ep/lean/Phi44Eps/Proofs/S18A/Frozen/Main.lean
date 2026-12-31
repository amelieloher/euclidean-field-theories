module

public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S16.Masses.Heat
import Phi44Eps.Proofs.S16.Windows.Bounds
import Phi44Eps.Proofs.S18A.Diffusion.Main
import Phi44Eps.Proofs.S18A.Frozen.Block
import Phi44Eps.Proofs.S18A.Frozen.Laplace
import Phi44Eps.Proofs.S18A.Sizes.Main
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The recursion with a frozen drift

Paper `paper/phi44eps.tex`, lines 7741–7768 (Step 1 of the proof of Proposition 18.2). On a good torus `d_r χ_r ≤ 2`, `χ_r ≤ C r^α`, `D_{r,R}(x,x) ≤ d_r K_r(0) ≤ C d_r r^{-3}` and `𝔼[f²] ≥ c R^{α-3}`. So the
error `χ_r (8 D_{r,R}(0))^{1/2} σ^{1/2} e^{jσ}` of the recursion is at most `C(K) σ^{1/2} e^{jσ} 𝔼[f²]^{1/2}`, and the integral in the static correlation is replaced by a sum.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix MatrixOrder Topology

namespace Phi44Eps.Proofs

namespace FrozenDrift

/-- The diagonal of `D_{r,R} ≤ d_r K_r`. -/
private theorem window_diag_le {M : ObsModel} (hM : M.IsAdmissible) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (x : TorusSite M.N) :
    blockWindow M.N M.ε r R x x ≤ cutMass M.ε r * torusHeatKernel M.N (r ^ 2) 0 := by
  have h1 := (obsWindowBounds M hM (r / 2) r (.ofReal R) (half_pos hr) (half_lt_self hr) (ENNReal.ofReal_le_ofReal hrR)).2.1
  have h2 := (Matrix.le_iff.1 h1).diag_nonneg (i := x)
  rw [Matrix.sub_apply, sub_nonneg, Matrix.smul_apply, smoothMatrix, Matrix.circulant_apply, sub_self, smul_eq_mul] at h2
  exact h2

/-- The comparison of the two sizes: the error is a multiple of the square root of `𝔼[f²]`. -/
private theorem size_le {d χ A C C₁ r K α F₀ c : ℝ} (hr : 0 < r) (hχ0 : 0 ≤ χ) (hA : 0 < A) (hC : 0 < C) (hC₁ : 0 < C₁) (hα : 0 ≤ α) (hK : 0 ≤ K) (hdχ : d * χ ≤ 2) (hχ : χ ≤ C * r ^ α)
    (hF : (2 * C₁)⁻¹ * (r * Real.exp K) ^ (α - 3) ≤ F₀) (hc : 1 ≤ c) (hc' : 32 * A * C * C₁ * Real.exp (3 * K) ≤ c) :
    χ * √(8 * (d * (A * r ^ (-3 : ℝ)))) ≤ c * √F₀ := by
  have hp : 0 < r ^ (-3 : ℝ) := Real.rpow_pos_of_pos hr _
  have e1 : r ^ α * r ^ (-3 : ℝ) = r ^ (α - 3) := by rw [← Real.rpow_add hr, sub_eq_add_neg]
  have e2 : r ^ (α - 3) * Real.exp (-(3 * K)) ≤ (r * Real.exp K) ^ (α - 3) := by
    rw [Real.mul_rpow hr.le (Real.exp_pos K).le, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr.le _)
    nlinarith only [mul_nonneg hK hα]
  have hF0 : 0 ≤ F₀ := le_trans (by positivity) hF
  have h1 : χ ^ 2 * (8 * (d * (A * r ^ (-3 : ℝ)))) ≤ 16 * A * C * r ^ (α - 3) := by
    calc χ ^ 2 * (8 * (d * (A * r ^ (-3 : ℝ)))) = d * χ * (χ * (8 * A * r ^ (-3 : ℝ))) := by ring
      _ ≤ 2 * (C * r ^ α * (8 * A * r ^ (-3 : ℝ))) := mul_le_mul hdχ (mul_le_mul_of_nonneg_right hχ (by positivity)) (by positivity) zero_le_two
      _ = 16 * A * C * (r ^ α * r ^ (-3 : ℝ)) := by ring
      _ = _ := by rw [e1]
  have h2 : 16 * A * C * r ^ (α - 3) = 32 * A * C * C₁ * Real.exp (3 * K) * ((2 * C₁)⁻¹ * (r ^ (α - 3) * Real.exp (-(3 * K)))) := by
    rw [Real.exp_neg]
    field_simp
    ring
  have h3 : 16 * A * C * r ^ (α - 3) ≤ c ^ 2 * F₀ := by
    rw [h2]
    refine mul_le_mul (hc'.trans (le_self_pow₀ hc two_ne_zero)) ((mul_le_mul_of_nonneg_left e2 (by positivity)).trans hF) (by positivity) (by positivity)
  calc χ * √(8 * (d * (A * r ^ (-3 : ℝ)))) = √(χ ^ 2 * (8 * (d * (A * r ^ (-3 : ℝ))))) := by rw [Real.sqrt_mul (sq_nonneg χ), Real.sqrt_sq hχ0]
    _ ≤ √(c ^ 2 * F₀) := Real.sqrt_le_sqrt (h1.trans h3)
    _ = c * √F₀ := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (by linarith only [hc])]

end FrozenDrift

open FrozenDrift

/-- **The recursion with a frozen drift** (e.exist.discrete, Step 1 of the proof of Proposition 18.2). -/
theorem frozenDriftApproximation : Phi44Eps.FrozenDriftApproximation.Stmt := fun K₀ => by
  obtain ⟨Cw, h⟩ := goodTorusBounds.exists
  obtain ⟨c, C, hc, hC, h⟩ := h K₀
  obtain ⟨δ, h⟩ := Eventually.exists h
  obtain ⟨gw, h⟩ := h.exists
  obtain ⟨A, hA, hheat⟩ := ObsMasses.exists_torusHeat_decay
  obtain ⟨c₁, C₁, hC₁, g₁, hg₁, hs⟩ := (blockSizes K₀).exists
  let D (K : ℝ) : ℝ := 1 + C₁ + 32 * A * C * C₁ * Real.exp (3 * K)
  have hD (K : ℝ) : 1 ≤ D K ∧ C₁ ≤ D K ∧ 32 * A * C * C₁ * Real.exp (3 * K) ≤ D K := by
    have h1 : 0 < 32 * A * C * C₁ * Real.exp (3 * K) := by positivity
    dsimp only [D]
    exact ⟨by linarith only [h1, hC₁], by linarith only [h1], by linarith only [hC₁]⟩
  refine ⟨2 * C₁, D, fun K => one_pos.trans_le (hD K).1, min g₁ C⁻¹, lt_min hg₁ (inv_pos.2 hC), ?_⟩
  filter_upwards [h, hs, eventually_ge_atTop (2 : ℝ)] with Rs ⟨ε₀, hε₀, H⟩ ⟨ε₁, hε₁, H₁⟩ hRs
  refine ⟨min (min (ε₀ / 2) (1 / 5)) ε₁, lt_min (lt_min (half_pos hε₀) (by norm_num)) hε₁, fun M gb Rmax hgb hM K r ω σ hK hr hRmax hω hσ hσ1 J hJ => ?_⟩
  obtain ⟨hD1, hD2, hD3⟩ := hD K
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hs₀ : 2 ≤ M.s₀ := hRs.trans hM.Rstar_le
  have hr2 : 2 ≤ r := by linarith only [hs₀, hr]
  have hr0 : 0 < r := by linarith only [hr2]
  have hsr : M.s₀ ≤ r := by linarith only [hs₀, hr]
  have hrR : r < r * Real.exp K := lt_mul_of_one_lt_right hr0 (Real.one_lt_exp_iff.2 hK0)
  have hR0 := hr0.trans hrR
  have hRm : r * Real.exp K ≤ Rmax := (le_mul_of_one_le_left hR0.le hD1).trans hRmax
  have hA' := hM.isAdmissible ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [hRs])
  have hεI : M.ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hA'.ε_nonneg, hA'.ε_le⟩
  have hε : M.ε < ε₀ := (hM.ε_le.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hε₀)
  -- the masses at the length `r`
  obtain ⟨-, -, hrow, -, -, -, hmass⟩ := (H M.ε hM.ε_pos hε M.g hA'.param.1 M.lam M.N Rmax hM.good).1 r ⟨hM.Rstar_le.trans hsr, hrR.le.trans hRm⟩
  have hdχ : cutMass M.ε r * chi M.N M.ε M.g M.lam r ≤ 2 := by
    have h1 : C * runningCoupling M.ε M.g (criticalMass M.ε M.g) r ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left ((hM.coupling_le r hsr).trans (hgb.trans (min_le_right _ _))) hC.le
      rwa [mul_inv_cancel₀ hC.ne'] at h2
    have h2 := (abs_le.1 (hmass.trans h1)).2
    rw [chi]
    linarith only [h2]
  have hG := SourceTangent.twoPoint_nonneg (N := M.N) hA'.ε_nonneg hA'.ε_le hA'.param hr0
  have hχ : chi M.N M.ε M.g M.lam r ≤ C * r ^ alphaExp M.ε := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans hrow
    exact le_mul_of_one_le_left (hG x) (Real.one_le_exp (div_nonneg (mul_nonneg hc.le (FiniteSet.torusNorm_nonneg x)) hr0.le))
  have hd : 0 < cutMass M.ε r := FreeField.cutMass_pos (by linarith only [hεI.2]) hr0
  -- the diagonal of the window
  have hheat' : torusHeatKernel M.N (r ^ 2) 0 ≤ A * r ^ (-3 : ℝ) := by
    simpa [FiniteSet.torusNorm_zero] using hheat M.N r (r ^ 2) hr2 (hrR.le.trans (hRm.trans hM.good.le_side)) (by linarith only [sq_nonneg r]) le_rfl 0
  have hS (x : TorusSite M.N) : blockWindow M.N M.ε r (r * Real.exp K) x x ≤ cutMass M.ε r * (A * r ^ (-3 : ℝ)) :=
    (window_diag_le hA' hr0 hrR.le x).trans (mul_le_mul_of_nonneg_left hheat' hd.le)
  -- the second moment of `f`
  have hα : 1 ≤ alphaExp M.ε := by
    rw [alphaExp]
    linarith only [hεI.1]
  have hM₁ : ObsSetting K₀ Rs ε₁ gb Rmax M := ⟨hM.ε_pos, hM.ε_le.trans (min_le_right _ _), hM.good, hM.Rstar_le, hM.gbar_pos, hM.coupling_le, hM.lt_Rmax⟩
  obtain ⟨-, -, -, -, hV, -, -, hE⟩ := H₁ M gb Rmax (hgb.trans (min_le_left _ _)) hM₁ r (r * Real.exp K) hr hrR.le ((mul_le_mul_of_nonneg_right hD2 hR0.le).trans hRmax)
  rw [← frozenCorr_zero M.N M.ε M.g M.lam r (r * Real.exp K) σ] at hE
  set F₀ := frozenCorr M.N M.ε M.g M.lam r (r * Real.exp K) σ 0 with hF₀
  have hratio : C₁ * (r / (r * Real.exp K)) ^ M.α ≤ 1 / 2 := by
    have e : r / (r * Real.exp K) = Real.exp (-K) := by
      rw [Real.exp_neg]
      field_simp
    have h1 : (Real.exp (-K)) ^ M.α ≤ Real.exp (-K) := by
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      have h2 : 1 ≤ M.α := hα
      nlinarith only [h2, hK0]
    have h3 : 2 * C₁ * Real.exp (-K) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos K)]
      linarith only [hK, Real.add_one_le_exp K]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left h1 hC₁.le, h3]
  have hF : (2 * C₁)⁻¹ * (r * Real.exp K) ^ (alphaExp M.ε - 3) ≤ F₀ := by
    have h0 : 0 ≤ C₁⁻¹ * (r * Real.exp K) ^ (M.α - 3) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hratio (h0.trans hV)
    have h2 : (2 * C₁)⁻¹ * (r * Real.exp K) ^ (alphaExp M.ε - 3) = 1 / 2 * (C₁⁻¹ * (r * Real.exp K) ^ (M.α - 3)) := by
      rw [mul_inv]
      simp only [ObsModel.α]
      ring
    rw [h2]
    linarith only [hE, h1, hV]
  have hF0 : 0 < F₀ := lt_of_lt_of_le (by positivity) hF
  have hsize := size_le hr0 (Finset.sum_nonneg fun x _ => hG x) hA hC hC₁ (by linarith only [hα]) hK0.le hdχ hχ hF hD1 hD3
  -- the comparison
  obtain ⟨hb1, hb2⟩ := block_bounds hεI hA'.param hr0 hrR hdχ hS
  have e0 : frozenCorr M.N M.ε M.g M.lam r (r * Real.exp K) 0 0 = F₀ := by rw [hF₀, frozenCorr_zero, frozenCorr_zero]
  rw [e0] at hb1 hb2
  have hi := ((blockDiffusionFactsSpectral M.N M.ε M.g M.lam r K hεI hA'.param hr0 hK0).2.1 ω hω).1
  have key := laplace_sub_sum_le (E := D K * √σ * Real.exp (2 * (J * σ))) hω hσ hF0 (by positivity) hi hb1 (J := J) (F := frozenCorr M.N M.ε M.g M.lam r (r * Real.exp K) σ)
    fun j hj t h1 h2 => by
      refine (hb2 σ j t hσ.le h1 h2).trans ?_
      have h3 : Real.exp (j * σ) ≤ Real.exp (2 * (J * σ)) := by
        refine Real.exp_le_exp.2 ?_
        have h4 : (j : ℝ) * σ ≤ J * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hσ.le
        have h5 : 0 ≤ (j : ℝ) * σ := by positivity
        linarith only [h4, h5]
      calc _ = chi M.N M.ε M.g M.lam r * √(8 * (cutMass M.ε r * (A * r ^ (-3 : ℝ)))) * (√F₀ * √σ * Real.exp (j * σ)) := by ring
        _ ≤ D K * √F₀ * (√F₀ * √σ * Real.exp (2 * (J * σ))) :=
          mul_le_mul hsize (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
        _ = D K * √σ * Real.exp (2 * (J * σ)) * (√F₀ * √F₀) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hF0.le]
  dsimp only
  rw [staticCorr, ← frozenCorr_zero M.N M.ε M.g M.lam r (r * Real.exp K) σ]
  exact key

end Phi44Eps.Proofs
