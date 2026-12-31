module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.Cutoff
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.FastEnergy
import Phi44Eps.Proofs.S18A.Block.Means
import Phi44Eps.Proofs.S18A.Block.Pairing
import Phi44Eps.Proofs.S18A.Block.Rates
import Phi44Eps.Proofs.S18A.Block.SmallRate
import Phi44Eps.Proofs.S18A.CostComparison.Torus
import Phi44Eps.Proofs.S18A.Diffusion.Prediction

/-!
# The energy of a cut-off function with a large pairing with the prediction

Paper `paper/phi44eps.tex`, lines 7684–7712 (Step 3 of the proof of Proposition 18.1). `exists_energy_lower`: if the gradient of `w` vanishes for `ς_{r,0} ≥ 2l` and `E_R[f(h_r) w(h_r)] ≥ V/20`, then
`e^{-αK} (N_r/N_R) V ≤ C l (1+K)¹² 𝒬(w)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

/-- The last display of Step 3, as an inequality between numbers. Here `ρ = r^α`, `ρ' = R^α`, `N = N_r`, `N' = N_R`, `a = a_R(κ)`, `b = ā_R(r)`, `s = |v|_*²`, `L = (1+K)¹²`. -/
private theorem solve_scalar {A B C D c₅ κ V ρ ρ' N N' a b s L l Q : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hBC : B ≤ C) (hD : 0 < D) (hc : 0 < c₅) (hV : 0 < V) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hN : 0 < N)
    (hN' : 0 < N') (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hL : 0 ≤ L) (hl : 1 ≤ l) (hQ : 0 ≤ Q) (hκ : κ = c₅ / (ρ' * N')) (h1 : a⁻¹ ≤ κ * (A * ρ')) (h2 : N ≤ C * b) (h3 : ρ' * s ≤ D * V)
    (h : (κ * (1 / 40 * V)) ^ 2 ≤ Q * (A * ρ⁻¹ * √(2 * l) * (B * L * s / (a * b)))) : ρ / ρ' * (N / N') * V ≤ 3200 * A ^ 2 * C ^ 2 * D / c₅ * (l * L) * Q := by
  have hκ0 : 0 < κ := hκ ▸ by positivity
  have hC : 0 < C := pos_of_mul_pos_left (hN.trans_le h2) hb.le
  have e1 : b⁻¹ ≤ C / N := by
    rw [inv_le_comm₀ hb (by positivity), inv_div, div_le_iff₀ hC]
    linarith
  have e2 : √(2 * l) ≤ 2 * l := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have e3 : B * L * s / (a * b) ≤ C * L * (D * V) * (κ * A) * (C / N) := by
    calc _ = B * L * s * a⁻¹ * b⁻¹ := by field_simp
      _ ≤ C * L * s * (κ * (A * ρ')) * (C / N) := by gcongr
      _ = C * L * (ρ' * s) * (κ * A) * (C / N) := by ring
      _ ≤ _ := by gcongr
  have h4 : (κ * (1 / 40 * V)) ^ 2 ≤ Q * (A * ρ⁻¹ * (2 * l) * (C * L * (D * V) * (κ * A) * (C / N))) := h.trans (by gcongr)
  have h5 : κ * V * (κ * V) ≤ κ * V * (3200 * A ^ 2 * C ^ 2 * D * (l * L) * Q * (ρ⁻¹ / N)) := by
    calc _ = 1600 * (κ * (1 / 40 * V)) ^ 2 := by ring
      _ ≤ 1600 * (Q * (A * ρ⁻¹ * (2 * l) * (C * L * (D * V) * (κ * A) * (C / N)))) := by linarith
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  calc ρ / ρ' * (N / N') * V = ρ * N / c₅ * (κ * V) := by rw [hκ]; field_simp
    _ ≤ ρ * N / c₅ * (3200 * A ^ 2 * C ^ 2 * D * (l * L) * Q * (ρ⁻¹ / N)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by field_simp

/-- **The lower bound of the energy** (line 7712). -/
theorem exists_energy_lower {c₁ c₅ A C : ℝ} (hc : 0 < c₁) (hc' : c₁ ≤ 1 / 8) (hc5 : 0 < c₅) (hA1 : 1 ≤ A) (hAC : A ≤ C) : ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (Rmax r R l : ℝ), Inputs c₁ c₅ A C M Rmax → 4 * M.s₀ ≤ r →
    r < R → C * R ≤ Rmax → C * r ≤ R → r ≤ R / (2 * A ^ 2) → 2 * A ^ 6 * (r / R) ^ M.α ≤ (1 / 400 : ℝ) ^ 2 → 1 ≤ l →
    ∀ (w : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)), InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) w W →
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, 2 * l ≤ M.size r 0 k → (W k).ofLp = 0) → ∫ k, w k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ 1 / 8 * farVar M R →
      1 / 20 * farVar M R ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r R k * w k ∂blockObsLaw M.N M.ε M.g M.lam r R →
      (r / R) ^ M.α * ((M.cost r).toReal / (M.cost R).toReal) * farVar M R ≤
        D * (l * (1 + Real.log (R / r)) ^ 12) * ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r R := by
  obtain ⟨D, hD, Hs⟩ := exists_star_le hc hc' hA1
  have hA : 0 < A := one_pos.trans_le hA1
  have hC0 : 0 < C := by linarith
  refine ⟨3200 * A ^ 2 * C ^ 2 * D / c₅, by positivity, fun M Rmax r R l I hr hrR hR hCr hrA hδ hl w W hW hW0 hw2 hfw => ?_⟩
  have hM := I.obs.adm
  have hs0 := hM.s₀_pos
  have hsr : M.s₀ < r := by linarith
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hR4 : 4 * M.s₀ ≤ R := hr.trans hrR.le
  have hAR : A * R ≤ Rmax := (mul_le_mul_of_nonneg_right hAC hR0.le).trans hR
  have hRm := I.obs.R_le hR0.le hAR
  obtain ⟨-, hN, -⟩ := I.cost_facts hr hrR.le hR
  obtain ⟨hNt, hN', -⟩ := I.cost_facts hR4 le_rfl hR
  have hRα := Real.rpow_pos_of_pos hR0 M.α
  have hrα := Real.rpow_pos_of_pos hr0 M.α
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c₅ / (R ^ M.α * (M.cost R).toReal) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ by positivity
  have hκm : κ * (R ^ M.α * (M.cost R).toReal) = c₅ := by
    rw [hκ]
    field_simp
  have hU := slow_small I.obs hR4 hAR hNt hκ0 (by rw [hκm]; exact I.small)
  obtain ⟨hℓ1, hℓ2⟩ := length_facts I.obs hr hrR hAR hδ hκ0 hU
  obtain ⟨-, f2, f3⟩ := invMobAt_length hM hR4 hκ0
  obtain ⟨hV, -⟩ := I.obs.wave_size hR4 hAR
  have hp := fast_pairing I.obs hr hrR hAR hδ hU (Lp.memLp w) hw2 hfw
  have hv0 : 0 ≤ farWave M.N R := fun y => by
    have h1 := (I.obs.heat R (by linarith) hRm y).1
    rwa [smoothMatrix, Matrix.circulant_apply, sub_zero] at h1
  obtain ⟨B, hB0, hBC, hB⟩ := I.rate r R κ hr hrR.le hRm hκ0 (by
    rw [← hκm, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hκ0.le hRα.le), ENNReal.ofReal_toReal hNt]) (hrA.trans hℓ1) (farWave M.N R) hv0
  obtain ⟨j1, j2, -⟩ := I.junction r R hr hCr hRm
  have j3 := (CostCompare.invMobAt_bounds hM hR4 j1 j1 le_rfl).1
  have j4 : (M.cost r).toReal ≤ C * M.invMobAt (.ofReal R) r := by
    have a1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top j2
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC0.le (by linarith))] at a1
  obtain ⟨s1, s2⟩ := Hs M Rmax R I.obs hR4 hAR
  have hlog : 0 ≤ (1 + Real.log (R / r)) ^ 12 := pow_nonneg (by linarith [Real.log_nonneg ((one_le_div hr0).2 hrR.le)]) _
  have hE : 0 ≤ B * (1 + Real.log (R / r)) ^ 12 * starNormSq (c₁ / 8) R 0 (farWave M.N R) / (M.invMob (.ofReal R) κ * M.invMobAt (.ofReal R) r) :=
    div_nonneg (mul_nonneg (mul_nonneg hB0 hlog) s1) (mul_nonneg (by linarith) (by linarith))
  have hg (x : TorusSite M.N) : MemLp (fun k => M.condGrad r (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) k x) 2 (blockObsLaw M.N M.ε M.g M.lam r R) :=
    (condMean_moments hM hsr hrR (memLp_slowGrad M (.ofReal R) 0 κ (farWave M.N R) x)).1
  have hcs := cut_cauchy I.obs hr hrR (show 0 < l by linarith) hE hW0 hg hB
  rw [← pairing hM hsr hrR κ (farWave M.N R) hW] at hcs
  have hD' := (BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR).1.posSemidef
  have hQ : 0 ≤ ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r R := integral_nonneg fun k => by simpa using hD'.dotProduct_mulVec_nonneg (W k).ofLp
  have hsq := (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp hκ0.le) 2).trans hcs
  rw [Real.rpow_neg hr0.le] at hsq
  rw [Real.div_rpow hr0.le hR0.le]
  refine solve_scalar hA hB0 hBC hD hc5 hV hrα hRα hN hN' (by linarith) (by linarith) s1 hlog hl hQ hκ ?_ j4 s2 hsq
  rw [f2, inv_inv]
  exact mul_le_mul_of_nonneg_left hℓ2 hκ0.le

end Phi44Eps.Proofs.BlockCostProof
