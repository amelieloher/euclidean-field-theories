module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.Flux.Sums
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S18A.Block.CutBlock
import Phi44Eps.Proofs.S18A.Block.Cutoff
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.Mixture
import Phi44Eps.Proofs.S18A.Block.Pairing
import Phi44Eps.Proofs.S18A.Block.Rates
import Phi44Eps.Proofs.S18A.Block.SmallRate
import Phi44Eps.Proofs.S18A.CostComparison.Torus
import Phi44Eps.Proofs.S18A.Diffusion.Prediction
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The energy of a cut-off function with a large pairing with the prediction

Paper `paper/phi44eps.tex`, lines 7672–7712 (Step 3 of the proof of Proposition 18.1). `cut_cauchy` is the inequality of Cauchy and Schwarz on the event `ς_{r,0}(h_r) ≤ 2l` (e.exist.cs). `exists_star_le` is `|v|_* ≤ C|v|`.
The two are used in `EnergyLower.lean` for the lower bound of `𝒬(w)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {c₁ A Rmax r R : ℝ} {M : ObsModel}

/-- **The inequality of Cauchy and Schwarz on the event `ς ≤ 2l`** (e.exist.cs, line 7703). -/
theorem cut_cauchy (I : ObsInputs c₁ A M Rmax) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) {l E : ℝ} (hl : 0 < l) (hE : 0 ≤ E) {W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)}
    (hW : ∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, 2 * l ≤ M.size r 0 k → (W k).ofLp = 0) {g : M.Fld → M.Fld} (hg : ∀ x, MemLp (fun k => g k x) 2 (blockObsLaw M.N M.ε M.g M.lam r R))
    (h : ∫⁻ k, .ofReal (M.size r 0 k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth r *ᵥ g k)) ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ .ofReal E) :
    (∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ g k) ∂blockObsLaw M.N M.ε M.g M.lam r R) ^ 2 ≤
      (∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r R) * (A * r ^ (-M.α) * √(2 * l) * E) := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  have hD := (BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR).1.posSemidef
  have hrα := Real.rpow_nonneg hr0.le (-M.α)
  obtain ⟨O, hO⟩ : ∃ O, O = blockObsLaw M.N M.ε M.g M.lam r R := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D, D = blockWindow M.N M.ε r R := ⟨_, rfl⟩
  have hform (w : M.Fld) : w ⬝ᵥ (D *ᵥ w) ≤ A * r ^ (-M.α) * sqNorm (M.smooth r *ᵥ w) := hDe ▸ I.form_le hr0 hrR w
  rw [← hDe] at hD ⊢
  have hW2 (x : TorusSite M.N) := memLp_coord W x
  generalize hWe : (fun k => (W k).ofLp) = w at *
  have ew (k : M.Fld) : (W k).ofLp = w k := by rw [← hWe]
  simp only [ew] at hW hW2 ⊢
  rw [← hO] at hW hg h hW2 ⊢
  have p1 (v : M.Fld) : 0 ≤ v ⬝ᵥ (D *ᵥ v) := by simpa using hD.dotProduct_mulVec_nonneg v
  have m2 : MeasurableSet {k : M.Fld | M.size r 0 k ≤ 2 * l} := measurableSet_le (sizeMeasurableSites M r 0) measurable_const
  obtain ⟨S, hS⟩ : ∃ S : Set M.Fld, S = {k : M.Fld | M.size r 0 k ≤ 2 * l} := ⟨_, rfl⟩
  rw [← hS] at m2
  have i1 := integrable_form hW2 hW2 D
  have i2 := (integrable_form hg hg D).indicator m2
  have n2 (k : M.Fld) : 0 ≤ S.indicator (fun k => g k ⬝ᵥ (D *ᵥ g k)) k := Set.indicator_nonneg (fun k _ => p1 (g k)) k
  have q1 : MemLp (fun k => √(w k ⬝ᵥ (D *ᵥ w k))) 2 O := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable i1.aestronglyMeasurable)).2 (i1.congr (.of_forall fun k => ?_))
    exact (Real.sq_sqrt (p1 _)).symm
  have q2 : MemLp (fun k => √(S.indicator (fun k => g k ⬝ᵥ (D *ᵥ g k)) k)) 2 O := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable i2.aestronglyMeasurable)).2 (i2.congr (.of_forall fun k => ?_))
    exact (Real.sq_sqrt (n2 k)).symm
  -- the second factor
  have b2 : ∫ k, S.indicator (fun k => g k ⬝ᵥ (D *ᵥ g k)) k ∂O ≤ A * r ^ (-M.α) * √(2 * l) * E := by
    have hE' : 0 ≤ A * r ^ (-M.α) * √(2 * l) := by positivity
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE' hE)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal i2 (.of_forall n2), ENNReal.ofReal_mul hE']
    refine le_trans ?_ (mul_le_mul' le_rfl h)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    rw [← ENNReal.ofReal_mul hE']
    refine ENNReal.ofReal_le_ofReal ?_
    have hsz : 0 < M.size r 0 k := zero_lt_one.trans_le (one_le_obsSize hr0.le 0 k)
    have hn : 0 ≤ sqNorm (M.smooth r *ᵥ g k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsz' := Real.rpow_nonneg hsz.le (-(1 / 2))
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk]
      have hk' : M.size r 0 k ≤ 2 * l := by rwa [hS] at hk
      have a1 : 1 ≤ √(2 * l) * M.size r 0 k ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_neg hsz.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 hsz)]
        exact Real.sqrt_le_sqrt hk'
      calc _ ≤ A * r ^ (-M.α) * sqNorm (M.smooth r *ᵥ g k) := hform _
        _ ≤ A * r ^ (-M.α) * sqNorm (M.smooth r *ᵥ g k) * (√(2 * l) * M.size r 0 k ^ (-(1 / 2) : ℝ)) := le_mul_of_one_le_right (by positivity) a1
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hk]
      positivity
  have b1 : |∫ k, w k ⬝ᵥ (D *ᵥ g k) ∂O| ≤ ∫ k, √(w k ⬝ᵥ (D *ᵥ w k)) * √(S.indicator (fun k => g k ⬝ᵥ (D *ᵥ g k)) k) ∂O := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (integrable_form hW2 hg D).abs (q1.integrable_mul q2) ?_)
    filter_upwards [hW] with k hk
    by_cases hk' : k ∈ S
    · simp only [Set.indicator_of_mem hk']
      rw [← Real.sqrt_mul (p1 _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (form_sq_le hD _ _)
    · have a1 : 2 * l ≤ M.size r 0 k := by
        rw [hS] at hk'
        exact (not_le.1 hk').le
      simp only [hk a1, zero_dotProduct, abs_zero]
      positivity
  have c1 : ∫ k, √(w k ⬝ᵥ (D *ᵥ w k)) ^ 2 ∂O = ∫ k, w k ⬝ᵥ (D *ᵥ w k) ∂O := integral_congr_ae (.of_forall fun k => Real.sq_sqrt (p1 _))
  have c2 : ∫ k, √(S.indicator (fun k => g k ⬝ᵥ (D *ᵥ g k)) k) ^ 2 ∂O = ∫ k, S.indicator (fun k => g k ⬝ᵥ (D *ᵥ g k)) k ∂O := integral_congr_ae (.of_forall fun k => Real.sq_sqrt (n2 k))
  have b3 := abs_integral_mul_le_of q1 q2 c1.le (c2.trans_le b2)
  have b4 := b1.trans ((le_abs_self _).trans b3)
  have n1 : 0 ≤ ∫ k, w k ⬝ᵥ (D *ᵥ w k) ∂O := integral_nonneg fun k => p1 _
  calc _ = |∫ k, w k ⬝ᵥ (D *ᵥ g k) ∂O| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ k, w k ⬝ᵥ (D *ᵥ w k) ∂O) * √(A * r ^ (-M.α) * √(2 * l) * E)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) b4 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt n1, Real.sq_sqrt (by positivity)]

/-- **`|v|_* ≤ C|v|`** (line 7710): `R^α |v|_*² ≤ CV`. -/
theorem exists_star_le (hc : 0 < c₁) (hc' : c₁ ≤ 1 / 8) (hA1 : 1 ≤ A) : ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (Rmax R : ℝ), ObsInputs c₁ A M Rmax → 4 * M.s₀ ≤ R → A * R ≤ Rmax →
    0 ≤ starNormSq (c₁ / 8) R 0 (farWave M.N R) ∧ R ^ M.α * starNormSq (c₁ / 8) R 0 (farWave M.N R) ≤ D * farVar M R := by
  obtain ⟨D, hD, hDs⟩ := FluxBounds.exists_sum_weight_le 0 hc (show c₁ ≤ 1 by linarith)
  have hA : 0 < A := one_pos.trans_le hA1
  refine ⟨A ^ 3 * D, by positivity, fun M Rmax R I hR4 hR => ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _), ?_⟩⟩
  have hs := I.adm.s₀_pos
  have hR0 : 0 < R := by linarith
  have hRm := I.R_le hR0.le hR
  have hR3 := Real.rpow_pos_of_pos hR0 (-3)
  have hRα := Real.rpow_pos_of_pos hR0 M.α
  have h1 (y : TorusSite M.N) : Real.exp (2 * (c₁ / 8) * torusNorm (y - 0) / R) * farWave M.N R y ^ 2 ≤ (A * R ^ (-3 : ℝ)) ^ 2 * ((1 + torusNorm (y - 0) / R) ^ 0 * Real.exp (-(c₁ * (torusNorm (y - 0) / R)))) := by
    have a1 := I.heat R (by linarith) hRm y
    rw [smoothMatrix, Matrix.circulant_apply, sub_zero] at a1
    have a2 : farWave M.N R y ^ 2 ≤ (A * R ^ (-3 : ℝ) * decayWeight (4 * c₁) R y) ^ 2 := pow_le_pow_left₀ a1.1 a1.2 2
    have a3 : 0 ≤ torusNorm y / R := div_nonneg (FiniteSet.torusNorm_nonneg y) hR0.le
    rw [sub_zero, pow_zero, one_mul]
    calc _ ≤ Real.exp (2 * (c₁ / 8) * torusNorm y / R) * (A * R ^ (-3 : ℝ) * decayWeight (4 * c₁) R y) ^ 2 := mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le
      _ = (A * R ^ (-3 : ℝ)) ^ 2 * (Real.exp (2 * (c₁ / 8) * torusNorm y / R) * Real.exp (-(4 * c₁ * torusNorm y / R)) ^ 2) := by rw [decayWeight]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, mul_div_assoc, mul_div_assoc]
        push_cast
        nlinarith [mul_nonneg hc.le a3]
  have h2 : starNormSq (c₁ / 8) R 0 (farWave M.N R) ≤ (A * R ^ (-3 : ℝ)) ^ 2 * (D * R ^ 3) := by
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hDs M.N R 0 (by linarith [I.two_le])) (by positivity)
  have e1 : R ^ (-3 : ℝ) * R ^ 3 = 1 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR0.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have e2 : R ^ (M.α - 3) = R ^ M.α * R ^ (-3 : ℝ) := by rw [← Real.rpow_add hR0, sub_eq_add_neg]
  have h3 := (I.sizes R R hR4 le_rfl hR).2.2.2.1
  calc _ ≤ R ^ M.α * ((A * R ^ (-3 : ℝ)) ^ 2 * (D * R ^ 3)) := mul_le_mul_of_nonneg_left h2 hRα.le
    _ = A ^ 2 * D * (R ^ M.α * R ^ (-3 : ℝ)) * (R ^ (-3 : ℝ) * R ^ 3) := by ring
    _ = A ^ 2 * D * R ^ (M.α - 3) := by rw [e1, e2, mul_one]
    _ ≤ A ^ 2 * D * (A * farVar M R) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.BlockCostProof
