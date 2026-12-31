module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.CostComparison.Torus

/-!
# Costs, and the rate of Step 2

Paper `paper/phi44eps.tex`, lines 7604–7611 and 7638–7647 (Proposition 18.1). `Inputs.cost_facts`: the costs are positive and finite, and `N_R ≤ C(R/r)N_r` (e.exist.crude). `Inputs.exists_rate`: the rate `κ` with
`ℓ_R(κ) = c₆R` satisfies `Γ_κ^R[v] ≤ V/32` (e.exist.small) and `𝒟_R(U_v) ≤ CV/(R^α N_R)` (e.exist.energy).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {c₁ c₅ A C Rmax r R κ : ℝ} {M : ObsModel}

/-- The response is at most `ℓ_R(κ)^α |b|²`: its kernel is nonnegative with the row sums `ℓ_R(κ)^α` (line 7642; the private lemma of `S17/Induction/Corollary`). -/
theorem response_le_sqNorm (hM : M.IsAdmissible) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) (b : M.Fld) : M.response (.ofReal R) 0 κ b b ≤ M.length (.ofReal R) κ ^ M.α * sqNorm b := by
  have hR' := ENNReal.ofReal_le_ofReal hR
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith [hM.s₀_pos]) (0 : M.Fld)
  obtain ⟨hform, hps, _⟩ := responseBilinear M hM (.ofReal R) 0 hb κ hκ
  let S := M.responseMat (.ofReal R) 0 κ
  have hS : S.IsSymm := hps.isHermitian.isSymm
  have h0 (x y : TorusSite M.N) : 0 ≤ S x y := (obsOrderSigns M hM (.ofReal R) 0 ⟨hb, hR'⟩ κ hκ).2 x y |>.1
  obtain ⟨_, hlen, hrow, _⟩ := lengthSlopes M hM (.ofReal R) hR' κ hκ
  have hrows (x : TorusSite M.N) : ∑ y, S x y = M.length (.ofReal R) κ ^ M.α := (hrow x).symm.trans hlen.symm
  have h1 : b ⬝ᵥ (S *ᵥ b) ≤ ∑ x, ∑ y, (S x y * b x ^ 2 / 2 + S x y * b y ^ 2 / 2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    nlinarith only [mul_nonneg (h0 x y) (sq_nonneg (b x - b y))]
  have h2 : ∑ x, ∑ y, S x y * b y ^ 2 / 2 = ∑ x, ∑ y, S x y * b x ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hS.apply]
  rw [hform]
  refine h1.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib, sqNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← hrows x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `ā_R(ℓ_R(κ)) = a_R(κ) = 1/(κ ℓ_R(κ)^α)`. -/
theorem invMobAt_length (hM : M.IsAdmissible) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) :
    M.invMobAt (.ofReal R) (M.length (.ofReal R) κ) = M.invMob (.ofReal R) κ ∧ M.invMob (.ofReal R) κ = (κ * M.length (.ofReal R) κ ^ M.α)⁻¹ ∧ 1 ≤ M.invMob (.ofReal R) κ := by
  have hR' := ENNReal.ofReal_le_ofReal hR
  obtain ⟨-, -, -, h1, h2, -⟩ := lengthSlopes M hM (.ofReal R) hR' κ hκ
  refine ⟨?_, h2, h1⟩
  rw [ObsModel.invMobAt, (lengthBijection M hM (.ofReal R) hR').2.2.1 κ hκ]

namespace Inputs

variable (I : Inputs c₁ c₅ A C M Rmax)

include I

theorem one_le : 1 ≤ C := I.obs.one_le.trans I.le

/-- **The costs are positive and finite, and grow slowly** (e.exist.crude, line 7608). -/
theorem cost_facts (hr : 4 * M.s₀ ≤ r) (hrR : r ≤ R) (hR : C * R ≤ Rmax) : M.cost r ≠ ⊤ ∧ 0 < (M.cost r).toReal ∧ (M.cost R).toReal ≤ A * (R / r) * (M.cost r).toReal := by
  have hs := I.obs.adm.s₀_pos
  have hr0 : 0 < r := by linarith
  have hC := I.one_le
  have hRm : R ≤ Rmax := (le_mul_of_one_le_left (by linarith) hC).trans hR
  have hCr : C * r ≤ Rmax := (mul_le_mul_of_nonneg_left hrR (by linarith)).trans hR
  obtain ⟨h1, h2⟩ := I.obs.growth r R hr hrR hRm
  obtain ⟨h3, -, h4⟩ := I.junction r Rmax hr hCr le_rfl
  have h5 := (CostCompare.invMobAt_bounds I.obs.adm (hr.trans (hrR.trans hRm)) h3 h3 le_rfl).1
  have h6 : M.cost r ≠ 0 := by
    intro h7
    rw [h7, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h4
    linarith
  refine ⟨h2.ne, ENNReal.toReal_pos h6 h2.ne, ?_⟩
  have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.ne) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by linarith [I.obs.one_le]) (div_nonneg (by linarith) hr0.le))] at h8

/-- **The rate of Step 2** (lines 7638–7647): `ℓ_R(κ) = c₆R` with `c₆ = 1/(32C²)`. -/
theorem exists_rate (hR4 : 4 * M.s₀ ≤ R / (32 * C ^ 2)) (hR : C * R ≤ Rmax) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ M.θ ∧ M.response (.ofReal R) 0 κ (farWave M.N R) (farWave M.N R) ≤ farVar M R / 32 ∧
    κ * M.response (.ofReal R) 0 κ (farWave M.N R) (farWave M.N R) * (R ^ M.α * (M.cost R).toReal) ≤ 32 * C ^ 6 * farVar M R := by
  have hM := I.obs.adm
  have hs := hM.s₀_pos
  have hC := I.one_le
  have hC0 : 0 < C := one_pos.trans_le hC
  have hA1 := I.obs.one_le
  have hA : 0 < A := one_pos.trans_le hA1
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (32 * C ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  have e1 : c * C ^ 2 = 1 / 32 := by rw [hc]; field_simp
  have hcC : c * C ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_pos hc0 hC0).le]
  have hc1 : c ≤ 1 := by nlinarith
  have e2 : R / (32 * C ^ 2) = c * R := by rw [hc]; ring
  rw [e2] at hR4
  have hR0 : 0 < R := pos_of_mul_pos_right (by linarith) hc0.le
  have hcR : c * R ≤ R := mul_le_of_le_one_left hR0.le hc1
  have hR4' : 4 * M.s₀ ≤ R := hR4.trans hcR
  have hRm : R ≤ Rmax := (le_mul_of_one_le_left hR0.le hC).trans hR
  have hAR : A * R ≤ Rmax := (mul_le_mul_of_nonneg_right I.le hR0.le).trans hR
  obtain ⟨⟨-, κ, hκ, hℓ⟩, h2, -⟩ := I.junction (c * R) R hR4 (by nlinarith) hRm
  obtain ⟨f1, f2, f3⟩ := invMobAt_length hM hR4' hκ
  rw [hℓ] at f1 f2
  rw [f1] at h2
  obtain ⟨-, n1, -⟩ := I.cost_facts hR4' le_rfl hR
  obtain ⟨g0, g1, g2⟩ := I.cost_facts hR4 hcR hR
  have hθ := (lengthSlopes M hM (.ofReal R) (ENNReal.ofReal_le_ofReal hR4') κ hκ).2.2.2.2.2.2.2.2.2.2 (by rw [hℓ]; exact hR4)
  obtain ⟨hV, -, -, hv⟩ := I.obs.wave_size hR4' hAR
  have hα := (GoodRate.alpha_mem hM).1
  have hn : 0 ≤ sqNorm (farWave M.N R) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΓ := response_le_sqNorm hM hR4' hκ (farWave M.N R)
  rw [hℓ] at hΓ
  have hΓ' : (c * R) ^ M.α * sqNorm (farWave M.N R) ≤ c * A ^ 2 * farVar M R := by
    have a1 : c ^ M.α ≤ c := (Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (show (1 : ℝ) ≤ M.α by linarith)).trans_eq (Real.rpow_one c)
    rw [Real.mul_rpow hc0.le hR0.le, mul_assoc, mul_assoc]
    exact mul_le_mul a1 hv (mul_nonneg (Real.rpow_nonneg hR0.le _) hn) hc0.le
  have hAC : A ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hA.le I.le 2
  refine ⟨κ, hκ, hθ.1.trans hθ.2, ?_, ?_⟩
  · refine (hΓ.trans hΓ').trans ?_
    have a1 : c * A ^ 2 ≤ 1 / 32 := e1 ▸ mul_le_mul_of_nonneg_left hAC hc0.le
    calc _ ≤ 1 / 32 * farVar M R := mul_le_mul_of_nonneg_right a1 hV.le
      _ = _ := by ring
  · have hcRα := Real.rpow_pos_of_pos (mul_pos hc0 hR0) M.α
    have hRα := Real.rpow_pos_of_pos hR0 M.α
    -- `N_R ≤ C a_R(κ)`
    have a1 : (M.cost (c * R)).toReal ≤ C * M.invMob (.ofReal R) κ := by
      have a2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC0.le (by linarith))] at a2
    have a3 : (M.cost R).toReal ≤ A * (32 * C ^ 2) * (C * M.invMob (.ofReal R) κ) := by
      have a4 : R / (c * R) = 32 * C ^ 2 := by
        rw [hc]
        field_simp
      rw [a4] at g2
      exact g2.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
    have a5 : κ * (c * R) ^ M.α * M.invMob (.ofReal R) κ = 1 := by
      rw [f2]
      exact mul_inv_cancel₀ (mul_pos hκ hcRα).ne'
    calc _ ≤ κ * ((c * R) ^ M.α * sqNorm (farWave M.N R)) * (R ^ M.α * (A * (32 * C ^ 2) * (C * M.invMob (.ofReal R) κ))) := by gcongr
      _ = (κ * (c * R) ^ M.α * M.invMob (.ofReal R) κ) * (32 * A * C ^ 3 * (R ^ M.α * sqNorm (farWave M.N R))) := by ring
      _ ≤ 1 * (32 * A * C ^ 3 * (A ^ 2 * farVar M R)) := by
        rw [a5]
        gcongr
      _ = 32 * C ^ 3 * farVar M R * A ^ 3 := by ring
      _ ≤ 32 * C ^ 3 * farVar M R * C ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le I.le 3) (by positivity)
      _ = _ := by ring

end Inputs

end Phi44Eps.Proofs.BlockCostProof
