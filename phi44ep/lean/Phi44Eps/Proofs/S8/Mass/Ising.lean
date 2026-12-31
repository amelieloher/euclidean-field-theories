module

public import Phi44Eps.Statements.S8.ResponseStatements
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Bonds.Bounds
import Phi44Eps.Proofs.S8.Mass.Average
import Phi44Eps.Proofs.S8.Mass.Compare
import Phi44Eps.Proofs.S8.Mass.IsingDerivative
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Insertion and bare mass for the Ising model

Paper `paper/phi44eps.tex`, line 2360, Lemma 8.2(ii), and Step 2 of its proof (lines 2383–2389): `b ∂_b log χ_R = 1 + ∂_{J_R} log χ_R`, and the bounds e.crit.kernels.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace InsertionMass

/-- `∑ J_R 𝒯 ≤ C θ_{R_*,R} χ_R + χ_R ∫ θ_{r,R} dr/r`: the second bound of e.crit.kernels, summed against `𝒯`. -/
private theorem exists_bond_sum_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (ε lam R : ℝ), IsFlowParam ε ⊤ lam → R₀ ≤ R → cutSusceptibility ε ⊤ lam R < ⊤ → 0 < cutChi ε ⊤ lam R →
    ∑' i, bondKernel ε R i * pairSum ε ⊤ lam R i ≤ (A * response ε ⊤ lam R R₀ + ∫ r in R₀..R, response ε ⊤ lam R r / r) * cutChi ε ⊤ lam R := by
  obtain ⟨c, hc, D, hd⟩ := exists_cutMass_bounds hR₀
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  obtain ⟨C, hC⟩ := bondKernelBounds R₀ hR0
  refine ⟨|C| / c, by positivity, fun ε lam R hp hR hχ hX => ?_⟩
  have hR1 := hR0.trans_le hR
  have hε := range hp
  have hT := pairSum_nonneg hp hR1 hχ
  have hJ := isInteractionKernel_bondKernel hε hR1
  obtain ⟨hJT, -⟩ := insertedChi_eq_sum hp hR1 hχ (bondKernel_nonneg hε hR1) hJ.1 hJ.2.2
  have h1 := ((hasSum_response hp hR0 hR1 hχ hX).mul_left (|C| / c)).add (response_average hp hR₀ hR hχ hX).2
  refine (hasSum_le (fun i => ?_) hJT.hasSum h1).trans_eq (by ring)
  by_cases hi : i = 0
  · rw [hi, pairSum_zero_ising hp hR1 hχ]
    simp only [mul_zero, add_zero, le_refl]
  · have hk : 0 ≤ smoothingKernel R₀ i := Kernels.heatKernel_nonneg (sq_nonneg R₀) i
    have h2 : C * smoothingKernel R₀ i ≤ |C| / c * flowKernel ε R₀ i := by
      have h3 : c ≤ alphaExp ε * cutMass ε R₀ :=
        (hd ε hε).1.trans (le_mul_of_one_le_left (cutMass_nonneg hε hR0) (by unfold alphaExp; linarith only [hε.1]))
      calc C * smoothingKernel R₀ i ≤ |C| * smoothingKernel R₀ i := mul_le_mul_of_nonneg_right (le_abs_self C) hk
        _ = |C| / c * (c * smoothingKernel R₀ i) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hk) (by positivity)
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (((hC ε hε R i hi).2 hR).2.trans (add_le_add h2 le_rfl)) (hT i)

end InsertionMass

open InsertionMass

/-- **Lemma 8.2(ii), Insertion and bare mass** (line 2360, e.crit.ising). -/
theorem insertionAndMassIsing : Phi44Eps.InsertionAndMass.partIsing.Stmt := by
  filter_upwards [responseLowerBound] with Cw ⟨_, _, C₁, h⟩
  refine (h.and (forStaticConstants_bounds Cw (δ₀ := 1) one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ ⟨⟨εs, hεs, h1⟩, _, _, hK⟩ => ?_
  obtain ⟨B, hB, hθ⟩ := exists_response_le hK C₁
  obtain ⟨A, hA, hS⟩ := exists_bond_sum_le hK
  refine ⟨B⁻¹, by positivity, 1 + A, min εs (1 / 10), lt_min hεs (by norm_num), fun ε h0 hε lam hlam R hR hw => ?_⟩
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hε1 := (hε.trans_le (min_le_right _ _)).le
  have hp : IsFlowParam ε ⊤ lam := ⟨h0, hε1, hgb⟩
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  have hR0 : 0 < R := hK0.trans_le hR
  have hχ := (hw R ⟨hR, le_rfl⟩).chi_lt_top
  obtain ⟨hI, -, -, -, hu⟩ := h1 ε h0 (hε.trans_le (min_le_left _ _)) ⊤ lam hgb K.Rstar R le_rfl hR hw
  have hX := hI.chi_pos
  have hd := hasDerivAt_ising (range hp) hlam hR0 hχ
  have hpos (r : ℝ) (hr : 0 < r) : 0 ≤ response ε ⊤ lam R r :=
    div_nonneg (insertionDerivatives ε ⟨h0, hε1⟩ ⊤ lam hgb r R hr hR0 hχ).2.1.le hX.le
  refine ⟨fun r hr => (insertionDerivatives ε ⟨h0, hε1⟩ ⊤ lam hgb r R (hK0.trans_le hr.1) hR0 hχ).1, hd.differentiableAt, (response_average hp hK hR hχ hX).1, ?_⟩
  rw [(hd.log hX.ne').deriv, ← mul_div_assoc, mul_inv_cancel_left₀ hlam.ne]
  constructor
  · have h2 := hθ ε ⊤ lam R hp hR hχ hX hu
    rw [pairSum_zero_ising hp hR0 hχ, zero_add] at h2
    rw [le_div_iff₀ hX, mul_assoc, inv_mul_le_iff₀ hB]
    exact h2
  · have h3 := hS ε lam R hp hR hχ hX
    have h4 : 0 ≤ ∫ r in K.Rstar..R, response ε ⊤ lam R r / r :=
      intervalIntegral.integral_nonneg hR fun r hr => div_nonneg (hpos r (hK0.trans_le hr.1)) (hK0.trans_le hr.1).le
    have h5 := hpos K.Rstar hK0
    rw [div_le_iff₀ hX]
    generalize ∫ r in K.Rstar..R, response ε ⊤ lam R r / r = I at h3 h4 ⊢
    have h6 : cutChi ε ⊤ lam R + (A * response ε ⊤ lam R K.Rstar + I) * cutChi ε ⊤ lam R ≤ (1 + A) * (1 + response ε ⊤ lam R K.Rstar + I) * cutChi ε ⊤ lam R := by
      rw [← one_add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hX.le
      have h7 := mul_nonneg hA h4
      linarith only [hA, h5, h7]
    linarith only [h3, h6]

end Phi44Eps.Proofs
