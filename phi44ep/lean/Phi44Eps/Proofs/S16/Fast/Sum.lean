module

public import Phi44Eps.Proofs.S16.Fast.Inputs
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Cost.Kernel
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# Elementary facts for the sum over the sites

Paper `paper/phi44eps.tex`, lines 6279, 6756 and 6789–6798: `ℓ^{-α} ≤ θ` for `ℓ ≥ 4s₀`; `|K_ρ^{1/2}u| ≤ |u|`; the slow part of `K_ρ^{1/2}u` is the sum of the slow parts of the sites; and Schur's bound for a
symmetric kernel that is at most the geometric mean of `q e_ρ` and of the variances (`schur_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.FastPart

variable {M : ObsModel}

/-- `Γ(1 - α/2) ≤ 4^α` (line 6279). -/
private theorem gamma_le (hM : M.IsAdmissible) : Real.Gamma (1 - alphaExp M.ε / 2) ≤ 4 ^ M.α := by
  have h1 := hM.ε_nonneg
  have h2 := hM.ε_le
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - alphaExp M.ε / 2 := ⟨_, rfl⟩
  have hx1 : 1 / 5 ≤ x := by rw [hx, alphaExp]; linarith only [h2]
  have hx2 : x ≤ 1 := by rw [hx, alphaExp]; linarith only [h1]
  have hx0 : 0 < x := by linarith only [hx1]
  have h3 : Real.Gamma (x + 1) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos) (sub_nonneg.2 hx2) hx0.le (sub_add_cancel 1 x)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
    calc Real.Gamma (x + 1) = Real.Gamma ((1 - x) * 1 + x * 2) := by ring_nf
      _ ≤ 1 := by linarith only [h]
  rw [Real.Gamma_add_one hx0.ne'] at h3
  have h4 : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have h5 : Real.Gamma x ≤ 5 := by nlinarith only [h3, h4, hx1]
  have h6 : (8 : ℝ) ≤ 4 ^ M.α := by
    calc (8 : ℝ) = 4 ^ (3 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ 4 ^ M.α := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [ObsModel.α, alphaExp]; linarith only [h1])
  rw [← hx]
  linarith only [h5, h6]

/-- `κ ≤ ℓ^{-α} ≤ θ` for `κ = 1/(aℓ^α)` and `ℓ ≥ 4s₀` (line 6755). -/
theorem rate_le_θ (hM : M.IsAdmissible) {ℓ a : ℝ} (hℓ : 4 * M.s₀ ≤ ℓ) (ha : 1 ≤ a) : 1 / (a * ℓ ^ M.α) ≤ M.θ := by
  have h0 := hM.s₀_pos
  have hℓ0 : 0 < ℓ := by linarith
  have hα := ObsSlopes.α_pos hM
  have hp := Real.rpow_pos_of_pos hℓ0 M.α
  have hG : 0 < Real.Gamma (1 - alphaExp M.ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith only [hM.ε_le])
  calc 1 / (a * ℓ ^ M.α) ≤ (ℓ ^ M.α)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hp (le_mul_of_one_le_left hp.le ha)
    _ = ℓ ^ (-M.α) := (Real.rpow_neg hℓ0.le _).symm
    _ ≤ (4 * M.s₀) ^ (-M.α) := Real.rpow_le_rpow_of_nonpos (by positivity) hℓ (neg_nonpos.2 hα.le)
    _ = M.s₀ ^ (-M.α) / 4 ^ M.α := by rw [Real.mul_rpow (by norm_num) h0.le, Real.rpow_neg (by norm_num), div_eq_inv_mul]
    _ ≤ M.s₀ ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2) := div_le_div_of_nonneg_left (Real.rpow_nonneg h0.le _) hG (gamma_le hM)

/-- `|K_ρ^{1/2}u| ≤ |u|`. -/
theorem sqNorm_smooth_le (M : ObsModel) (ρ : ℝ) (u : M.Fld) : sqNorm (M.smooth ρ *ᵥ u) ≤ sqNorm u := by
  have e (w : M.Fld) : sqNorm w = w ⬝ᵥ w := Finset.sum_congr rfl fun x _ => sq _
  have hK : M.smooth ρ * M.smooth ρ = smoothMatrix M.N ρ := by rw [← MobilityBounds.heat_half, MobilityBounds.heat_mul, add_halves, MobilityBounds.heat_sq]
  have h2 := (Matrix.le_iff.1 (Mobility.smoothMatrix_le_one (N := M.N) ρ)).dotProduct_mulVec_nonneg u
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg] at h2
  rwa [e, e, SmoothGrad.smooth_dotProduct, Matrix.mulVec_mulVec, hK]

/-- `U_v = ∑_z u(z) Ũ_z` for `v = K_ρ^{1/2}u` (line 6758). -/
theorem slow_eq_sum (hM : M.IsAdmissible) {ρ : ℝ} {h : M.Fld} (hb : M.IsBase (.ofReal ρ) h) {κ : ℝ} (hκ : 0 < κ) (u : M.Fld) :
    M.slow (.ofReal ρ) h κ (M.smooth ρ *ᵥ u) =ᵐ[M.etaLaw (.ofReal ρ) h] fun η => ∑ z, u z * slowSite M ρ h κ z η := by
  have hlin := (responseBilinear M hM _ h hb κ hκ).2.2
  have key (s : Finset (TorusSite M.N)) : M.slow (.ofReal ρ) h κ (∑ z ∈ s, u z • bump M ρ z) =ᵐ[M.etaLaw (.ofReal ρ) h] fun η => ∑ z ∈ s, u z * slowSite M ρ h κ z η := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [hlin 0 0 0 0] with η hη
      simpa using hη.1
    | insert z s hz ih =>
      filter_upwards [ih, hlin (bump M ρ z) (∑ z ∈ s, u z • bump M ρ z) (u z) 1] with η h1 h2
      rw [Finset.sum_insert hz, Finset.sum_insert hz, ← h1]
      have h3 := h2.1
      rw [one_smul, one_mul] at h3
      exact h3
  have e : M.smooth ρ *ᵥ u = ∑ z, u z • bump M ρ z := by
    have h1 : u = ∑ z, u z • (Pi.single z 1 : M.Fld) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    nth_rewrite 1 [h1]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun z _ => Matrix.mulVec_smul _ _ _
  rw [e]
  exact key _

/-- **Schur's bound** (lines 6796–6798): for a symmetric nonnegative kernel `c` with `c(z,z') ≤ q e_ρ(z-z')` and `c(z,z') ≤ W (ς_z + ς_{z'})/2`. -/
theorem schur_le {c₁ : ℝ} (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) : ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (ρ : ℝ) (h u : M.Fld) (c : TorusSite M.N → TorusSite M.N → ℝ) (q W : ℝ), 1 ≤ ρ → 0 ≤ q → 0 ≤ W →
    (∀ z z', 0 ≤ c z z') → (∀ z z', c z z' = c z' z) → (∀ z z', c z z' ≤ q * decayWeight c₁ ρ (z - z')) → (∀ z z', c z z' ≤ W * ((M.size ρ z h + M.size ρ z' h) / 2)) →
      ∑ z, ∑ z', u z * u z' * c z z' ≤ D * √(q * W) * ρ ^ 3 * ∑ z, √(M.size ρ z h) * u z ^ 2 := by
  obtain ⟨S, hS, hshift⟩ := CostBounds.exists_size_shift (show 0 < c₁ / 2 by positivity)
  set A₀ : ℝ := 512 * (6 / (c₁ / 4)) ^ 3 with hA₀
  refine ⟨√(1 + S) * A₀, by positivity, fun M ρ h u c q W hρ hq hW h0 hsymm h1 h2 => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hX (z : TorusSite M.N) : 1 ≤ M.size ρ z h := one_le_obsSize hρ0.le z h
  have hc' (z z' : TorusSite M.N) : c z z' ≤ √(q * W) * √(1 + S) * √(M.size ρ z h) * decayWeight (c₁ / 4) ρ (z - z') := by
    set d := decayWeight (c₁ / 2) ρ (z - z') with hd
    have hd0 : 0 < d := Dependence.decayWeight_pos _ _ _
    have hd1 : d ≤ 1 := Dependence.decayWeight_le_one (by positivity) hρ0.le _
    have e1 : decayWeight c₁ ρ (z - z') = d * d := by
      rw [hd, decayWeight, decayWeight, ← Real.exp_add]
      congr 1
      ring
    have e2 : decayWeight (c₁ / 4) ρ (z - z') = √d := by
      rw [hd, Real.sqrt_eq_rpow, Dependence.decayWeight_rpow]
      ring_nf
    have e3 : Real.exp (c₁ / 2 / ρ * torusNorm (z - z')) * d = 1 := by
      rw [hd, decayWeight, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have a1 : (M.size ρ z h + M.size ρ z' h) / 2 * d ≤ (1 + S) * M.size ρ z h := by
      have b1 := mul_le_mul_of_nonneg_right (hshift M ρ h z z' hρ0) hd0.le
      have b2 : S * Real.exp (c₁ / 2 / ρ * torusNorm (z - z')) * M.size ρ z h * d = S * M.size ρ z h * (Real.exp (c₁ / 2 / ρ * torusNorm (z - z')) * d) := by ring
      rw [b2, e3, mul_one] at b1
      have b3 := mul_le_mul_of_nonneg_left hd1 (zero_le_one.trans (hX z))
      have b4 : 0 ≤ S * M.size ρ z h := mul_nonneg hS.le (zero_le_one.trans (hX z))
      have b5 := hX z
      linarith
    have a2 : c z z' ^ 2 ≤ q * W * (1 + S) * M.size ρ z h * d := by
      calc c z z' ^ 2 = c z z' * c z z' := sq _
        _ ≤ (q * (d * d)) * (W * ((M.size ρ z h + M.size ρ z' h) / 2)) := mul_le_mul ((h1 z z').trans_eq (by rw [e1])) (h2 z z') (h0 z z') (by positivity)
        _ = q * W * d * ((M.size ρ z h + M.size ρ z' h) / 2 * d) := by ring
        _ ≤ q * W * d * ((1 + S) * M.size ρ z h) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = _ := by ring
    have hz0 : 0 ≤ M.size ρ z h := zero_le_one.trans (hX z)
    rw [e2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le a2
  have hrow (z : TorusSite M.N) : ∑ z', c z z' ≤ √(q * W) * √(1 + S) * √(M.size ρ z h) * (A₀ * ρ ^ 3) := by
    refine (Finset.sum_le_sum fun z' _ => hc' z z').trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Dependence.sum_decayWeight_le (by positivity) (by linarith) hρ z) (by positivity)
  have h3 : ∑ z, ∑ z', u z * u z' * c z z' ≤ ∑ z, u z ^ 2 * ∑ z', c z z' := by
    have e1 : ∑ z, ∑ z', u z' ^ 2 * c z z' = ∑ z, u z ^ 2 * ∑ z', c z z' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z' _ => by rw [hsymm]
    have e2 : ∑ z, u z ^ 2 * ∑ z', c z z' = ∑ z, ∑ z', (u z ^ 2 + u z' ^ 2) / 2 * c z z' := by
      have e3 : ∑ z, ∑ z', (u z ^ 2 + u z' ^ 2) / 2 * c z z' = 1 / 2 * (∑ z, ∑ z', u z ^ 2 * c z z') + 1 / 2 * ∑ z, ∑ z', u z' ^ 2 * c z z' := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
      rw [e3, e1]
      simp only [← Finset.mul_sum]
      ring
    rw [e2]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_right ?_ (h0 z z')
    nlinarith [sq_nonneg (u z - u z')]
  refine h3.trans ((Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hrow z) (sq_nonneg (u z))).trans_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

end Phi44Eps.Proofs.FastPart
