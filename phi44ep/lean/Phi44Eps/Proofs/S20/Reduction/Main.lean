module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Reduction.Disintegrate
import Phi44Eps.Proofs.S20.Reduction.Given
import Phi44Eps.Proofs.S20.Reduction.Inputs
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Reduction.Trial
import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# Step 1 of the proof of Lemma 20.11 (e.lower.reduced)

Paper `paper/phi44eps.tex`, lines 9043–9073. The target is `lowerMixedReduction_of`; its hypothesis is the statement of the size of the square (e.lower.usize).

For each value `k` of `h_0`, `given_le` with `a = w̄(k)`, `v = w(k)` bounds the difference of `⟨w, ℳ⟩` and the mean of the time integral given `h_0 = k` by
`16 E⁵ (ε² ∑ₓ w̄(x)² ρ_0(x)^{36} + r_0² |∇w|² + ε² |w|²)`. The means of the three terms are at most `Ξ^C ε² 𝒩` by e.lower.weights, e.lower.H3 and e.lower.H1.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs

namespace LowerReduction

open MovingWeights

variable {B : LowerBlock} {E : ℝ}

/-- The error for one value of `h_0`, as a sum of squares. -/
private noncomputable def err (B : LowerBlock) (F : B.Fld → ℝ) (k : B.Fld) : ℝ :=
  B.ε ^ 2 * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 36 + B.r₀ ^ 2 * B.sqGrad (B.w F k) + B.ε ^ 2 * sqNorm (B.w F k)

private theorem square_le (F : B.Fld → ℝ) (k : B.Fld) :
    B.ε * size B (B.wbar F k) k * (grd B (B.w F k) + B.ε * √(sqNorm (B.w F k))) ≤ err B F k := by
  have h1 : size B (B.wbar F k) k ^ 2 = ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 36 :=
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _))
  have h2 : grd B (B.w F k) ^ 2 = B.r₀ ^ 2 * B.sqGrad (B.w F k) := by rw [grd, mul_pow, Real.sq_sqrt (sqGrad_nonneg _)]
  have h3 : √(sqNorm (B.w F k)) ^ 2 = sqNorm (B.w F k) := Real.sq_sqrt (sqNorm_nonneg _)
  have h4 (a b c e : ℝ) : e * a * (b + e * c) ≤ e ^ 2 * a ^ 2 + b ^ 2 + e ^ 2 * c ^ 2 := by
    linarith [sq_nonneg (e * a - b), sq_nonneg (e * a - e * c), sq_nonneg b, sq_nonneg (e * c)]
  refine (h4 _ _ _ _).trans_eq ?_
  rw [err, h1, h2, h3]

/-- The error given `h_0 = k`. -/
private theorem given_err_le (hI : Inputs B E) {J : B.Fld → B.Fld}
    (hJ : ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P → ∀ x, ∫ ω, total B (B.path H ω) x ∂P = J k x)
    (F : B.Fld → ℝ) (k : B.Fld) : |B.w F k ⬝ᵥ B.termM F k - ∑ x, B.w F k x * B.wbar F k x * J k x| ≤ 16 * E ^ 5 * err B F k := by
  have hE := one_pos.trans_le hI.one_le
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam (.ofReal (B.len 0)) k hI.ε_pos.le hI.ε_le hI.param
    ⟨ENNReal.ofReal_pos.2 (B.len_pos hI.r_pos 0), fun h => absurd h ENNReal.ofReal_ne_top⟩
  have h1 := given_le hI hch (B.wbar F k) (B.w F k)
  simp only [hJ k Ω P φ H hch] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (square_le F k) (by positivity))

/-- **The comparison for one block**, with the mean `M` of `∑ₓ w̄(x)² ρ_0(x)^{36}`. -/
private theorem block_le {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ} (hc : 0 < c) (hB : Facts S G c C B R) (hI : Inputs B E) {C₁ C₂ : ℝ} {F : B.Fld → ℝ} {𝒩 : ℝ}
    (hF : B.IsAdmissible C₁ C₂ (-1) F 𝒩) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) {M : ℝ}
    (hM : Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 36) P ∧ ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 36 ∂P ≤ M) :
    Integrable (fun ω => ∑ x, B.w F (B.path H ω 0) x * B.wbar F (B.path H ω 0) x * total B (B.path H ω) x) P ∧ Integrable (fun k => B.w F k ⬝ᵥ B.termM F k) (B.obsLaw 0) ∧
      |∫ k, B.w F k ⬝ᵥ B.termM F k ∂B.obsLaw 0 - ∫ ω, ∑ x, B.w F (B.path H ω 0) x * B.wbar F (B.path H ω 0) x * total B (B.path H ω) x ∂P| ≤
        16 * E ^ 5 * (B.ε ^ 2 * M + B.Ξ ^ C₂ * B.ε ^ 2 * 𝒩 + B.ε ^ 2 * 𝒩) := by
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have hr := hI.r_pos
  have hl : 0 ≤ B.last := LowerIdentity.last_nonneg hε
  have hw := measurable_w hε hI.ε_le hr hF.trial
  have hwx (x : TorusSite B.N) : Measurable fun k => B.w F k x := (measurable_pi_apply x).comp hw
  have hwb (x : TorusSite B.N) := measurable_wbar (B := B) hF.trial x
  have hMm := measurable_termM hε hI.ε_le hr hI.param hF.trial
  obtain ⟨D, m, hD, hgr⟩ := product_growth hε hI.ε_le hr hF.trial
  obtain ⟨J, hJm, hJ⟩ := exists_mean_total hε hI.ε_le hr hI.param
  obtain ⟨d1, d2, d3⟩ := disintegrate hε hI.ε_le hr hI.param hJm hJ hch (c := fun k x => B.w F k x * B.wbar F k x) (measurable_pi_iff.2 fun x => (hwx x).mul (hwb x)) hD hgr
  -- the mean of the error
  obtain ⟨⟨n1, n2⟩, g1, g2⟩ := w_mean_le hc hB hl hch hF.trial
  have hmap := LowerIdentity.map_obs hε hI.ε_le hI.param hr hch 0
  have hobs : AEMeasurable (H (B.len 0)) P := (hch.measurable_obs _ (mem_chainLengths hB 0)).aemeasurable
  have hsm : AEStronglyMeasurable (fun k => ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 36) (P.map (H (B.len 0))) :=
    (Finset.measurable_fun_sum _ fun x _ => ((hwb x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 36)).aestronglyMeasurable
  have s1 : Integrable (fun k => ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 36) (B.obsLaw 0) := by
    rw [← hmap]
    exact (integrable_map_measure hsm hobs).2 hM.1
  have s2 : ∫ k, ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 36 ∂B.obsLaw 0 ≤ M := by
    rw [← hmap, integral_map hobs hsm]
    exact hM.2
  have e1 : Integrable (err B F) (B.obsLaw 0) := ((s1.const_mul _).add (g1.const_mul _)).add (n1.const_mul _)
  have e2 : ∫ k, err B F k ∂B.obsLaw 0 ≤ B.ε ^ 2 * M + B.Ξ ^ C₂ * B.ε ^ 2 * 𝒩 + B.ε ^ 2 * 𝒩 := by
    have h1 : ∫ k, err B F k ∂B.obsLaw 0 = B.ε ^ 2 * ∫ k, ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 36 ∂B.obsLaw 0 + B.r₀ ^ 2 * ∫ k, B.sqGrad (B.w F k) ∂B.obsLaw 0 + B.ε ^ 2 * ∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (s1.const_mul _) (g1.const_mul _)]
      exact integral_add ((s1.const_mul _).add (g1.const_mul _)) (n1.const_mul _)
    have h2 := hF.slow
    rw [neg_add_cancel, B.len_zero] at h2
    rw [h1]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left s2 (sq_nonneg _)) ((mul_le_mul_of_nonneg_left g2 (sq_nonneg _)).trans h2)) (mul_le_mul_of_nonneg_left (n2.trans hF.energy) (sq_nonneg _))
  -- the comparison
  set Δ : B.Fld → ℝ := fun k => B.w F k ⬝ᵥ B.termM F k - ∑ x, B.w F k x * B.wbar F k x * J k x with hΔ
  have hbd (k : B.Fld) : ‖Δ k‖ ≤ 16 * E ^ 5 * err B F k := given_err_le hI hJ F k
  have hdm : Measurable fun k => B.w F k ⬝ᵥ B.termM F k := Finset.measurable_fun_sum _ fun x _ => (hwx x).mul ((measurable_pi_apply x).comp hMm)
  have hjm : Measurable fun k => ∑ x, B.w F k x * B.wbar F k x * J k x := Finset.measurable_fun_sum _ fun x _ => ((hwx x).mul (hwb x)).mul ((measurable_pi_apply x).comp hJm)
  have hΔi : Integrable Δ (B.obsLaw 0) := (e1.const_mul (16 * E ^ 5)).mono' (hdm.sub hjm).aestronglyMeasurable (.of_forall hbd)
  have hMi : Integrable (fun k => B.w F k ⬝ᵥ B.termM F k) (B.obsLaw 0) := (hΔi.add d2).congr (.of_forall fun k => sub_add_cancel _ _)
  refine ⟨d1, hMi, ?_⟩
  rw [d3, ← integral_sub hMi d2]
  refine (norm_integral_le_of_norm_le (e1.const_mul (16 * E ^ 5)) (.of_forall hbd)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left e2 (by positivity)

/-- The constants are absorbed by the exponent of `Ξ`. -/
private theorem absorb_all {Ξ T A C₂ e n : ℝ} (hΞ : 2 ≤ Ξ) (hA : 0 ≤ A) (hen : 0 ≤ e * n) :
    16 * (Ξ ^ T) ^ 5 * (e * (Ξ ^ A * n) + Ξ ^ C₂ * e * n + e * n) ≤ Ξ ^ (96 + 5 * T + (A + |C₂|)) * e * n := by
  have h0 : 0 < Ξ := two_pos.trans_le hΞ
  have h1 : 1 ≤ Ξ := one_le_two.trans hΞ
  have a1 : Ξ ^ A ≤ Ξ ^ (A + |C₂|) := Real.rpow_le_rpow_of_exponent_le h1 (le_add_of_nonneg_right (abs_nonneg _))
  have a2 : Ξ ^ C₂ ≤ Ξ ^ (A + |C₂|) := Real.rpow_le_rpow_of_exponent_le h1 ((le_abs_self _).trans (le_add_of_nonneg_left hA))
  have a3 : 1 ≤ Ξ ^ (A + |C₂|) := Real.one_le_rpow h1 (by positivity)
  have a4 : (48 : ℝ) ≤ Ξ ^ (96 : ℝ) := (le_rpow_self hΞ (by norm_num : (0 : ℝ) ≤ 48)).trans_eq (by norm_num)
  have a5 : (Ξ ^ T) ^ 5 = Ξ ^ (5 * T) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm]; norm_num
  rw [a5, Real.rpow_add h0, Real.rpow_add h0]
  have hT := Real.rpow_pos_of_pos h0 (5 * T)
  set X := Ξ ^ (A + |C₂|)
  calc _ = 16 * Ξ ^ (5 * T) * ((Ξ ^ A + Ξ ^ C₂ + 1) * (e * n)) := by ring
    _ ≤ 16 * Ξ ^ (5 * T) * ((3 * X) * (e * n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hen) (by positivity)
    _ = 48 * (Ξ ^ (5 * T) * X * (e * n)) := by ring
    _ ≤ Ξ ^ (96 : ℝ) * (Ξ ^ (5 * T) * X * (e * n)) := mul_le_mul_of_nonneg_right a4 (mul_nonneg (mul_nonneg hT.le (by linarith)) hen)
    _ = _ := by ring

end LowerReduction

open LowerReduction MovingWeights

/-- **Step 1 of the proof of Lemma 20.11** (e.lower.reduced, line 9043), from the size of the square (e.lower.usize). -/
theorem lowerMixedReduction_of (h : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerMixedReduction.Stmt := by
  filter_upwards [eventually_facts, eventually_inputs h, lowerWeightsTruncated] with Cw h1 h2 h3 G
  refine (((h1 G).and (h2 G)).and (h3 G)).mono fun S _ h C₁ C₂ => ?_
  obtain ⟨⟨⟨-, c, C, ε₁, hc, -, hε₁, h1⟩, T, hT, h2⟩, h3⟩ := h
  obtain ⟨A, hA, h3⟩ := h3 C₁ 1 36
  refine ⟨96 + 5 * T + (A + |C₂|), by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₂, he₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨e₃, he₃, h3⟩ := h3 cΞ hcΞ
  refine ⟨min ε₁ (min e₂ e₃), by positivity, fun B R hBc hB hsmall F 𝒩 hF Ω _ P φ H hch => ?_⟩
  have hf := h1 B R (hB.mono (min_le_left _ _))
  have hI := h2 B R hBc (hB.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hW := h3 B R hBc (hB.mono ((min_le_right _ _).trans (min_le_right _ _))) F 𝒩 ⟨C₂, hsmall, hF⟩ Ω P φ H hch (fun _ => 0) fun _ => ⟨le_rfl, LowerIdentity.last_nonneg hI.ε_pos⟩
  simp only [univ_unique, prod_const, card_singleton, pow_one] at hW
  obtain ⟨r1, r2, r3⟩ := block_le hc hf hI hF hch hW
  exact ⟨r1, r2, r3.trans (absorb_all hI.two_le hA.le (mul_nonneg (sq_nonneg _) hF.pos.le))⟩

end Phi44Eps.Proofs
