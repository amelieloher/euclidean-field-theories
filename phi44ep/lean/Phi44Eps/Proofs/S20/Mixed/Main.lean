module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Mixed.Bounds
import Phi44Eps.Proofs.S20.Mixed.Levels
import Phi44Eps.Proofs.S20.Reduction.Disintegrate
import Phi44Eps.Proofs.S20.Reduction.Trial
import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# The response to a long wave (Lemma 20.11)

Paper `paper/phi44eps.tex`, lines 9035–9120. The target is `lowerMixed_of`; its hypotheses are Step 1 (e.lower.reduced) and the data of the fixed point (Lemma 10.3).

For each value `k` of `h_0` the mean of the time integral is `𝓘₁ + O(Ξ^C ε² ρ_0(x)^{36})` (`total_le`). We multiply by `w(x) w̄(x)` and sum over `x`. The error is at most `Ξ^C ε² (E[|w|²] + E[∑ₓ w̄(x)² ρ_0(x)^{72}])`, which is at most
`Ξ^C ε² 𝒩` by e.lower.H1 and e.lower.weights.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs

namespace LongWave

open MovingWeights LowerReduction

variable {B : LowerBlock} {E : ℝ}

/-- `|∑ₓ w(x) w̄(x) j(x)| ≤ D (|w|² + ∑ₓ w̄(x)² ρ(x)^{72})` if `|j| ≤ 2 D ρ^{36}`. -/
private theorem abs_sum_le {D : ℝ} (hD : 0 ≤ D) (v b j ρ : B.Fld) (hj : ∀ x, |j x| ≤ 2 * D * ρ x ^ 36) :
    |∑ x, v x * b x * j x| ≤ D * (sqNorm v + ∑ x, b x ^ 2 * ρ x ^ 72) := by
  rw [sqNorm, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := two_mul_le_add_sq |v x| (|b x| * ρ x ^ 36)
  rw [mul_pow, sq_abs, sq_abs, ← pow_mul] at h1
  calc _ ≤ |v x| * |b x| * (2 * D * ρ x ^ 36) := mul_le_mul_of_nonneg_left (hj x) (by positivity)
    _ = D * (2 * |v x| * (|b x| * ρ x ^ 36)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hD

/-- **The comparison for one block**, with the mean `M` of `∑ₓ w̄(x)² ρ_0(x)^{72}`. -/
private theorem compare {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ} (hc : 0 < c) (hB : Facts S G c C B R) (h : Bounds B E) {C₁ C₂ : ℝ} {F : B.Fld → ℝ} {𝒩 : ℝ}
    (hF : B.IsAdmissible C₁ C₂ (-1) F 𝒩) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) {M : ℝ}
    (hM : Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 72) P ∧ ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 72 ∂P ≤ M) :
    Integrable (fun k => B.w F k ⬝ᵥ B.wbar F k) (B.obsLaw 0) ∧
      |∫ ω, ∑ x, B.w F (B.path H ω 0) x * B.wbar F (B.path H ω 0) x * total B (B.path H ω) x ∂P - B.I₁ * ∫ k, B.w F k ⬝ᵥ B.wbar F k ∂B.obsLaw 0| ≤ 1500 * E ^ 6 * B.ε ^ 2 * (𝒩 + M) := by
  have hE := one_pos.trans_le h.one_le
  have hε := h.ε_pos
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  have hr := h.r_pos
  have hl : 0 ≤ B.last := LowerIdentity.last_nonneg hε
  have hwx (x : TorusSite B.N) : Measurable fun k => B.w F k x := (measurable_pi_apply x).comp (measurable_w hε hε1 hr hF.trial)
  have hwb (x : TorusSite B.N) := measurable_wbar (B := B) hF.trial x
  obtain ⟨D, m, hD, hgr⟩ := product_growth hε hε1 hr hF.trial
  obtain ⟨J, hJm, hJ⟩ := exists_mean_total hε hε1 hr h.param
  obtain ⟨-, d2, d3⟩ := disintegrate hε hε1 hr h.param hJm hJ hch (c := fun k x => B.w F k x * B.wbar F k x) (measurable_pi_iff.2 fun x => (hwx x).mul (hwb x)) hD hgr
  -- the size of the two factors
  obtain ⟨⟨n1, n2⟩, -, -⟩ := w_mean_le hc hB hl hch hF.trial
  have hobs : AEMeasurable (H (B.len 0)) P := (hch.measurable_obs _ (mem_chainLengths hB 0)).aemeasurable
  have hmap := LowerIdentity.map_obs hε hε1 h.param hr hch 0
  have hsm : AEStronglyMeasurable (fun k => ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 72) (P.map (H (B.len 0))) :=
    (Finset.measurable_fun_sum _ fun x _ => ((hwb x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 72)).aestronglyMeasurable
  have s1 : Integrable (fun k => ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 72) (B.obsLaw 0) := by
    rw [← hmap]
    exact (integrable_map_measure hsm hobs).2 hM.1
  have s2 : ∫ k, ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 72 ∂B.obsLaw 0 ≤ M := by
    rw [← hmap, integral_map hobs hsm]
    exact hM.2
  -- the product is integrable
  have hi : Integrable (fun k => B.w F k ⬝ᵥ B.wbar F k) (B.obsLaw 0) := by
    refine ((n1.add s1).const_mul 1).mono' (Finset.measurable_fun_sum _ fun x _ => (hwx x).mul (hwb x)).aestronglyMeasurable (.of_forall fun k => ?_)
    have h1 := abs_sum_le zero_le_one (B.w F k) (B.wbar F k) (fun _ => 1) (B.ρ 0 k) fun x => by
      rw [abs_one]
      linarith [one_le_pow₀ (one_le_rho hr 0 k x) (n := 36)]
    simp only [mul_one] at h1
    exact h1
  refine ⟨hi, ?_⟩
  -- the bound for each value of `h_0`
  have hJb (k : B.Fld) (x : TorusSite B.N) : |J k x - B.I₁| ≤ 2 * (1500 * E ^ 6 * B.ε ^ 2) * B.ρ 0 k x ^ 36 := by
    obtain ⟨Ω', _, P', φ', H', hch'⟩ := observationChainExists.1 B.N B.ε B.g B.lam (.ofReal (B.len 0)) k hε.le hε1 h.param
      ⟨ENNReal.ofReal_pos.2 (B.len_pos hr 0), fun h => absurd h ENNReal.ofReal_ne_top⟩
    have h1 := total_le h hch' x
    rw [hJ k Ω' P' φ' H' hch' x] at h1
    exact h1.trans_eq (by ring)
  have e (k : B.Fld) : ∑ x, B.w F k x * B.wbar F k x * J k x - B.I₁ * (B.w F k ⬝ᵥ B.wbar F k) = ∑ x, B.w F k x * B.wbar F k x * (J k x - B.I₁) := by
    rw [dotProduct, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [d3, ← integral_const_mul, ← integral_sub d2 (hi.const_mul _)]
  simp only [e]
  have hbd (k : B.Fld) : ‖∑ x, B.w F k x * B.wbar F k x * (J k x - B.I₁)‖ ≤ (1500 * E ^ 6 * B.ε ^ 2) * (sqNorm (B.w F k) + ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 72) :=
    abs_sum_le (by positivity) (B.w F k) (B.wbar F k) (fun x => J k x - B.I₁) (B.ρ 0 k) (hJb k)
  refine (norm_integral_le_of_norm_le ((n1.add s1).const_mul (1500 * E ^ 6 * B.ε ^ 2)) (.of_forall hbd)).trans ?_
  have e2 : ∫ k, (1500 * E ^ 6 * B.ε ^ 2) * (sqNorm (B.w F k) + ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 72) ∂B.obsLaw 0 =
      1500 * E ^ 6 * B.ε ^ 2 * (∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 + ∫ k, ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 72 ∂B.obsLaw 0) := by
    rw [integral_const_mul, integral_add n1 s1]
  exact e2.trans_le (mul_le_mul_of_nonneg_left (add_le_add (n2.trans hF.energy) s2) (by positivity))

/-- The constants are absorbed by the exponent of `Ξ`. -/
private theorem absorb_all {Ξ T A Cr e n : ℝ} (hΞ : 2 ≤ Ξ) (hT : 0 ≤ T) (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (he : 0 ≤ e) (hn : 0 ≤ n) :
    Ξ ^ Cr * e * n + 1500 * (Ξ ^ T) ^ 6 * e * (n + Ξ ^ A * n) ≤ Ξ ^ (6002 + (6 * T + A + Cr)) * e * n := by
  have h0 : 0 < Ξ := two_pos.trans_le hΞ
  have h1 : 1 ≤ Ξ := one_le_two.trans hΞ
  have hle {a : ℝ} (ha : a ≤ 6 * T + A + Cr) : Ξ ^ a ≤ Ξ ^ (6 * T + A + Cr) := Real.rpow_le_rpow_of_exponent_le h1 ha
  have a1 := hle (a := Cr) (by linarith)
  have a2 := hle (a := 6 * T) (by linarith)
  have a3 := hle (a := 6 * T + A) (by linarith)
  have a4 : (3001 : ℝ) ≤ Ξ ^ (6002 : ℝ) := (le_rpow_self hΞ (by norm_num : (0 : ℝ) ≤ 3001)).trans_eq (by norm_num)
  have a5 : (Ξ ^ T) ^ 6 = Ξ ^ (6 * T) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm]; norm_num
  rw [Real.rpow_add h0] at a3
  rw [a5, Real.rpow_add h0 6002]
  set X := Ξ ^ (6 * T + A + Cr)
  have hen := mul_nonneg he hn
  calc _ = (Ξ ^ Cr + 1500 * (Ξ ^ (6 * T) + Ξ ^ (6 * T) * Ξ ^ A)) * (e * n) := by ring
    _ ≤ 3001 * X * (e * n) := mul_le_mul_of_nonneg_right (by linarith) hen
    _ ≤ Ξ ^ (6002 : ℝ) * X * (e * n) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a4 (Real.rpow_pos_of_pos h0 _).le) hen
    _ = _ := by ring

end LongWave

open LongWave MovingWeights

/-- **Lemma 20.11, the response to a long wave** (`l.lower.mixed`, line 9035), from Step 1 of its proof and the data of the fixed point. -/
theorem lowerMixed_of (h1 : Phi44Eps.LowerMixedReduction.Stmt) (h2 : Phi44Eps.FixedPointData.Stmt) : Phi44Eps.LowerMixed.Stmt := by
  filter_upwards [h1, eventually_bounds h1 h2, eventually_facts, lowerWeightsTruncated] with Cw f1 f2 f3 f4 G
  refine (((f1 G).and (f2 G)).and ((f3 G).and (f4 G))).mono fun S _ h C₁ C₂ => ?_
  obtain ⟨⟨f1, T, hT, f2⟩, ⟨-, c, C, ε₁, hc, -, hε₁, f3⟩, f4⟩ := h
  obtain ⟨Cr, hCr, f1⟩ := f1 C₁ C₂
  obtain ⟨A, hA, f4⟩ := f4 C₁ 1 72
  refine ⟨6002 + (6 * T + A + Cr), by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, f1⟩ := f1 cΞ hcΞ
  obtain ⟨e₂, he₂, f2⟩ := f2 cΞ hcΞ
  obtain ⟨e₄, he₄, f4⟩ := f4 cΞ hcΞ
  refine ⟨min (min e₁ e₂) (min ε₁ e₄), by positivity, fun B R hBc hB hsmall F 𝒩 hF => ?_⟩
  replace f1 := f1 B R hBc (hB.mono ((min_le_left _ _).trans (min_le_left _ _))) hsmall F 𝒩 hF
  obtain ⟨hΞ, hb⟩ := f2 B R hBc (hB.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have hf := f3 B R (hB.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hε := hb.ε_pos
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le (hb.ε_le.trans (by norm_num)) hb.param (LowerIdentity.isChainBase_top B.N)
  have hW := f4 B R hBc (hB.mono ((min_le_right _ _).trans (min_le_right _ _))) F 𝒩 ⟨C₂, hsmall, hF⟩ Ω P φ H hch (fun _ => 0) fun _ => ⟨le_rfl, LowerIdentity.last_nonneg hε⟩
  simp only [univ_unique, prod_const, card_singleton, pow_one] at hW
  obtain ⟨-, r2, r3⟩ := f1 Ω P φ H hch
  obtain ⟨q1, q2⟩ := LongWave.compare hc hf hb hF hch hW
  exact ⟨r2, q1, (abs_sub_le _ _ _).trans ((add_le_add r3 q2).trans (absorb_all hΞ hT.le hA.le hCr.le (sq_nonneg _) hF.pos.le))⟩

end Phi44Eps.Proofs
