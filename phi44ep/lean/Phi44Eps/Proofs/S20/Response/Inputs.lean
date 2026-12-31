module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S20.Identity.Fourth
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Smoothing.Main
import Phi44Eps.Proofs.S20.Tangent.Bound
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Kernel
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The bounds that enter Lemma 20.7 and Lemma 20.13

Paper `paper/phi44eps.tex`, lines 8933–8942 and 9203–9217. The structure `Inputs B E` collects the bounds of Section 20 that the two proofs use, with one constant `E ≥ 1`; `eventually_inputs` shows that they hold in the setting of the section
with `E = Ξ^C`. The only input that is a hypothesis is the size of the square (e.lower.usize).
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.ResponseSquare

/-- The bounds that enter the two proofs, with one constant `E`. -/
structure Inputs (B : LowerBlock) (E : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  param : IsFerroParam B.g (-B.lam)
  r_pos : 0 < B.r₀
  one_le : 1 ≤ E
  /-- (e.lower.smooth). -/
  smooth : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ v : B.Fld, √(sqNorm (B.mat (B.symF t * B.symU s t) *ᵥ v)) ≤ E * Real.exp (-(B.α * (t - s))) * √(sqNorm v)
  /-- `|𝒰_{s,t} v| ≤ C |v|` (line 8917). -/
  flow : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ p : ℝ → B.Fld, ContinuousOn p (Set.Ici s) → ∀ U : ℝ → B.Mat, B.IsTangentFlow p s U → ∀ v : B.Fld,
    √(sqNorm (U t *ᵥ v)) ≤ E * √(sqNorm v)
  /-- (e.lower.transferK) with `m = 0`. -/
  transfer : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ b k : B.Fld, (∀ x, 0 ≤ b x) →
    ∑ y, (∑ x, b x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 ≤ (E * B.ε * Real.exp (-(B.α * (t - s)))) ^ 2 * ∑ x, b x ^ 2 * B.ρ s k x ^ 16
  /-- (e.lower.usize). -/
  square : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t ∧ ∀ (k : B.Fld) (x : TorusSite B.N), B.σ t * B.u t k x ^ 2 ≤ E * B.ε * B.ρ t k x ^ 2
  /-- (e.lower.size) with `m = 20`. -/
  size20 : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ (k : B.Fld) (x : TorusSite B.N),
    Integrable (fun k' => B.ρ t k' x ^ 20) (B.stepLaw s t k) ∧ ∫ k', B.ρ t k' x ^ 20 ∂B.stepLaw s t k ≤ E * B.ρ s k x ^ 20
  /-- (e.lower.size) with `m = 40`. -/
  size40 : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ (k : B.Fld) (x : TorusSite B.N),
    Integrable (fun k' => B.ρ t k' x ^ 40) (B.stepLaw s t k) ∧ ∫ k', B.ρ t k' x ^ 40 ∂B.stepLaw s t k ≤ E * B.ρ s k x ^ 40
  /-- `d_t⁻¹ ≤ C r_0^α e^{-αt}` (line 9211). -/
  mass : ∀ t : ℝ, (B.d t)⁻¹ ≤ E * B.r₀ ^ B.α * Real.exp (-(B.α * t))
  /-- The bound for the fourth moment of a martingale (line 9212). -/
  fourth : ∀ s t : ℝ, s ≤ t → ∀ (k : B.Fld) (f : B.Fld → ℝ), IsTrialFunction f →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom s k φ H P →
      let M : ℝ → B.Fld → ℝ := fun τ k' => ∫ k'', f k'' ∂B.stepLaw τ t k'
      let q : ℝ → B.Fld → ℝ := fun τ k' => sqNorm (chainNoiseMatrix B.N B.ε B.r₀ τ *ᵥ spinGradient (M τ) k')
      (∀ τ ∈ Set.Icc s t, Differentiable ℝ (M τ) ∧ Integrable (fun ω => q τ (B.path H ω τ) ^ 2) P) ∧
      Integrable (fun ω => (f (B.path H ω t) - M s k) ^ 4) P ∧
      ∀ b : ℝ → ℝ, IntervalIntegrable b volume s t → (∀ τ ∈ Set.Icc s t, 0 ≤ b τ ∧ ∫ ω, q τ (B.path H ω τ) ^ 2 ∂P ≤ b τ ^ 2) →
        ∫ ω, (f (B.path H ω t) - M s k) ^ 4 ∂P ≤ E * (∫ τ in s..t, b τ) ^ 2

open LowerKernel MovingWeights

/-- `d_r⁻¹ ≤ C r^α`: the function `Γ` is bounded on `[1/5,1]`. -/
private theorem exists_inv_mass : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ t : ℝ, (B.d t)⁻¹ ≤ C * B.r₀ ^ B.α * Real.exp (-(B.α * t)) := by
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨M, hM, fun B hε hε1 hr t => ?_⟩
  have h1 := (hΓ (1 - alphaExp B.ε / 2) ⟨by unfold alphaExp; linarith, by unfold alphaExp; linarith⟩).2
  have hl := B.len_pos hr t
  have e : (B.d t)⁻¹ = Real.Gamma (1 - alphaExp B.ε / 2) * (B.r₀ ^ B.α * Real.exp (-(B.α * t))) := by
    rw [LowerBlock.d, cutMass, inv_div, Real.rpow_neg hl.le, div_inv_eq_mul, LowerBlock.len, Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul, LowerBlock.α]
    congr 3
    ring
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem size_le {B : LowerBlock} {Cr E s t : ℝ} {m : ℕ} (hr : 0 < B.r₀) (hα : B.α ≤ 3) (hCr : 0 < Cr) (hE : Cr * 2 ^ m ≤ E) (hst : s ≤ t) {k : B.Fld} {x : TorusSite B.N} {I : ℝ}
    (h : I ≤ Cr * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ m) : I ≤ E * B.ρ s k x ^ m := by
  have hρ := one_le_rho hr s k x
  have g3 : Real.exp (-((3 - B.α) * (t - s) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have g4 : 1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x ≤ 2 * B.ρ s k x := by nlinarith
  have g5 : 0 ≤ 1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x := by positivity
  calc _ ≤ Cr * (2 * B.ρ s k x) ^ m := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g5 g4 m) hCr.le)
    _ = Cr * 2 ^ m * B.ρ s k x ^ m := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (pow_nonneg (zero_le_one.trans hρ) _)

private theorem absorb {Ξ k C : ℝ} (hΞ : 2 ≤ Ξ) (hk : 0 ≤ k) (h : 2 * k ≤ C) : k ≤ Ξ ^ C :=
  (le_rpow_self hΞ hk).trans (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hΞ) h)

private theorem exists_total {a b c d e f g h : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    ∃ T : ℝ, 0 < T ∧ a ≤ T ∧ b ≤ T ∧ c ≤ T ∧ d ≤ T ∧ e ≤ T ∧ f ≤ T ∧ g ≤ T ∧ h ≤ T :=
  ⟨a + b + c + d + e + f + g + h, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem exists_eps {a b c d e f g h i : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) :
    ∃ T : ℝ, 0 < T ∧ T ≤ a ∧ T ≤ b ∧ T ≤ c ∧ T ≤ d ∧ T ≤ e ∧ T ≤ f ∧ T ≤ g ∧ T ≤ h ∧ T ≤ i := by
  refine ⟨min a (min b (min c (min d (min e (min f (min g (min h i))))))), by positivity, ?_⟩
  simpa only [le_min_iff] using le_refl (min a (min b (min c (min d (min e (min f (min g (min h i))))))))

/-- **All bounds in the setting of the section.** -/
theorem eventually_inputs (hsq : Phi44Eps.LowerSquareSize.Stmt) : ForLowerConstants fun S G => ForLowerBlocks S G fun C B => 2 ≤ B.Ξ ∧ Inputs B (B.Ξ ^ C) := by
  obtain ⟨Cq, hCq, hq⟩ := hsq
  obtain ⟨Cs, hCs, hs⟩ := lowerSmoothing
  obtain ⟨C₄, hC₄, h₄⟩ := chainFourthMoment
  obtain ⟨Cd, hCd, hd⟩ := exists_inv_mass
  filter_upwards [eventually_facts, lowerTransfer, tangentFlowBound, weightSize] with Cw h1 h3 h4 h5 G
  refine (((h1 G).and (h3 G)).and ((h4 G).and (h5 G))).mono fun S _ h => ?_
  obtain ⟨⟨⟨hS, c, C, ε₁, hc, hC, hε₁, h1⟩, Ct, hCt, h3⟩, h4, h5⟩ := h
  obtain ⟨Cf, hCf, h4⟩ := h4 0
  obtain ⟨Cr, hCr, h5'⟩ := h5 20
  obtain ⟨Cp, hCp, h6⟩ := h5 40
  obtain ⟨T, hT0, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈⟩ := exists_total hCq hCs hCt (show 0 < 2 * Cf by positivity) (show 0 < 2 * (Cr * 2 ^ 20) by positivity)
    (show 0 < 2 * (Cp * 2 ^ 40) by positivity) (show 0 < 2 * Cd by positivity) (show 0 < 2 * C₄ by positivity)
  refine ⟨T, hT0, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, hq⟩ := hq cΞ hcΞ
  obtain ⟨e₂, he₂, hs⟩ := hs cΞ hcΞ
  obtain ⟨e₃, he₃, h3⟩ := h3 cΞ hcΞ
  obtain ⟨e₄, he₄, h4⟩ := h4 cΞ hcΞ
  obtain ⟨e₅, he₅, h5'⟩ := h5' cΞ hcΞ
  obtain ⟨e₆, he₆, h6⟩ := h6 cΞ hcΞ
  obtain ⟨e, he0, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉⟩ := exists_eps hε₁ he₁ he₂ he₃ he₄ he₅ he₆ one_pos (show (0 : ℝ) < 2 ^ (-cΞ⁻¹) by positivity)
  refine ⟨e, he0, fun B R hBc hB => ?_⟩
  have hF := h1 B R (hB.mono l₁)
  obtain ⟨hlen, hside⟩ := hB.lengths hS l₈
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hα := alpha_bounds hε hF.ε_le
  replace hq := hq B hBc hε (hB.ε_lt.trans_le l₂) hlen hside
  replace hs := hs B hBc hε (hB.ε_lt.trans_le l₃) hlen hside
  replace h3 := h3 B R hBc (hB.mono l₄)
  replace h4 := h4 B R hBc (hB.mono l₅)
  replace h5' := h5' B R hBc (hB.mono l₆)
  replace h6 := h6 B R hBc (hB.mono l₇)
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hε (hBc ▸ hB.ε_lt.le.trans l₉)
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hΞ1 : 1 ≤ B.Ξ := one_le_two.trans hΞ
  have hE1 : 1 ≤ B.Ξ ^ T := Real.one_le_rpow hΞ1 hT0.le
  have hneg (t : ℝ) (ht : 0 ≤ t) : (-1 : ℝ) ≤ t := by linarith
  refine ⟨hΞ, ?_⟩
  constructor
  case ε_pos => exact hε
  case ε_le => exact hF.ε_le
  case param => exact hF.param
  case r_pos => exact hr
  case one_le => exact hE1
  case smooth =>
    intro s t h0 hst ht v
    refine (hs s t h0 hst ht v).2.1.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hΞ1 t₂
    gcongr
  case flow =>
    intro s t h0 hst ht p hp U hU v
    obtain ⟨q, -, h4⟩ := h4 s t (hneg s h0) hst ht
    exact ((h4 p hp U hU).2 v).trans (mul_le_mul_of_nonneg_right (absorb hΞ hCf.le t₄) (Real.sqrt_nonneg _))
  case transfer =>
    intro s t h0 hst ht b k hb
    have h := h3 s s t (hneg s h0) le_rfl h0 hst ht 0 (by norm_num) b k k hb
    simp only [pow_zero, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho hr s k x)) _)))
    have c1 : B.Ξ ^ Ct ≤ (B.Ξ ^ T) ^ 2 := (Real.rpow_le_rpow_of_exponent_le hΞ1 t₃).trans (le_self_pow₀ hE1 two_ne_zero)
    have c3 : Real.exp (-(2 * B.α * (t - s))) = Real.exp (-(B.α * (t - s))) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [c3, mul_pow, mul_pow]
    gcongr
  case square =>
    intro t ht
    obtain ⟨f1, -, f2⟩ := hq t ht
    exact ⟨f1, fun k x => (f2 k x).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΞ1 t₁) hε.le) (sq_nonneg _))⟩
  case size20 =>
    intro s t h0 hst ht k x
    obtain ⟨g1, g2⟩ := (h5' t (hneg t (h0.trans hst)) ht x).1 s (hneg s h0) hst k
    exact ⟨g1, size_le hr (by linarith [hα.2]) hCr (absorb hΞ (by positivity) t₅) hst g2⟩
  case size40 =>
    intro s t h0 hst ht k x
    obtain ⟨g1, g2⟩ := (h6 t (hneg t (h0.trans hst)) ht x).1 s (hneg s h0) hst k
    exact ⟨g1, size_le hr (by linarith [hα.2]) hCp (absorb hΞ (by positivity) t₆) hst g2⟩
  case mass =>
    intro t
    refine (hd B hε hF.ε_le hr t).trans ?_
    have := absorb hΞ hCd.le t₇
    gcongr
  case fourth =>
    intro s t hst k f hf Ω _ P φ H hch
    obtain ⟨g1, g2, g3⟩ := h₄ B hε hF.ε_le hF.param hr s t hst k f hf Ω P φ H hch
    exact ⟨g1, g2, fun b hb hb' => (g3 b hb hb').trans (mul_le_mul_of_nonneg_right (absorb hΞ hC₄.le t₈) (sq_nonneg _))⟩

end Phi44Eps.Proofs.ResponseSquare
