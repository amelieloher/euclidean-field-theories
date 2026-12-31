module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Free.Main
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Smoothing.Main
import Phi44Eps.Proofs.S20.Square.Kernel
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The bounds that enter the proof of Lemma 20.10

Paper `paper/phi44eps.tex`, lines 9004–9024. The bounds of Section 20 that the proof uses are collected in the structure `Bounds B E` with one constant `E`; `eventually_bounds` shows that they hold in the setting of the section
with `E = Ξ^C`. The band condition `f_t f_s = 0` for `|t-s| > log(2Ξ)` enters as a factor `e^{-|t-s|}` in the mass of `k_t k_s`, which costs a factor `2Ξ`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSquare

/-- The bounds that enter the proof, with one constant `E`. -/
structure Bounds (B : LowerBlock) (E : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  param : IsFerroParam B.g (-B.lam)
  r_pos : 0 < B.r₀
  one_le : 1 ≤ E
  /-- The size of `σ_t` (e.lower.usize). -/
  coef : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t ∧ B.σ t ≤ E * B.ε * B.len t ^ (3 - B.α)
  /-- The size of `σ_t u_t(x)²` (e.lower.usize). -/
  square : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), B.σ t * B.u t k x ^ 2 ≤ E * B.ε * B.ρ t k x ^ 2
  /-- Lemma 20.9 for `u_t`, with `m = 4`. -/
  free : ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
    ∀ r ∈ Set.Icc 0 B.last, ∀ z : TorusSite B.N, ∀ Q : Ω → ℝ → B.Fld, (∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) →
      (Integrable (fun ω => |B.u r (B.path H ω r) z - B.u r (Q ω r) z| ^ 4) P ∧
        (∫ ω, |B.u r (B.path H ω r) z - B.u r (Q ω r) z| ^ 4 ∂P) ≤ (E * B.ε * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ^ 9) ^ 4) ∧
      |∫ ω, B.u r (Q ω r) z ∂P| ≤ E * Real.exp (-(B.α * r)) * B.len r ^ (-((3 - B.α) / 2)) * B.ρ 0 k z ∧
      Var[fun ω => B.u r (Q ω r) z; P] ≤ E * B.len r ^ (-(3 - B.α))
  /-- The size of `k_t`. -/
  kernel : ∀ t ∈ Set.Icc 0 B.last, ∀ x, |B.kKer t x| ≤ E
  /-- (e.lower.smooth) for `k_t`. -/
  smooth : ∀ t ∈ Set.Icc 0 B.last, ∀ v : B.Fld, √(sqNorm (B.mat (B.symk t) *ᵥ v)) ≤ E * B.len t * √(B.sqGrad v)
  /-- The mass and the second moment of `k_t k_s`. -/
  prod : ∀ t ∈ Set.Icc 0 B.last, ∀ s ∈ Set.Icc 0 B.last, ∑ z, |B.op (B.symk t * B.symk s) z| ≤ E * Real.exp (-|t - s|) ∧
    ∑ z, |B.op (B.symk t * B.symk s) z| * torusNorm z ^ 2 ≤ E * (B.len t * B.len s)

/-! ### The kernel `k_t k_s` -/

private theorem prod_le {B : LowerBlock} {E' : ℝ} (hr : 0 < B.r₀) (hΞ : 2 ≤ B.Ξ) (hE' : 0 ≤ E') {t s : ℝ} (hts : t ≤ s) (hl : 1 ≤ B.len s)
    (hk : ∀ a ∈ Set.Icc t s, ∀ x, |B.kKer a x| ≤ E' * B.len a ^ (-3 : ℝ) / LowerKernel.wt (B.len a) x ^ (2 + 6))
    (h0 : Real.log (2 * B.Ξ) < |t - s| → B.mat (B.symF t) * B.mat (B.symF s) = 0) :
    ∑ z, |B.op (B.symk t * B.symk s) z| ≤ 8192 * B.Ξ * E' ^ 2 * Real.exp (-|t - s|) ∧
      ∑ z, |B.op (B.symk t * B.symk s) z| * torusNorm z ^ 2 ≤ 8192 * B.Ξ * E' ^ 2 * (B.len t * B.len s) := by
  have ht := B.len_pos hr t
  have hs := B.len_pos hr s
  rcases lt_or_ge (Real.log (2 * B.Ξ)) |t - s| with hfar | hnear
  · have hz := product_zero (h0 hfar)
    simp only [hz, abs_zero, zero_mul, sum_const_zero]
    exact ⟨by positivity, by positivity⟩
  · have hw := product_wsum hr hts hl 2 hE' hk
    have he : Real.exp |t - s| ≤ 2 * B.Ξ := by
      rw [← Real.exp_log (show 0 < 2 * B.Ξ by linarith)]
      exact Real.exp_le_exp.2 hnear
    have hw0 : 0 ≤ 4096 * E' ^ 2 := by positivity
    have e1 : 4096 * E' ^ 2 ≤ 8192 * B.Ξ * E' ^ 2 * Real.exp (-|t - s|) := by
      have h1 : 1 ≤ 2 * B.Ξ * Real.exp (-|t - s|) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact (one_le_div (Real.exp_pos _)).2 he
      calc _ ≤ 4096 * E' ^ 2 * (2 * B.Ξ * Real.exp (-|t - s|)) := le_mul_of_one_le_right hw0 h1
        _ = _ := by ring
    constructor
    · refine (sum_le_sum fun z _ => ?_).trans (hw.trans e1)
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (LowerKernel.one_le_wt ht z))
    · have h2 : ∑ z, |B.op (B.symk t * B.symk s) z| * torusNorm z ^ 2 ≤ B.len t ^ 2 * LowerKernel.wsum (B.len t) 2 (B.op (B.symk t * B.symk s)) := by
        rw [LowerKernel.wsum, mul_sum]
        refine sum_le_sum fun z _ => ?_
        have h3 : torusNorm z ≤ B.len t * LowerKernel.wt (B.len t) z := by
          rw [LowerKernel.wt, mul_add, mul_div_cancel₀ _ ht.ne']
          linarith
        have h4 := pow_le_pow_left₀ (LowerKernel.torusNorm_nonneg z) h3 2
        calc _ ≤ |B.op (B.symk t * B.symk s) z| * (B.len t * LowerKernel.wt (B.len t) z) ^ 2 := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
          _ = _ := by ring
      have h5 : B.len t ≤ 2 * B.Ξ * B.len s := by
        rw [LowerKernel.len_eq_mul B t s, mul_comm]
        refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans he) hs.le
        rw [abs_sub_comm]
        exact le_abs_self _
      calc _ ≤ B.len t ^ 2 * (4096 * E' ^ 2) := h2.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
        _ = 4096 * E' ^ 2 * B.len t * B.len t := by ring
        _ ≤ 4096 * E' ^ 2 * B.len t * (2 * B.Ξ * B.len s) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring

/-- **All bounds in the setting of the section.** -/
theorem eventually_bounds (hsq : Phi44Eps.LowerSquareSize.Stmt) : ForLowerConstants fun S G => ForLowerBlocks S G fun C B => Bounds B (B.Ξ ^ C) ∧ 2 ≤ B.Ξ := by
  obtain ⟨Cq, hCq, hq⟩ := hsq
  obtain ⟨Ck, hCk, hk⟩ := lowerKernels 8 0
  obtain ⟨Cs, hCs, hs⟩ := lowerSmoothing
  filter_upwards [MovingWeights.eventually_facts, lowerFreeComparison] with Cw h1 h2 G
  refine ((h1 G).and (h2 G)).mono fun S _ h => ?_
  obtain ⟨⟨hS, c, C, ε₁, hc, hC, hε₁, h1⟩, h2⟩ := h
  obtain ⟨Cf, hCf, h2⟩ := h2 4
  refine ⟨Cq + Cs + Cf + (2 * 8192 + 1 + 2 * Ck), by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, hq⟩ := hq cΞ hcΞ
  obtain ⟨e₂, he₂, hk⟩ := hk cΞ hcΞ
  obtain ⟨e₃, he₃, hs⟩ := hs cΞ hcΞ
  obtain ⟨e₄, he₄, h2⟩ := h2 cΞ hcΞ
  refine ⟨min (min (min ε₁ e₁) (min e₂ e₃)) (min e₄ (min 1 (2 ^ (-cΞ⁻¹) : ℝ))), by positivity, fun B R hBc hB => ?_⟩
  have hl := hB.ε_lt
  simp only [lt_min_iff] at hl
  obtain ⟨⟨⟨l₁, l₂⟩, l₃, l₄⟩, l₅, l₆, l₇⟩ := hl
  have mono (e : ℝ) (he : B.ε < e) : B.Setting S G e R := ⟨hB.ε_pos, he, hB.g_lt_top, hB.good, hB.late, hB.le_R⟩
  have hF := h1 B R (mono _ l₁)
  obtain ⟨hlen, hside⟩ := (mono _ l₆).lengths hS le_rfl
  have hε := hF.ε_pos
  have hr := hF.r_pos
  replace hq := hq B hBc hε l₂ hlen hside
  replace hk := hk B hBc hε l₃ hlen hside
  replace hs := hs B hBc hε l₄ hlen hside
  replace h2 := h2 B R hBc (mono _ l₅)
  have hΞ : 2 ≤ B.Ξ := MovingWeights.two_le_Ξ (hBc ▸ hcΞ) hε (hBc ▸ l₇.le)
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hΞ1 : 1 ≤ B.Ξ := one_le_two.trans hΞ
  have hpow {a b : ℝ} (hab : a ≤ b) : B.Ξ ^ a ≤ B.Ξ ^ b := Real.rpow_le_rpow_of_exponent_le hΞ1 hab
  have hone (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) : 1 ≤ B.len t := hF.one_le t ⟨by linarith [ht.1], ht.2⟩
  set T : ℝ := Cq + Cs + Cf + (2 * 8192 + 1 + 2 * Ck) with hT
  have p1 : B.Ξ ^ Cq ≤ B.Ξ ^ T := hpow (by rw [hT]; linarith)
  have p2 : B.Ξ ^ Cs ≤ B.Ξ ^ T := hpow (by rw [hT]; linarith)
  have p3 : B.Ξ ^ Cf ≤ B.Ξ ^ T := hpow (by rw [hT]; linarith)
  have p4 : B.Ξ ^ Ck ≤ B.Ξ ^ T := hpow (by rw [hT]; linarith)
  have p5 : 8192 * B.Ξ * (B.Ξ ^ Ck) ^ 2 ≤ B.Ξ ^ T := by
    have h3 := MovingWeights.le_rpow_self hΞ (a := 8192) (by norm_num)
    calc _ ≤ B.Ξ ^ (2 * 8192 : ℝ) * B.Ξ * (B.Ξ ^ Ck) ^ 2 := by gcongr
      _ = B.Ξ ^ (2 * 8192 + 1 + 2 * Ck : ℝ) := by
          rw [Real.rpow_add hΞ0, Real.rpow_add hΞ0, Real.rpow_one, ← Real.rpow_natCast (B.Ξ ^ Ck), ← Real.rpow_mul hΞ0.le]
          push_cast
          rw [mul_comm Ck 2]
      _ ≤ _ := hpow (by rw [hT]; linarith)
  have hgrad (v : B.Fld) (x : TorusSite B.N) : 0 ≤ B.gradAt v x := Real.sqrt_nonneg _
  have hker (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) (x : TorusSite B.N) : |B.kKer t x| ≤ B.Ξ ^ Ck * B.len t ^ (-3 : ℝ) / LowerKernel.wt (B.len t) x ^ 8 := by
    refine le_trans ?_ ((hk t t ht.1 le_rfl ht.2).1 x)
    linarith [abs_nonneg (B.fKer t x), mul_nonneg (B.len_pos hr t).le (hgrad (B.kKer t) x)]
  refine ⟨⟨hε, hF.ε_le, hF.param, hr, Real.one_le_rpow hΞ1 (by positivity), fun t ht => ?_, fun t ht k x => ?_, fun k Ω _ P φ H hch r hr' z Q hQ => ?_, fun t ht x => ?_, fun t ht v => ?_, fun t ht s hs' => ?_⟩, hΞ⟩
  · have hl := B.len_pos hr t
    exact ⟨(hq t ht).1, (hq t ht).2.1.trans (by gcongr)⟩
  · exact ((hq t ht).2.2 k x).2.trans (by gcongr)
  · obtain ⟨-, ⟨a1, a2⟩, -, a3, -, a4⟩ := h2 r hr' k z Ω P φ H hch Q hQ
    have hl := B.len_pos hr r
    have hρ : 0 ≤ B.ρ 0 k z := zero_le_one.trans (MovingWeights.one_le_rho hr 0 k z)
    exact ⟨⟨a1, a2.trans (by gcongr)⟩, a3.trans (by gcongr), a4.trans (by gcongr)⟩
  · refine (hker t ht x).trans ((div_le_self (by have := B.len_pos hr t; positivity) (one_le_pow₀ (LowerKernel.one_le_wt (B.len_pos hr t) x))).trans ?_)
    exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (hone t ht) (by norm_num))).trans p4
  · refine le_trans ?_ (((hs t t ht.1 le_rfl ht.2 v).1).trans ?_)
    · exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    · have hl := B.len_pos hr t
      gcongr
  · wlog hts : t ≤ s generalizing t s
    · have h3 := this s hs' t ht (le_of_not_ge hts)
      rwa [mul_comm (B.symk s), abs_sub_comm s t, mul_comm (B.len s)] at h3
    have ha (a : ℝ) (ha : a ∈ Set.Icc t s) : a ∈ Set.Icc 0 B.last := ⟨ht.1.trans ha.1, ha.2.trans hs'.2⟩
    have h0 : Real.log (2 * B.Ξ) < |t - s| → B.mat (B.symF t) * B.mat (B.symF s) = 0 := fun h3 => by
      have h4 := (hk t s ht.1 hts hs'.2).2.2.2.2.2.2 (by rwa [abs_sub_comm])
      have hm (S T : ℝ → ℝ) : B.mat S * B.mat T = B.mat (S * T) := (torusFunctionalCalculus B.N).1 S T
      rw [hm, mul_comm, ← hm]
      exact h4
    obtain ⟨b1, b2⟩ := prod_le hr hΞ (Real.rpow_nonneg hΞ0.le Ck) hts (hone s hs') (fun a h3 x => hker a (ha a h3) x) h0
    have hl := B.len_pos hr t
    have hl' := B.len_pos hr s
    exact ⟨b1.trans (by gcongr), b2.trans (by gcongr)⟩

end Phi44Eps.Proofs.LowerSquare
