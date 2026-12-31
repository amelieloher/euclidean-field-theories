module

public import Phi44Eps.Statements.S20.DerivativeStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Free.Sizes
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Smoothing.Main
import Phi44Eps.Proofs.S20.Step.MeanGradient
import Phi44Eps.Proofs.S20.Step.Size
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# The bounds that enter the proof of Proposition 20.4

Paper `paper/phi44eps.tex`, lines 9271–9335. `Data B E` collects the bounds for the kernels, the square, the weights, `ψ` and `ψ̄`, with one constant `E`. `Coeff B E F 𝒩` collects the bounds for `w̄` and the norms of `ℳ`, `ℛ`, `𝒴`.
`eventually_data` proves them in the setting of the section with `E = Ξ^A`; the exponent `A` depends on `C₁`, but not on `C₂` and not on `c_Ξ`.
-/

public section

open MeasureTheory Finset
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.LowerStep

open LowerKernel MovingWeights

/-- The bounds that do not contain the function `F`. -/
structure Data (B : LowerBlock) (E : ℝ) : Prop where
  two_le : 2 ≤ B.Ξ
  one_le : 1 ≤ E
  mass : ∀ t, B.d t * B.len t ^ B.α ≤ E
  inv_mass : ∀ t, (B.d t)⁻¹ ≤ E * B.len t ^ B.α
  sigma_nonneg : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t
  /-- (e.lower.usize). -/
  square : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), B.σ t * B.u t k x ^ 2 ≤ E * B.ε * B.ρ t k x ^ 2
  /-- (e.lower.usize) for `σ_t u_t`. -/
  linear : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), (B.σ t * B.u t k x) ^ 2 ≤ E * B.ε ^ 2 * B.len t ^ (3 - B.α) * B.ρ t k x ^ 2
  /-- Lemma 20.5(i). -/
  kernel : ∀ t ∈ Set.Icc 0 B.last, ∑ x, |B.kKer t x| * wt (B.len t) x ≤ E ∧ (∀ x, |B.kKer t x| ≤ E * (B.len t ^ 3)⁻¹) ∧ ∀ i, ∑ x, |torusDiff i (B.kKer t) x| ≤ E * (B.len t)⁻¹
  /-- (e.lower.smooth). -/
  smooth : ∀ t ∈ Set.Icc 0 B.last, ∀ v : B.Fld, √(sqNorm (B.mat (B.symk t) *ᵥ v)) ≤ E * B.len t * √(B.sqGrad v)
  /-- (e.lower.size). -/
  size : ∀ m : ℕ, m ≤ 8 → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ (k : B.Fld) (x : TorusSite B.N),
    Integrable (fun k' => B.ρ t k' x ^ m) (B.stepLaw s t k) ∧ ∫ k', B.ρ t k' x ^ m ∂B.stepLaw s t k ≤ E * B.ρ s k x ^ m
  /-- Lemma 20.13. -/
  fluct : ∀ k a : B.Fld, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
    Integrable (fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4) P ∧
      (∫ ω, (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 ∂P) ^ (1 / 2 : ℝ) ≤ E * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20
  /-- Lemma 20.14 for `ψ̄`. -/
  smooth_psi : ∀ x, ContDiff ℝ 2 fun k => B.psiBar k x
  dpsi : ∀ (x : TorusSite B.N) (k : B.Fld) (y : TorusSite B.N), |B.grad 0 (fun k' => B.psiBar k' x) k y| ≤ E * B.ε * B.K * B.ρ 0 k x ^ 2 * B.lZero (x - y)
  ddpsi : ∀ (x : TorusSite B.N) (k : B.Fld) (y y' : TorusSite B.N),
    |B.gradTwo (fun k' => B.psiBar k' x) k y y'| ≤ E * B.ε * B.K * B.r₀ ^ ((3 - B.α) / 2) * B.ρ 0 k x ^ 2 * B.lZero (x - y) * B.lZero (x - y')
  /-- The gradient of `ℳ`. -/
  gradM : ∀ (F : B.Fld → ℝ) (k : B.Fld), B.sqGrad (B.termM F k) ≤ E * B.ε ^ 2 * (B.r₀⁻¹) ^ 2 * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20

/-- The bounds for the function `F`. -/
structure Coeff (B : LowerBlock) (E : ℝ) (F : B.Fld → ℝ) (𝒩 : ℝ) : Prop where
  trial : IsTrialFunction F
  pos : 0 < 𝒩
  smooth : ∀ x, ContDiff ℝ 2 fun k => B.wbar F k x
  /-- (e.lower.weights). -/
  weight : ∫⁻ k, ENNReal.ofReal (∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20) ∂B.obsLaw 0 ≤ ENNReal.ofReal (E * 𝒩)
  /-- (e.lower.dw). -/
  first : ∫⁻ k, ENNReal.ofReal (∑ x, ∑ y, B.ρ 0 k x ^ 21 * wt B.r₀ (x - y) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2) ∂B.obsLaw 0 ≤ ENNReal.ofReal (E * B.d 0 * 𝒩)
  /-- (e.lower.graddw). -/
  mixed : ∫⁻ k, ENNReal.ofReal (∑ x, B.ρ 0 k x ^ 21 * B.sqGrad (B.grad 0 (fun k' => B.wbar F k' x) k)) ∂B.obsLaw 0 ≤ ENNReal.ofReal (E * B.d 0 * (B.r₀⁻¹) ^ 2 * 𝒩)
  /-- (e.lower.ddw). -/
  second : ∫⁻ k, ENNReal.ofReal (∑ x, ∑ y, ∑ y', B.ρ 0 k x ^ 21 * wt B.r₀ (y - y') * B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2) ∂B.obsLaw 0 ≤ ENNReal.ofReal (E * B.d 0 ^ 2 * 𝒩)
  /-- (e.lower.MR). -/
  normM : Integrable (fun k => sqNorm (B.termM F k)) (B.obsLaw 0) ∧ ∫ k, sqNorm (B.termM F k) ∂B.obsLaw 0 ≤ E * B.ε ^ 2 * 𝒩
  normR : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
    Integrable (fun ω => sqNorm (B.termR F (B.path H ω))) P ∧ ∫ ω, sqNorm (B.termR F (B.path H ω)) ∂P ≤ E * B.ε ^ 2 * 𝒩
  normY : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
    Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧ ∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P ≤ E * B.ε ^ 2 * B.K * 𝒩

/-- `k Ξ^a ≤ Ξ^A`. -/
theorem absorb {X k a A : ℝ} (hX : 2 ≤ X) (hk : 0 ≤ k) (h : 2 * k + a ≤ A) : k * X ^ a ≤ X ^ A := by
  have h0 : 0 < X := two_pos.trans_le hX
  refine (mul_le_mul_of_nonneg_right (le_rpow_self hX hk) (Real.rpow_nonneg h0.le _)).trans ?_
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) h

theorem absorb' {X k A : ℝ} (hX : 2 ≤ X) (hk : 0 ≤ k) (h : 2 * k ≤ A) : k ≤ X ^ A := by
  simpa using absorb (a := 0) hX hk (by linarith)

private theorem rpow_mono {X a A : ℝ} (hX : 2 ≤ X) (h : a ≤ A) : X ^ a ≤ X ^ A := Real.rpow_le_rpow_of_exponent_le (by linarith) h

private theorem inv_cube (r : ℝ) (hr : 0 ≤ r) : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
  rw [Real.rpow_neg hr]
  norm_cast

private theorem kernel_le {B : LowerBlock} {A K t : ℝ} (hr : 0 < B.r₀) (hl : 1 ≤ B.len t) (hK : 0 ≤ K) (hKA : 64 * K ≤ A)
    (h : ∀ x, |B.fKer t x| + |B.kKer t x| + B.len t * B.gradAt (B.kKer t) x ≤ K * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ 7) :
    ∑ x, |B.kKer t x| * wt (B.len t) x ≤ A ∧ (∀ x, |B.kKer t x| ≤ A * (B.len t ^ 3)⁻¹) ∧ ∀ i, ∑ x, |torusDiff i (B.kKer t) x| ≤ A * (B.len t)⁻¹ := by
  have hl0 := B.len_pos hr t
  have hg (z : TorusSite B.N) : 0 ≤ B.len t * B.gradAt (B.kKer t) z := mul_nonneg hl0.le (Real.sqrt_nonneg _)
  have h1 (z : TorusSite B.N) : |B.kKer t z| ≤ K * (B.len t ^ 3)⁻¹ * (wt (B.len t) z ^ (1 + 6))⁻¹ := by
    refine le_trans ?_ ((h z).trans_eq ?_)
    · linarith [abs_nonneg (B.fKer t z), hg z]
    · rw [inv_cube _ hl0.le, div_eq_mul_inv]
      rfl
  have h2 (i : Fin 3) (z : TorusSite B.N) : |torusDiff i (B.kKer t) z| ≤ (B.len t)⁻¹ * (K * (B.len t ^ 3)⁻¹) * (wt (B.len t) z ^ (0 + 6))⁻¹ := by
    have h3 : |torusDiff i (B.kKer t) z| ≤ B.gradAt (B.kKer t) z := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => torusDiff j (B.kKer t) z ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
    have h4 : B.len t * B.gradAt (B.kKer t) z ≤ K * (B.len t ^ 3)⁻¹ * (wt (B.len t) z ^ 7)⁻¹ := by
      refine le_trans ?_ ((h z).trans_eq ?_)
      · linarith [abs_nonneg (B.fKer t z), abs_nonneg (B.kKer t z)]
      · rw [inv_cube _ hl0.le, div_eq_mul_inv]
        rfl
    have h5 : (wt (B.len t) z ^ 7)⁻¹ ≤ (wt (B.len t) z ^ (0 + 6))⁻¹ := inv_anti₀ (pow_pos (wt_pos hl0 z) _) (pow_le_pow_right₀ (one_le_wt hl0 z) (by norm_num))
    refine h3.trans ?_
    rw [mul_assoc, le_inv_mul_iff₀ hl0]
    exact h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have e : 64 * (K * (B.len t ^ 3)⁻¹) * B.len t ^ 3 = 64 * K := by field_simp
  refine ⟨?_, fun x => ?_, fun i => ?_⟩
  · have h3 := wsum_le_of_abs_le hl 1 (by positivity) h1
    simp only [wsum, pow_one] at h3
    exact h3.trans (e.trans_le hKA)
  · refine (h1 x).trans ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_wt hl0 x)))).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h3 := wsum_le_of_abs_le hl 0 (by positivity) (h2 i)
    simp only [wsum, pow_zero, mul_one] at h3
    refine h3.trans ?_
    calc _ = 64 * K * (B.len t)⁻¹ := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKA (by positivity)

private theorem linear_le {B : LowerBlock} {a t : ℝ} (hr : 0 < B.r₀) (h0 : 0 ≤ B.σ t) (h1 : B.σ t ≤ a * B.ε * B.len t ^ (3 - B.α)) {u ρ : ℝ}
    (h2 : |u| ≤ a * B.len t ^ (-((3 - B.α) / 2)) * ρ) : (B.σ t * u) ^ 2 ≤ a ^ 4 * B.ε ^ 2 * B.len t ^ (3 - B.α) * ρ ^ 2 := by
  have hl := B.len_pos hr t
  have e : B.len t ^ (3 - B.α) * B.len t ^ (-((3 - B.α) / 2)) = B.len t ^ ((3 - B.α) / 2) := by
    rw [← Real.rpow_add hl]
    congr 1
    ring
  have e2 : (B.len t ^ ((3 - B.α) / 2)) ^ 2 = B.len t ^ (3 - B.α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    congr 1
    push_cast
    ring
  have h3 : |B.σ t * u| ≤ a ^ 2 * B.ε * B.len t ^ ((3 - B.α) / 2) * ρ := by
    rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (h0.trans h1)).trans_eq ?_
    rw [← e]
    ring
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq ?_
  rw [← e2]
  ring

private theorem size_le {B : LowerBlock} {Cr E s t : ℝ} {m : ℕ} (hr : 0 < B.r₀) (hα : B.α ≤ 3) (hCr : 0 < Cr) (hE : Cr * 2 ^ m ≤ E) (hst : s ≤ t) {k : B.Fld} {x : TorusSite B.N} {I : ℝ}
    (h : I ≤ Cr * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ m) : I ≤ E * B.ρ s k x ^ m := by
  have hρ := one_le_rho hr s k x
  have g3 : Real.exp (-((3 - B.α) * (t - s) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have g4 : 1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x ≤ 2 * B.ρ s k x := by nlinarith
  have g5 : 0 ≤ 1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x := by positivity
  calc _ ≤ Cr * (2 * B.ρ s k x) ^ m := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g5 g4 m) hCr.le)
    _ = Cr * 2 ^ m * B.ρ s k x ^ m := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (pow_nonneg (zero_le_one.trans hρ) _)

private theorem exists_min {a b c d e f g h i j : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j) :
    ∃ T : ℝ, 0 < T ∧ T ≤ a ∧ T ≤ b ∧ T ≤ c ∧ T ≤ d ∧ T ≤ e ∧ T ≤ f ∧ T ≤ g ∧ T ≤ h ∧ T ≤ i ∧ T ≤ j := by
  refine ⟨min a (min b (min c (min d (min e (min f (min g (min h (min i j)))))))), by positivity, ?_⟩
  simpa only [le_min_iff] using le_refl (min a (min b (min c (min d (min e (min f (min g (min h (min i j)))))))))

private theorem exists_max {a b c d e f g h i j : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j) :
    ∃ T : ℝ, 0 < T ∧ a ≤ T ∧ b ≤ T ∧ c ≤ T ∧ d ≤ T ∧ e ≤ T ∧ f ≤ T ∧ g ≤ T ∧ h ≤ T ∧ i ≤ T ∧ j ≤ T :=
  ⟨a + b + c + d + e + f + g + h + i + j, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **All bounds in the setting of the section.** -/
theorem eventually_data (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt) (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt)
    (h6 : Phi44Eps.LowerTermNorms.Stmt) : ForLowerConstants fun S G => ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ C₁ : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ε : ℝ) (g : ℝ≥0∞) (R : ℝ), ∃ n₀ : ℕ, ∀ B : LowerBlock, B.ε = ε → B.g = g → B.cΞ = cΞ → n₀ ≤ B.N → B.Setting S G εstar R →
        Facts S G c C B R ∧ Data B (B.Ξ ^ A) ∧ ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput C₁ F 𝒩 → Coeff B (B.Ξ ^ A) F 𝒩 := by
  obtain ⟨a₃, ha₃, h3⟩ := squareSize
  obtain ⟨a₇, ha₇, h7⟩ := lowerKernels 7 0
  obtain ⟨a₈, ha₈, h8⟩ := lowerSmoothing
  obtain ⟨M, hM, hd⟩ := LowerFree.exists_d_bounds
  filter_upwards [h1, h2, h4, h5, h6, lowerWeightsTruncated, eventually_facts] with Cw h1 h2 h4 h5 h6 h9 h10 G
  refine ((((h1 G).and (h2 G)).and ((h4 G).and (h5 G))).and (((h6 G).and (h9 G)).and (h10 G))).mono fun S _ h => ?_
  obtain ⟨⟨⟨⟨a₁, ha₁, h1⟩, a₂, ha₂, h2⟩, ⟨a₄, ha₄, h4⟩, h5⟩, ⟨h6, h9⟩, hS, c, C, e₁₀, hc, hC, he₁₀, h10⟩ := h
  refine ⟨c, C, hc, hC, fun C₁ => ?_⟩
  obtain ⟨a₅, ha₅, h5⟩ := h5 C₁ 21
  obtain ⟨a₆, ha₆, h6⟩ := h6 C₁
  obtain ⟨a₉, ha₉, h9⟩ := h9 C₁ 1 20
  choose Cr hCr hsize using fun m : ℕ => exists_size G (C := C) hc m
  set Cs : ℝ := ∑ m ∈ range 9, Cr m * 2 ^ m with hCs
  have hCs0 : 0 < Cs := sum_pos (fun m _ => by have := hCr m; positivity) ⟨0, by simp⟩
  obtain ⟨T, hT0, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := exists_max ha₁ (show 0 < 2 * 12 + (a₂ + a₂) by positivity) (show 0 < 4 * a₃ by positivity) ha₄ ha₅ ha₆ (show 0 < 2 * 64 + a₇ by positivity) ha₈ ha₉
    (show 0 < 2 * Cs + 2 * M + 2 * C by positivity)
  refine ⟨T, hT0, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, h1⟩ := h1 cΞ hcΞ
  obtain ⟨e₂, he₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨e₃, he₃, h3⟩ := h3 cΞ hcΞ
  obtain ⟨e₄, he₄, h4⟩ := h4 cΞ hcΞ
  obtain ⟨e₅, he₅, h5⟩ := h5 cΞ hcΞ
  obtain ⟨e₆, he₆, h6⟩ := h6 cΞ hcΞ
  obtain ⟨e₇, he₇, h7⟩ := h7 cΞ hcΞ
  obtain ⟨e₈, he₈, h8⟩ := h8 cΞ hcΞ
  obtain ⟨e₉, he₉, h9⟩ := h9 cΞ hcΞ
  obtain ⟨e', he', m₁, m₂⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ 2 ^ (-cΞ⁻¹) := ⟨min 1 (2 ^ (-cΞ⁻¹)), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨e, he, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀⟩ := exists_min he₁ he₂ he₃ he₄ he₅ he₆ he₇ he₈ he₉ he₁₀
  refine ⟨min e e', lt_min he he', fun ε g R => ?_⟩
  obtain ⟨n₀, h6⟩ := h6 ε g R
  refine ⟨n₀, fun B hBε hBg hBc hBn hB => ?_⟩
  have hB' := hB.mono (min_le_right e e')
  replace hB := hB.mono (min_le_left e e')
  have hF := h10 B R (hB.mono l₁₀)
  obtain ⟨hlen, hside⟩ := hB'.lengths hS m₁
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hg := hF.param
  have hα := alpha_bounds hε hε1
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hε (hBc ▸ hB'.ε_lt.le.trans m₂)
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hl := LowerIdentity.last_nonneg (B := B) hε
  replace h1 := h1 B R hBc (hB.mono l₁)
  replace h2 := h2 B R hBc (hB.mono l₂)
  replace h3 := h3 B hBc hε (hB.ε_lt.trans_le l₃) hlen hside
  replace h4 := h4 B R hBc (hB.mono l₄)
  replace h5 := h5 B R hBc (hB.mono l₅)
  replace h6 := h6 B hBε hBg hBc hBn (hB.mono l₆)
  replace h7 := h7 B hBc hε (hB.ε_lt.trans_le l₇) hlen hside
  replace h8 := h8 B hBc hε (hB.ε_lt.trans_le l₈) hlen hside
  replace h9 := h9 B R hBc (hB.mono l₉)
  have hE0 : 0 < B.Ξ ^ T := Real.rpow_pos_of_pos hΞ0 _
  have hρ (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  have hr2 : B.r₀ ^ (-2 : ℝ) = (B.r₀⁻¹) ^ 2 := by
    rw [Real.rpow_neg hr.le, inv_pow]
    norm_cast
  have hL (x : TorusSite B.N) : 0 ≤ B.lZero x := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (wt_pos hr x).le _)
  refine ⟨hF, ?_, fun F 𝒩 hin => ?_⟩
  · constructor
    case two_le => exact hΞ
    case one_le => exact Real.one_le_rpow (by linarith) hT0.le
    case mass => exact fun t => (hF.mass_le t).trans (absorb' hΞ hC.le (by linarith))
    case inv_mass => exact fun t => ((hd B hε hε1 hr t).1).trans (mul_le_mul_of_nonneg_right (absorb' hΞ hM.le (by linarith)) (Real.rpow_nonneg (B.len_pos hr t).le _))
    case sigma_nonneg => exact fun t ht => (h3 t ht).1
    case square =>
      exact fun t ht k x => ((h3 t ht).2.2 k x).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rpow_mono hΞ (by linarith)) hε.le) (sq_nonneg _))
    case linear =>
      intro t ht k x
      obtain ⟨f1, f2, f3⟩ := h3 t ht
      refine (linear_le hr f1 f2 (f3 k x).1).trans ?_
      have e1 : (B.Ξ ^ a₃) ^ 4 ≤ B.Ξ ^ T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΞ0.le]
        exact rpow_mono hΞ (by push_cast; linarith)
      have e2 := Real.rpow_nonneg (B.len_pos hr t).le (3 - B.α)
      gcongr
    case kernel =>
      exact fun t ht => kernel_le hr (hF.one_le t ⟨by linarith [ht.1], ht.2⟩) (Real.rpow_nonneg hΞ0.le a₇) (absorb hΞ (by norm_num) t₇) (h7 t t ht.1 le_rfl ht.2).1
    case smooth =>
      intro t ht v
      refine (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ((h8 t t ht.1 le_rfl ht.2 v).1.trans ?_)
      have := B.len_pos hr t
      have := rpow_mono hΞ t₈
      gcongr
    case size =>
      intro m hm s t hs hst ht k x
      obtain ⟨g1, g2⟩ := (hsize m S B R hF t (by linarith) ht x).1 s (by linarith) hst k
      refine ⟨g1, size_le hr (by linarith [hα.2]) (hCr m) ?_ hst g2⟩
      have g3 : Cr m * 2 ^ m ≤ Cs := single_le_sum (f := fun m => Cr m * 2 ^ m) (fun i _ => by have := hCr i; positivity) (mem_range.2 (by omega))
      exact g3.trans (absorb' hΞ hCs0.le (by linarith))
    case fluct =>
      intro k a Ω _ P φ H hch
      obtain ⟨g1, g2⟩ := h1 k a Ω P φ H hch
      refine ⟨g1, g2.trans ?_⟩
      have := rpow_mono hΞ t₁
      have : 0 ≤ ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20 := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hρ 0 k x) _)
      gcongr
    case smooth_psi => exact fun x => (h4 x).1
    case dpsi =>
      intro x k y
      refine ((h4 x).2 k y y).1.trans ?_
      have := rpow_mono hΞ t₄
      have := hL (x - y)
      gcongr
    case ddpsi =>
      intro x k y y'
      refine ((h4 x).2 k y y').2.trans ?_
      have := rpow_mono hΞ t₄
      have := hL (x - y)
      have := hL (x - y')
      gcongr
    case gradM =>
      intro F k
      refine (sqGrad_termM_le hε hε1 hg hr (Real.rpow_nonneg hΞ0.le a₂) (fun t h0 ht k a v Ω _ P φ H hch => h2 0 t le_rfl h0 ht k a v Ω P φ H hch) (fun t ht => (h3 t ht).1) F k).trans ?_
      have g1 : 12 * (B.Ξ ^ a₂) ^ 2 ≤ B.Ξ ^ T := by
        rw [sq, ← Real.rpow_add hΞ0]
        exact absorb hΞ (by norm_num) t₂
      have g2 : 0 ≤ ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20 := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hρ 0 k x) _)
      calc _ = 12 * (B.Ξ ^ a₂) ^ 2 * B.ε ^ 2 * (B.r₀⁻¹) ^ 2 * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20 := by ring
        _ ≤ _ := by gcongr
  · obtain ⟨g1, ⟨g2, g2'⟩, ⟨g3, g3'⟩, g4, g4'⟩ := h5 F 𝒩 hin
    have h9' := h9 F 𝒩 hin
    have h6' := h6 F 𝒩 hin
    obtain ⟨C₂, -, hadm⟩ := hin
    have hN := hadm.pos
    have hd0 := hF.d_pos 0
    have m5 := rpow_mono hΞ t₅
    have m6 := rpow_mono hΞ t₆
    have m9 := rpow_mono hΞ t₉
    obtain ⟨Ω₀, _, P₀, φ₀, H₀, hch₀⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg (LowerIdentity.isChainBase_top B.N)
    replace hch₀ : B.IsChain φ₀ H₀ P₀ := hch₀
    constructor
    case trial => exact hadm.trial
    case pos => exact hN
    case smooth => exact g1
    case weight =>
      obtain ⟨f1, f2⟩ := h9' Ω₀ P₀ φ₀ H₀ hch₀ (fun _ => 0) fun _ => ⟨le_rfl, hl⟩
      simp only [Finset.univ_unique, Finset.prod_singleton] at f1 f2
      have hm : Measurable fun k : B.Fld => ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20 :=
        Finset.measurable_fun_sum _ fun x _ => ((measurable_wbar hadm.trial x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)
      rw [← lintegral_obs hF hch₀ 0 hm.ennreal_ofReal]
      exact lintegral_le_of_integral (f := fun ω => ∑ x, B.wbar F (H₀ (B.len 0) ω) x ^ 2 * B.ρ 0 (H₀ (B.len 0) ω) x ^ 20)
        (fun ω => sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hρ 0 _ x) _)) f1 (f2.trans (mul_le_mul_of_nonneg_right m9 hN.le))
    case first =>
      refine lintegral_le_of_integral (fun k => sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (pow_nonneg (hρ 0 k x) _) (wt_pos hr _).le) (sq_nonneg _)) g2 (g2'.trans ?_)
      gcongr
    case mixed =>
      refine lintegral_le_of_integral (fun k => sum_nonneg fun x _ => mul_nonneg (pow_nonneg (hρ 0 k x) _) (sum_nonneg fun i _ => sum_nonneg fun y _ => sq_nonneg _)) g3 (g3'.trans ?_)
      rw [hr2]
      gcongr
    case second =>
      refine lintegral_le_of_integral (fun k => sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg (mul_nonneg (pow_nonneg (hρ 0 k x) _) (wt_pos hr _).le) (sq_nonneg _))
        g4 (g4'.trans ?_)
      gcongr
    case normM =>
      obtain ⟨⟨f1, f2⟩, -⟩ := h6' Ω₀ P₀ φ₀ H₀ hch₀
      exact ⟨f1, f2.trans (by gcongr)⟩
    case normR =>
      intro Ω _ P φ H hch
      obtain ⟨-, ⟨f1, f2⟩, -⟩ := h6' Ω P φ H hch
      exact ⟨f1, f2.trans (by gcongr)⟩
    case normY =>
      intro Ω _ P φ H hch
      obtain ⟨-, -, f1, f2⟩ := h6' Ω P φ H hch
      exact ⟨f1, f2.trans (by gcongr)⟩

end Phi44Eps.Proofs.LowerStep
