module

public import Phi44Eps.Statements.S20.ChainStatements
public import Phi44Eps.Statements.S20.DerivativeStatements
public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S20.Derivatives.Coefficient
import Phi44Eps.Proofs.S20.Derivatives.FluctuationTerm
import Phi44Eps.Proofs.S20.Derivatives.MeanTerm
import Phi44Eps.Proofs.S20.Derivatives.Smooth
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The norms of `ℳ`, `ℛ` and `𝒴`

Paper `paper/phi44eps.tex`, e.lower.MR, line 9276, Step 1 of the proof of Proposition 20.4.

* `ℳ`: Lemma 20.12 bounds `|ℳ|²` for every value of `h_0` by `(2 Ξ^C ε)² ∑ₓ w̄(x)² ρ_0(x)^{20}` (`MeanTerm`).
* `ℛ`: Lemma 20.13 and the bound of `∂w̄` (`FluctuationTerm`).
* `𝒴`: the kernels `k_t`, `k_s` of levels with `|t-s| > log 2Ξ` are orthogonal (`SquareTerm`), so the square of the integral over the levels loses only a power of `Ξ`.

The hypotheses of the target are Lemma 20.12, Lemma 20.13 and the size of the square.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerKernel MovingWeights LowerIdentity

variable {B : LowerBlock}

private theorem sqNorm_nonneg (v : B.Fld) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _

/-- A bound for every value of `h_0` gives a bound of the mean. -/
private theorem termM_bound (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {D C : ℝ} (hD : 0 ≤ D)
    (h : ∀ k, sqNorm (B.termM F k) ≤ D * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P)
    (hS : Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 20) P ∧ ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 20 ∂P ≤ C) :
    Integrable (fun k => sqNorm (B.termM F k)) (B.obsLaw 0) ∧ ∫ k, sqNorm (B.termM F k) ∂B.obsLaw 0 ≤ D * C := by
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  have hH := hd.obs_meas 0
  let S : B.Fld → ℝ := fun k => ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20
  have hSm : Measurable S := Finset.measurable_sum _ fun x _ => ((measurable_wbar hF x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)
  have hgr (x y : TorusSite B.N) : Measurable fun k => B.grad 0 (fun k' => B.psiBar k' x) k y := by
    have hc := contDiff_psiBar hε hε1 hg hr x
    have h1 : (fun k => B.grad 0 (fun k' => B.psiBar k' x) k y) = fun k => fderiv ℝ (fun k' => B.psiBar k' x) k (cutColumn B.N B.ε (B.len 0) y) :=
      funext fun k => grad_eq (hc.differentiable two_ne_zero) 0 k y
    rw [h1]
    exact ((hc.continuous_fderiv two_ne_zero).clm_apply continuous_const).measurable
  have hMm : Measurable fun k => sqNorm (B.termM F k) :=
    Finset.measurable_sum _ fun y _ => Measurable.pow_const (Finset.measurable_sum _ fun x _ => (measurable_wbar hF x).mul (hgr x y)) 2
  have hSi : Integrable S (B.obsLaw 0) := by
    rw [← map_obs hε hε1 hg hr hch 0]
    exact (integrable_map_measure hSm.aestronglyMeasurable hH.aemeasurable).2 hS.1
  have hSe : ∫ k, S k ∂B.obsLaw 0 ≤ C := by
    rw [← map_obs hε hε1 hg hr hch 0, integral_map hH.aemeasurable hSm.aestronglyMeasurable]
    exact hS.2
  have hi : Integrable (fun k => sqNorm (B.termM F k)) (B.obsLaw 0) :=
    (hSi.const_mul D).mono' hMm.aestronglyMeasurable (.of_forall fun k => (Real.norm_of_nonneg (sqNorm_nonneg _)).trans_le (h k))
  refine ⟨hi, (integral_mono hi (hSi.const_mul D) h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hSe hD

/-- The kernels `k_t` have bounded mass. -/
private theorem sum_kKer_le {E : ℝ} (hE : 0 ≤ E) {t : ℝ} (hr : 0 < B.r₀) (hl : 1 ≤ B.len t)
    (h : ∀ x, |B.fKer t x| + |B.kKer t x| + B.len t * B.gradAt (B.kKer t) x ≤ E * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ 6) : ∑ x, |B.kKer t x| ≤ E * 64 := by
  have hl0 := B.len_pos hr t
  have h6 (z : TorusSite B.N) : |B.kKer t z| ≤ E * B.len t ^ (-3 : ℝ) * (wt (B.len t) z ^ (0 + 6))⁻¹ := by
    refine le_trans ?_ ((h z).trans_eq (div_eq_mul_inv _ _))
    have h7 : 0 ≤ B.len t * B.gradAt (B.kKer t) z := mul_nonneg hl0.le (Real.sqrt_nonneg _)
    linarith [abs_nonneg (B.fKer t z)]
  have h7 := wsum_le_of_abs_le hl 0 (by positivity) h6
  simp only [wsum, pow_zero, mul_one] at h7
  refine h7.trans_eq ?_
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hl0.le, Real.rpow_natCast]
  field_simp

private theorem log_two_mul_le {X : ℝ} (h : 2 ≤ X) : 0 ≤ Real.log (2 * X) ∧ Real.log (2 * X) ≤ X ^ (2 : ℝ) := by
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  rw [Real.rpow_two]
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < 2 * X by linarith)]

private theorem rpow_mul_le {X a b c : ℝ} (h : 2 ≤ X) (hc : a + b ≤ c) : X ^ a * X ^ b ≤ X ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc

private theorem exists_min {a b c d e f g h : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    ∃ T : ℝ, 0 < T ∧ T ≤ a ∧ T ≤ b ∧ T ≤ c ∧ T ≤ d ∧ T ≤ e ∧ T ≤ f ∧ T ≤ g ∧ T ≤ h := by
  refine ⟨min a (min b (min c (min d (min e (min f (min g h)))))), by positivity, ?_⟩
  simpa only [le_min_iff] using le_refl (min a (min b (min c (min d (min e (min f (min g h)))))))

/-- The constant of `ℳ`. -/
private theorem const_M {X a b T ε n : ℝ} (hX : 2 ≤ X) (hn : 0 ≤ n) (hT : 2 + 2 * a + b ≤ T) : (2 * X ^ a * ε) ^ 2 * (X ^ b * n) ≤ X ^ T * ε ^ 2 * n := by
  have h0 : 0 < X := by linarith
  have h1 : (2 : ℝ) ^ 2 ≤ X ^ (2 : ℝ) := by rw [Real.rpow_two]; exact pow_le_pow_left₀ zero_le_two hX 2
  have h2 : (X ^ a) ^ 2 = X ^ (2 * a) := by rw [two_mul, Real.rpow_add h0, sq]
  calc _ = (2 : ℝ) ^ 2 * (X ^ (2 * a) * X ^ b) * (ε ^ 2 * n) := by rw [← h2]; ring
    _ ≤ X ^ (2 : ℝ) * X ^ (2 * a + b) * (ε ^ 2 * n) := by
        rw [Real.rpow_add h0 (2 * a) b]
        gcongr
    _ ≤ X ^ T * (ε ^ 2 * n) := mul_le_mul_of_nonneg_right (rpow_mul_le hX (by linarith)) (by positivity)
    _ = _ := by ring

/-- The constant of `ℛ`. -/
private theorem const_R {X a b c T ε n r d : ℝ} (hX : 2 ≤ X) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : d * r ≤ c) (hT : a + b + 2 * c ≤ T) : X ^ a * ε ^ 2 * r * (X ^ b * d * n) ≤ X ^ T * ε ^ 2 * n := by
  have h0 : 0 < X := by linarith
  calc _ = X ^ a * X ^ b * (d * r) * (ε ^ 2 * n) := by ring
    _ ≤ X ^ (a + b) * X ^ (2 * c) * (ε ^ 2 * n) := by
        rw [Real.rpow_add h0 a b]
        have := hd.trans (le_rpow_self hX hc)
        gcongr
    _ ≤ X ^ T * (ε ^ 2 * n) := mul_le_mul_of_nonneg_right (rpow_mul_le hX hT) (by positivity)
    _ = _ := by ring

/-- The constant of `𝒴`. -/
private theorem const_Y {X a b T ε n l l' K : ℝ} (hX : 2 ≤ X) (hn : 0 ≤ n) (hl : 0 ≤ l) (hlK : l ≤ K) (hl0 : 0 ≤ l') (hl' : l' ≤ X ^ (2 : ℝ)) (hT : 3 + 4 * a + b ≤ T) :
    2 * l' * ((X ^ a) ^ 2 * ε) ^ 2 * (l * (X ^ b * n)) ≤ X ^ T * ε ^ 2 * K * n := by
  have h0 : 0 < X := by linarith
  have h2 : (X ^ a) ^ 4 = X ^ (4 * a) := by rw [mul_comm, Real.rpow_mul h0.le]; norm_cast
  have h3 : X ^ (3 : ℝ) = X * X ^ (2 : ℝ) := by rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add h0, Real.rpow_one]
  calc _ = 2 * l' * (X ^ (4 * a) * X ^ b) * (ε ^ 2 * n) * l := by rw [← h2]; ring
    _ ≤ X * X ^ (2 : ℝ) * (X ^ (4 * a) * X ^ b) * (ε ^ 2 * n) * K := by gcongr
    _ = X ^ (3 : ℝ) * X ^ (4 * a + b) * (ε ^ 2 * n * K) := by rw [h3, Real.rpow_add h0 (4 * a) b]; ring
    _ ≤ X ^ T * (ε ^ 2 * n * K) := mul_le_mul_of_nonneg_right (rpow_mul_le hX (by linarith)) (by have := hl.trans hlK; positivity)
    _ = _ := by ring

end CoarseDeriv

open CoarseDeriv LowerKernel MovingWeights LowerIdentity

/-- **The norms of `ℳ`, `ℛ`, `𝒴`** (e.lower.MR). -/
theorem lowerTermNorms_of (h1 : Phi44Eps.LowerResponse.Stmt) (h2 : Phi44Eps.LowerFluctuation.Stmt) (h3 : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerTermNorms.Stmt := by
  obtain ⟨a₃, ha₃, h3'⟩ := h3
  obtain ⟨a₄, ha₄, hk⟩ := lowerKernels 6 0
  filter_upwards [h1, h2, lowerDerivativesCoefficient_of h1 h2 ⟨a₃, ha₃, h3'⟩, lowerWeightsTruncated, eventually_facts] with Cw h1 h2 h5 h6 h7 G
  refine ((((h1 G).and (h2 G)).and ((h5 G).and (h6 G))).and (h7 G)).mono fun S _ h C₁ => ForLowerBlocks.toLarge ?_
  obtain ⟨⟨⟨⟨a₁, ha₁, h1⟩, a₂, ha₂, h2⟩, h5, h6⟩, hS, c, C, e₇, hc, hC, he₇, h7⟩ := h
  obtain ⟨a₅, ha₅, h5⟩ := h5 C₁ 20
  obtain ⟨b₁, hb₁, hM⟩ := h6 C₁ 1 20
  obtain ⟨b₂, hb₂, hY⟩ := h6 C₁ 1 4
  let A : ℝ := a₄ + 2 * 64 + a₃
  let T : ℝ := (2 + 2 * a₁ + b₁) + (a₂ + a₅ + 2 * C) + (3 + 4 * A + b₂)
  have hA : 0 < A := by positivity
  refine ⟨T, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, h1⟩ := h1 cΞ hcΞ
  obtain ⟨e₂, he₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨e₃, he₃, h3⟩ := h3' cΞ hcΞ
  obtain ⟨e₄, he₄, hk⟩ := hk cΞ hcΞ
  obtain ⟨e₅, he₅, h5⟩ := h5 cΞ hcΞ
  obtain ⟨e₆, he₆, hM⟩ := hM cΞ hcΞ
  obtain ⟨e₈, he₈, hY⟩ := hY cΞ hcΞ
  obtain ⟨e₉, he₉, m₁, m₂⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ 2 ^ (-cΞ⁻¹) := ⟨min 1 (2 ^ (-cΞ⁻¹)), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨e, he, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩ := exists_min he₁ he₂ he₃ he₄ he₅ he₆ he₇ he₈
  refine ⟨min e e₉, lt_min he he₉, fun B R hBc hB F 𝒩 hin Ω _ P φ H hch => ?_⟩
  have hB₉ := hB.mono (min_le_right e e₉)
  replace hB := hB.mono (min_le_left e e₉)
  have hF := h7 B R (hB.mono l₇)
  obtain ⟨hlen, hside⟩ := hB₉.lengths hS m₁
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hg := hF.param
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hε (hBc ▸ hB₉.ε_lt.le.trans m₂)
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hl := last_nonneg (B := B) hε
  replace h1 := h1 B R hBc (hB.mono l₁)
  replace h2 := h2 B R hBc (hB.mono l₂)
  replace h3 := h3 B hBc hε (hB.ε_lt.trans_le l₃) hlen hside
  replace hk := hk B hBc hε (hB.ε_lt.trans_le l₄) hlen hside
  obtain ⟨hw, ⟨h5i, h5⟩, -⟩ := h5 B R hBc (hB.mono l₅) F 𝒩 hin
  replace hM := hM B R hBc (hB.mono l₆) F 𝒩 hin Ω P φ H hch (fun _ => 0) fun _ => ⟨le_rfl, hl⟩
  replace hY (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) := hY B R hBc (hB.mono l₈) F 𝒩 hin Ω P φ H hch (fun _ => t) fun _ => ht
  simp only [Finset.univ_unique, Finset.prod_singleton] at hM hY
  obtain ⟨C₂, -, hadm⟩ := hin
  have hn := hadm.pos.le
  refine ⟨?_, ?_, ?_⟩
  · have h := termM_bound hε hε1 hg hr hadm.trial (sq_nonneg _) (sqNorm_termM_le hε hε1 hg hr (hF.one_le 0 ⟨by norm_num, hl⟩) (Real.rpow_nonneg hΞ0.le a₁)
      (fun t h0 ht => h1 0 t le_rfl h0 ht) (fun t ht => (h3 t ht).1) F) hch hM
    exact ⟨h.1, h.2.trans (const_M hΞ hn (by simp only [T]; linarith))⟩
  · have h := termR_bound hε hε1 hr hg (Real.rpow_nonneg hΞ0.le a₂) hw (fun k a Ω _ P φ H hch => h2 k a Ω P φ H hch) h5i h5 hch
    have hd : B.d 0 * B.r₀ ^ B.α ≤ C := by
      have := hF.mass_le 0
      rwa [LowerBlock.len_zero] at this
    exact ⟨h.1, h.2.trans (const_R hΞ hn hC.le hd (by simp only [T]; linarith))⟩
  · obtain ⟨hlog0, hlog⟩ := log_two_mul_le hΞ
    have hkA (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) : ∑ x, |B.kKer t x| ≤ B.Ξ ^ A := by
      refine (sum_kKer_le (Real.rpow_nonneg hΞ0.le a₄) hr (hF.one_le t ⟨by linarith [ht.1], ht.2⟩) (hk t t ht.1 le_rfl ht.2).1).trans ?_
      refine (mul_le_mul_of_nonneg_left (le_rpow_self hΞ (by norm_num : (0 : ℝ) ≤ 64)) (Real.rpow_nonneg hΞ0.le a₄)).trans (rpow_mul_le hΞ ?_)
      simp only [A]
      linarith
    have horth (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) (s : ℝ) (hs : s ∈ Set.Icc 0 B.last) (h : Real.log (2 * B.Ξ) < |t - s|) : B.mat (B.symF t) * B.mat (B.symF s) = 0 := by
      rcases le_total s t with hst | hst
      · exact (hk s t hs.1 hst ht.2).2.2.2.2.2.2 h
      · have h8 := (hk t s ht.1 hst hs.2).2.2.2.2.2.2 (by rwa [abs_sub_comm])
        have h9 (f g : ℝ → ℝ) : B.mat f * B.mat g = B.mat (f * g) := (torusFunctionalCalculus B.N).1 f g
        rw [h9, mul_comm, ← h9, h8]
    have hsq (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) : 0 ≤ B.σ t ∧ ∀ (k : B.Fld) (x : TorusSite B.N), B.σ t * B.u t k x ^ 2 ≤ B.Ξ ^ A * B.ε * B.ρ t k x ^ 2 := by
      refine ⟨(h3 t ht).1, fun k x => ((h3 t ht).2.2 k x).2.trans ?_⟩
      have h10 : B.Ξ ^ a₃ ≤ B.Ξ ^ A := Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [A]; linarith)
      gcongr
    have h := termY_bound hε hε1 hr hg (D := 2 * Real.log (2 * B.Ξ) * ((B.Ξ ^ A) ^ 2 * B.ε) ^ 2) (by positivity) (mul_nonneg (Real.rpow_nonneg hΞ0.le b₂) hn) (measurable_wbar hadm.trial)
      (fun p hp => sqNorm_termY_le hε hε1 hr hlog0 hkA horth hsq F hp) hch hY
    exact ⟨h.1, h.2.trans (const_Y hΞ hn hl (by rw [LowerBlock.last]; linarith) hlog0 hlog (by simp only [T]; linarith))⟩

end Phi44Eps.Proofs
