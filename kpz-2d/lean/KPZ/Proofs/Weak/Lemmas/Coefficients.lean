module

public import KPZ.Statements.Weak.Lemmas.Coefficients
import KPZ.Proofs.Weak.Lemmas.Coefficients.Tools
import KPZ.Proofs.Weak.Lemmas.Coefficients.Steps
import KPZ.Proofs.Weak.Lemmas.Coefficients.Limits
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec06.Expansion.LengthChoice
import KPZ.Proofs.Sec06.Expansion.GaussianLimit
import KPZ.Proofs.Sec06.Expansion.LimitTails
import KPZ.Proofs.Sec06.Expansion.FiniteTails
import KPZ.Proofs.Sec06.Expansion.Variation

/-!
# Paper 1, Lemma 6.5: from polynomials to an expansion

Proof of `KPZ.Weak.CoefficientsFromPolynomials.Stmt`, following the four steps of the paper:
Step 1 (successive approximants are close, by interpolation at every value of the coupling) is
`Coefficients.torus_cauchy` and `coefficientLimit_geometric`; Step 2 (the remainder) is
`Coefficients.remainder_le` at the length of `logarithmic_length`; Step 3 (the limits on the plane
and the rate in `d` and `l`) is `Coefficients.plane_cauchy` and `Coefficients.select_length`;
Step 4 (Gaussian moments) is `gaussianTail_of_approximation` and `observationMoment_of_exit`.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Weak

open Expansion Coefficients

/-- **Step 2** with explicit constants: at a length `N` with `e^{-θ₁N} ≤ u^{k+1}` and
`(1+N)^{C₀}(u^{k+2} + e^{-cN}) ≤ 2u^{k+1}`, the remainder is at most `C u^{k+1}`. -/
private theorem remainder_step {n k N : ℕ} {u C₀ G Cb Crem C c θ₁ r : ℝ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hC₀ : 0 < C₀) (hG : 0 ≤ G) (hCb : 0 ≤ Cb) (hr : 0 ≤ r)
    (hr₁ : r ≤ 1) (hCremdef : Crem = 2 * C₀ + (k + 1) * G + (G + Cb)) (hCremC : Crem ≤ C)
    (hrN : r ^ N = Real.exp (-θ₁ * N)) (hθu : Real.exp (-θ₁ * N) ≤ u ^ (k + 1))
    (hsum : (1 + (N : ℝ)) ^ C₀ * (u ^ (k + 1 + 1) + Real.exp (-c * N)) ≤ 2 * u ^ (k + 1))
    (Y : PositionMeasures n) (P A : ℕ → PositionMeasures n)
    (h1 : weightedVariation 1 (Y - expansionPolynomial (k + 1) u P) ≤
      ENNReal.ofReal (C₀ * (N : ℝ) ^ C₀ * (u ^ (k + 2) + Real.exp (-(c * N)))))
    (h2 : ∀ a ≤ k + 1, weightedVariation 1 (P a - A a) ≤ ENNReal.ofReal (G * r ^ N))
    (h3 : weightedVariation 1 (A (k + 1)) ≤ ENNReal.ofReal Cb) :
    weightedVariation 1 (Y - expansionPolynomial k u A) ≤ ENNReal.ofReal (C * u ^ (k + 1)) := by
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hupow : 0 ≤ u ^ (k + 1) := pow_nonneg hu.le _
  have h1' : weightedVariation 1 (Y - expansionPolynomial (k + 1) u P) ≤
      ENNReal.ofReal (2 * C₀ * u ^ (k + 1)) := by
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (N : ℝ) ^ C₀ ≤ (1 + N) ^ C₀ := Real.rpow_le_rpow hNn (by linarith) hC₀.le
    have hnn : 0 ≤ u ^ (k + 2) + Real.exp (-(c * N)) :=
      add_nonneg (pow_nonneg hu.le _) (Real.exp_pos _).le
    calc C₀ * (N : ℝ) ^ C₀ * (u ^ (k + 2) + Real.exp (-(c * N)))
        ≤ C₀ * ((1 + N) ^ C₀ * (u ^ (k + 2) + Real.exp (-(c * N)))) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀.le) hnn
      _ ≤ C₀ * (2 * u ^ (k + 1)) := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_left hsum hC₀.le
      _ = 2 * C₀ * u ^ (k + 1) := by ring
  have hrN' : G * r ^ N ≤ G * u ^ (k + 1) := by
    rw [hrN]
    exact mul_le_mul_of_nonneg_left hθu hG
  have h2' : ∀ a ≤ k, weightedVariation 1 (P a - A a) ≤ ENNReal.ofReal (G * u ^ (k + 1)) :=
    fun a ha => (h2 a (by omega)).trans (ENNReal.ofReal_le_ofReal hrN')
  have h3' : weightedVariation 1 (P (k + 1)) ≤ ENNReal.ofReal (G + Cb) := by
    refine (variation_le_of_sub _ (A (k + 1))).trans ((add_le_add (h2 (k + 1) le_rfl) h3).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hG (pow_nonneg hr _)) hCb]
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr₁ (n := N)) hG
    linarith
  refine (remainder_le k hu.le hu₁ (by positivity) (mul_nonneg hG hupow) (by linarith) Y P A
    h1' h2' h3').trans (ENNReal.ofReal_le_ofReal ?_)
  have hCrem : 2 * C₀ * u ^ (k + 1) + (k + 1) * (G * u ^ (k + 1)) + u ^ (k + 1) * (G + Cb) =
      Crem * u ^ (k + 1) := by
    rw [hCremdef]
    ring
  rw [hCrem]
  exact mul_le_mul_of_nonneg_right hCremC hupow

/-- **Step 4** with explicit constants: Gaussian moment of a limit `Q` of approximants `P N`. -/
private theorem moment_step {n N₀ : ℕ} {C₀ D₁ G r θ₁ Cb Cg γ Mm Cm C : ℝ} (l : ℝ≥0∞)
    (hgt : ∀ (n : ℕ) (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
      (S : ℝ → Set (Fin n → Plane)),
      (∀ N ≥ N₀, weightedVariation 1 (P N - B) ≤ ENNReal.ofReal (D₁ * Real.exp (-θ₁ * N))) →
      (∀ N ≥ N₀, ∀ R : ℝ, 0 ≤ R →
        (P N).totalVariation (S R) ≤ ENNReal.ofReal (D₁ * Real.exp (C₀ * N - 1 / C₀ * R ^ 2))) →
      ∀ R : ℝ, 0 ≤ R →
        B.totalVariation (S R) ≤ ENNReal.ofReal (Cg * Real.exp (-γ * R ^ 2)))
    (hmom : ∀ (l : ℝ≥0∞) (n : ℕ) (A : PositionMeasures n),
      weightedVariation 1 A ≤ ENNReal.ofReal Mm →
      (∀ R : ℝ, 0 ≤ R → A.totalVariation (torusExit l n R) ≤
        ENNReal.ofReal (Mm * Real.exp (-γ*R^2))) →
      ∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (X i))^2/Cm)) ∂A.totalVariation ≤
        ENNReal.ofReal Cm)
    (hCm : 0 < Cm) (hCmC : Cm ≤ C) (hMmCg : Cg ≤ Mm) (hMmCb : Cb ≤ Mm) (hD₁C : C₀ ≤ D₁)
    (hD₁G : G ≤ D₁) (hN₀ : 1 ≤ N₀) (hrN : ∀ N : ℕ, r ^ N = Real.exp (-θ₁ * N))
    (P : ℕ → PositionMeasures n) (Q : PositionMeasures n)
    (hPQ : ∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (P N - Q) ≤ ENNReal.ofReal (G * r ^ N))
    (hQ : weightedVariation 1 Q ≤ ENNReal.ofReal Cb)
    (hPb : ∀ N : ℕ, 1 ≤ N → weightedVariation 1 (P N) ≤ ENNReal.ofReal (C₀ * Real.exp (C₀ * N)))
    (hPt : ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, 0 < r → (P N).totalVariation (farTuples l n r) ≤
      ENNReal.ofReal (C₀ * Real.exp (C₀ * N - r ^ 2 / C₀))) :
    ∫⁻ Y, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (Y i)) ^ 2 / C)) ∂Q.totalVariation ≤
      ENNReal.ofReal C := by
  have htQ := hgt n P Q (torusExit l n)
    (fun N hN => (hPQ N hN).trans (by
      rw [hrN]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD₁G (Real.exp_pos _).le)))
    (fun N hN => tail_all hD₁C l (P N) (hPb N (by omega)) (hPt N (by omega)))
  exact moment_mono hCm hCmC Q (hmom l n Q (hQ.trans (ENNReal.ofReal_le_ofReal hMmCb))
    (fun R hR => (htQ R hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hMmCg (Real.exp_pos _).le))))

/-- **Lemma 6.5** of paper 1 (From polynomials to an expansion). -/
public theorem coefficientsFromPolynomials : CoefficientsFromPolynomials.Stmt := by
  intro η k c C₀ uStar hc hC₀ huStar
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨Cs, hCs, N₀, hN₀, hcauT⟩ := torus_cauchy η k hc hC₀ huStar
  -- the rate `θ₁ = min(1, c/(2(k+2)))` and the constants
  obtain ⟨θ₁, hθ₁def⟩ : ∃ θ₁ : ℝ, θ₁ = min (c / (2 * (((k + 1 : ℕ) : ℝ) + 1))) 1 := ⟨_, rfl⟩
  have hθ₁ : 0 < θ₁ := hθ₁def ▸ lt_min (div_pos hc (by positivity)) one_pos
  have hθc : θ₁ ≤ c / (2 * (((k + 1 : ℕ) : ℝ) + 1)) := hθ₁def ▸ min_le_left _ _
  have hθ1 : θ₁ ≤ 1 := hθ₁def ▸ min_le_right _ _
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.exp (-θ₁) := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ Real.exp_pos _
  have hr₁ : r < 1 := hrdef ▸ Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ₁)
  have hrN (N : ℕ) : r ^ N = Real.exp (-θ₁ * N) := by
    rw [hrdef, ← Real.exp_nat_mul]
    ring_nf
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = Cs + 2 * C₀ := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [hK₁def]; linarith
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = K₁ / (1 - r) := ⟨_, rfl⟩
  have hG : 0 < G := hGdef ▸ div_pos hK₁ (sub_pos.mpr hr₁)
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = G + C₀ * Real.exp (C₀ * N₀) := ⟨_, rfl⟩
  have hCb : 0 < Cb := by rw [hCbdef]; positivity
  obtain ⟨ū, hū, hūStar, hū₁, hlen⟩ := logarithmic_length (k + 1) N₀ hc huStar hc hθ₁ hC0.le
  obtain ⟨M, hM, hsel⟩ := select_length hθ₁ hC0 N₀
  obtain ⟨D₁, hD₁def⟩ : ∃ D₁ : ℝ, D₁ = max C₀ G := ⟨_, rfl⟩
  have hD₁C : C₀ ≤ D₁ := hD₁def ▸ le_max_left _ _
  have hD₁G : G ≤ D₁ := hD₁def ▸ le_max_right _ _
  obtain ⟨Cg, γ, hCg, hγ, hgt⟩ := gaussianTail_of_approximation (D := D₁) (A := C₀)
    (b := 1 / C₀) (c := θ₁) (hC0.le.trans hD₁C) hC0 (by positivity) hθ₁ N₀
  obtain ⟨Mm, hMmdef⟩ : ∃ Mm : ℝ, Mm = max Cg Cb := ⟨_, rfl⟩
  have hMmCg : Cg ≤ Mm := hMmdef ▸ le_max_left _ _
  have hMmCb : Cb ≤ Mm := hMmdef ▸ le_max_right _ _
  obtain ⟨Cm, hCm, hmom⟩ := observationMoment_of_exit (M := Mm) (γ := γ)
    (hCg.trans_le hMmCg) hγ
  obtain ⟨Crem, hCremdef⟩ : ∃ Crem : ℝ, Crem = 2 * C₀ + (k + 1) * G + (G + Cb) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
      C = max (max (max Cb Crem) (max ((2 * G + C₀) * M) (2 * Cb * M))) Cm := ⟨_, rfl⟩
  have hCbC : Cb ≤ C := hCdef ▸ (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCremC : Crem ≤ C :=
    hCdef ▸ (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hcmpC : (2 * G + C₀) * M ≤ C :=
    hCdef ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hcmpC' : 2 * Cb * M ≤ C :=
    hCdef ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCmC : Cm ≤ C := hCdef ▸ le_max_right _ _
  have hC : 0 < C := hCm.trans_le hCmC
  refine ⟨ū, C, θ₁ / C₀, hū, hūStar, hC, div_pos hθ₁ hC0, ?_⟩
  intro n X Xf Xinf hproj hA hB hCc
  -- Step 1: the approximants are Cauchy, on the torus and on the plane, and converge
  have hcauT' := hcauT n X Xf hA
  obtain ⟨A, B, hAlim, hBlim⟩ := exists_limits (k := k) hr hr₁ hK₁.le hGdef Xf Xinf
    (fun d hd hd₁ l hl hlt N hN a ha => (hcauT' d hd hd₁ l hl hlt N hN a ha).trans
      (ENNReal.ofReal_le_ofReal (rate_torus hCs.le (by rw [hK₁def]; linarith) hθc hrN N)))
    (fun N hN a ha => (plane_cauchy hC₀ hCs.le Xf Xinf hcauT' hCc N hN (by omega) a ha).trans
      (ENNReal.ofReal_le_ofReal ((rate_plane hCs.le hC0.le hθc hθ1 hrN N).trans_eq
        (by rw [hK₁def]))))
  have hAbd : ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ a ≤ k + 1,
      weightedVariation 1 (A d l a) ≤ ENNReal.ofReal Cb := fun d hd hd₁ l hl hlt a ha =>
    limit_bound hG.le hr.le hr₁.le hC0.le hCbdef _ _ ((hAlim d hd hd₁ l hl hlt a ha).1 N₀ le_rfl)
      (le_trans le_self_add (hB N₀ hN₀ a ha d hd hd₁ l hl hlt))
  have hBbd : ∀ a ≤ k + 1, weightedVariation 1 (B a) ≤ ENNReal.ofReal Cb := fun a ha =>
    limit_bound hG.le hr.le hr₁.le hC0.le hCbdef _ _ ((hBlim a ha).1 N₀ le_rfl)
      (le_trans le_add_self (hB N₀ hN₀ a ha 1 one_pos le_rfl 1 le_rfl ENNReal.one_lt_top))
  refine ⟨A, B, ?_, fun a ha => (hBlim a (by omega)).2, ?_, ?_, ?_⟩
  -- the coefficients are measures on the torus and limits of the approximants
  · intro d hd hd₁ l hl hlt a ha
    have hlim := hAlim d hd hd₁ l hl hlt a (by omega)
    exact ⟨projected_of_tendsto hl hlt (fun N => Xf N d l a) _ hlim.2
      (eventually_atTop.2 ⟨1, fun N hN => hproj N hN a (by omega) d hd hd₁ l hl hlt⟩), hlim.2⟩
  -- Step 3: the bounds on the coefficients and the comparison with the limits
  · intro d hd hd₁ l hl hlt j hj
    refine ⟨(hAbd d hd hd₁ l hl hlt j (by omega)).trans (ENNReal.ofReal_le_ofReal hCbC), ?_⟩
    have hL : 1 ≤ l.toReal := by
      have h := ENNReal.toReal_mono hlt.ne hl
      rwa [ENNReal.toReal_one] at h
    have hE : 0 ≤ d ^ (θ₁ / C₀) + l.toReal ^ (-(θ₁ / C₀)) := by positivity
    have hAj := hAbd d hd hd₁ l hl hlt j (by omega)
    have hBj := hBbd j (by omega)
    rcases hsel hd hd₁ hL with ⟨N, hN, hdN, hlN, hθN⟩ | hone
    · have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have he : Real.exp (-(N : ℝ)) ≤ r ^ N := by
        rw [hrN]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hrθ : r ^ N ≤ M * (d ^ (θ₁ / C₀) + l.toReal ^ (-(θ₁ / C₀))) := by
        rw [hrN, neg_mul]
        exact hθN
      exact comparison_step hG.le hC0.le hCb.le hl hlt hE (Xf N d l j) (Xinf N j) (A d l j) (B j)
        hAj hBj hcmpC hcmpC' (Or.inl ⟨(hAlim d hd hd₁ l hl hlt j (by omega)).1 N hN,
          hCc N (by omega) j (by omega) d hd hdN l hl hlt hlN, (hBlim j (by omega)).1 N hN, he,
          pow_nonneg hr.le N, hrθ⟩)
    · exact comparison_step (N := 0) (r := r) hG.le hC0.le hCb.le hl hlt hE (Xf 0 d l j)
        (Xinf 0 j) (A d l j) (B j) hAj hBj hcmpC hcmpC' (Or.inr hone)
  -- Step 2: the remainder
  · intro d l hl hlt v hw
    have hu : 0 < referenceCoupling η d v := hw.coupling_pos
    obtain ⟨N, hN, huN, hθu, hsum⟩ := hlen _ ⟨hu, hw.coupling_le⟩
    have hwStar : WeakCoupling η uStar d v :=
      ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole, hw.coupling_pos,
        hw.coupling_le.trans hūStar⟩
    have hNc : referenceCoupling η d v * N ≤ c :=
      (mul_le_mul_of_nonneg_left (by linarith : (N : ℝ) ≤ 1 + N) hu.le).trans huN
    exact remainder_step hu (hw.coupling_le.trans hū₁) hC0 hG.le hCb.le hr.le hr₁.le hCremdef
      hCremC (hrN N) hθu hsum (X d l v) (Xf N d l) (A d l)
      (hA N (by omega) d l hl hlt v hwStar hNc)
      (fun a ha => (hAlim d hw.d_pos hw.d_le_one l hl hlt a ha).1 N hN)
      (hAbd d hw.d_pos hw.d_le_one l hl hlt (k + 1) le_rfl)
  -- Step 4: Gaussian moments
  · intro htail a ha
    refine ⟨fun d hd hd₁ l hl hlt => ?_, ?_⟩
    · exact moment_step l hgt hmom hCm hCmC hMmCg hMmCb hD₁C hD₁G hN₀ hrN (fun N => Xf N d l a)
        (A d l a) (hAlim d hd hd₁ l hl hlt a (by omega)).1 (hAbd d hd hd₁ l hl hlt a (by omega))
        (fun N hN => le_trans le_self_add (hB N hN a (by omega) d hd hd₁ l hl hlt))
        (fun N hN r hr => (htail N hN a (by omega) r hr).1 d hd hd₁ l hl hlt)
    · exact moment_step ⊤ hgt hmom hCm hCmC hMmCg hMmCb hD₁C hD₁G hN₀ hrN (fun N => Xinf N a)
        (B a) (hBlim a (by omega)).1 (hBbd a (by omega))
        (fun N hN => le_trans le_add_self (hB N hN a (by omega) 1 one_pos le_rfl 1 le_rfl
          ENNReal.one_lt_top))
        (fun N hN r hr => (htail N hN a (by omega) r hr).2)

end KPZ.Weak
