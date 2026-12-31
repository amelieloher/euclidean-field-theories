module

public import SigmaModel.Proofs.Point.Heat.HeatEstimate
public import SigmaModel.Proofs.Point.Heat.Translation
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives

/-! PointHeat and PointHeatGradient, L7668–L7674 and L7706–L7722. -/

public section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace SigmaModel

open Bg.Spectrum Bg.HeatCalculus PointHeatProof

private theorem beta_pos {n : ℕ} {β r B : ℝ} (h : IsRemaining n β r B) : 0 < β :=
  (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le h.2.1

private theorem time_pos {n : ℕ} {β r B : ℝ} (h : IsRemaining n β r B) :
    0 < pointTime β r := by
  unfold pointTime
  have hr : 0 < r := zero_lt_one.trans_le h.1
  exact div_pos (sq_pos_of_pos hr) (beta_pos h)

private theorem amplitude_pos {n l : ℕ} {β r B : ℝ} (h : IsRemaining n β r B) :
    0 < spinAmplitude n l β B :=
  Real.rpow_pos_of_pos (div_pos ((by positivity : 0 < (2 * Real.pi)⁻¹).trans_le h.2.2.1)
    (beta_pos h)) _

private theorem amplitude_sq {n l : ℕ} {β r B : ℝ} (h : IsRemaining n β r B) :
    spinAmplitude n l β B ^ 2 = (B / β) ^ harmonicExponent n l := by
  have hB : 0 < B := (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le h.2.2.1
  unfold spinAmplitude spinNu
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hB.le (beta_pos h).le)]
  congr 1
  ring

private theorem scale_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : ℝ) (hS : S ≠ 0) (W : E →L[ℂ] E) (f g : E) :
    S ^ 2 * (⟪((S⁻¹ : ℝ) : ℂ) • f, W (((S⁻¹ : ℝ) : ℂ) • g)⟫_ℂ).re =
      (⟪f, W g⟫_ℂ).re := by
  simp only [map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  field_simp

private theorem heat_eq_multiplier {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ}
    (h : ∀ t, heat μ t = Bg.Spectrum.heat P t) {t : ℝ} (ht : 0 ≤ t) :
    heat μ t = P (fun r => (heatMultiplier t r : ℂ)) := by
  rw [h, Bg.Spectrum.heat]
  congr 1
  funext r
  simp [Bg.Spectrum.heatSymbol, heatMultiplier, max_eq_left ht]

theorem PointHeat.proof_of (hcomp : PointHeatComparisons.Stmt) : PointHeat.Stmt := by
  intro n hn a ha l hl
  obtain ⟨C, B₀, hC, hB₀, hbound⟩ := hcomp n hn a ha l hl
  refine ⟨5 * C, B₀, by positivity, hB₀, ?_⟩
  intro β r B hr hB R _ hR hsize x y hxy
  let μ := torusLaw β R R n
  let t := pointTime β r
  let S := spinAmplitude n l β B
  have hG := (ModelClosable.proof.1 n hn β (beta_pos hr)).1 R R hR hR
  obtain ⟨P, hP, _, heq⟩ := ModelHeatCalculus.proof μ hG
  have ht : 0 < t := time_pos hr
  have hS : 0 < S := amplitude_pos hr
  have hheat := heat_eq_multiplier heq ht.le
  obtain ⟨A, hx, hy, hmean, hlow, hhigh⟩ :=
    hbound β r B hr hB R hR hsize x y hxy P hP
  let X (v : Site R R) (i : Fin l → Fin n) := ((S⁻¹ : ℝ) : ℂ) • harmonicL2 μ l v i
  let W := P (fun r => (heatMultiplier t r : ℂ))
  have hdiag (v : Site R R) (_ : v ∈ A) :
      (∑ i, (⟪X v i, W (X v i)⟫_ℂ).re) = ∑ i, (⟪X x i, W (X x i)⟫_ℂ).re := by
    apply Finset.sum_congr rfl
    intro i _
    apply (mul_left_cancel₀ (pow_ne_zero 2 hS.ne'))
    simp only [X, scale_pairing S hS.ne', W, ← hheat]
    exact congrArg Complex.re (heat_diagonal_eq hn (beta_pos hr) hR v x l i t)
  have hb := heat_pairing_bound hP.calculus ht.le A x y hx hy X hdiag hmean hlow hhigh
  change |(∑ i, (⟪X x i, W (X y i)⟫_ℂ).re) - 1| ≤ 5 * (C / B) at hb
  have hcorr : corrHarmonic μ l t x y = S ^ 2 * ∑ i, (⟪X x i, W (X y i)⟫_ℂ).re := by
    rw [Finset.mul_sum, corrHarmonic]
    apply Finset.sum_congr rfl
    intro i _
    simp only [X, scale_pairing S hS.ne', W, ← hheat]
  change |corrHarmonic μ l t x y - (B / β) ^ harmonicExponent n l| ≤ _
  rw [← amplitude_sq (l := l) hr]
  change |corrHarmonic μ l t x y - S ^ 2| ≤ (5 * C) / B * S ^ 2
  rw [hcorr, ← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg S)]
  calc
    _ ≤ S ^ 2 * (5 * (C / B)) := mul_le_mul_of_nonneg_left hb (sq_nonneg S)
    _ = _ := by ring

private theorem scaled_energy_smoothing {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Submodule ℂ (WithLp 2 (E × F))}
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsFormCalculus G P)
    {t : ℝ} (ht : 0 < t) (f : E) :
    ∃ d : F, WithLp.toLp 2 (Bg.Spectrum.heat P t f, d) ∈ G ∧
      t * ‖d‖ ^ 2 = (⟪f, P (fun r => (energyMultiplier t r : ℂ)) f⟫_ℂ).re := by
  obtain ⟨d, hd, _, hen, _⟩ := Bg.SpectrumSmoothing.proof E F G P hP t f ht
  refine ⟨d, hd, ?_⟩
  let m (r : ℝ≥0) : ℂ := (r : ℂ) * Bg.Spectrum.heatSymbol (2 * t) r
  have hmul : (fun r => (energyMultiplier t r : ℂ)) = fun r => (t : ℂ) * m r := by
    funext r
    simp only [energyMultiplier, m, Bg.Spectrum.heatSymbol, max_eq_left (by positivity : 0 ≤ 2*t),
      Complex.ofReal_mul]
    ring_nf
  have htn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm_eq : m = fun r => (t : ℂ)⁻¹ * (energyMultiplier t r : ℂ) := by
    funext r
    rw [congrFun hmul r, ← mul_assoc, inv_mul_cancel₀ htn, one_mul]
  have hm : IsSymbol m := by
    rw [hm_eq]
    exact symbolMul (symbolConst _) (energyMultiplier_symbol ht.le)
  change ‖d‖ ^ 2 = (⟪f, P m f⟫_ℂ).re at hen
  rw [hmul, hP.calculus.smul _ _ hm, smul_apply, inner_smul_right,
    Complex.re_ofReal_mul, hen]

theorem PointHeatGradient.proof_of (hcomp : PointHeatComparisons.Stmt) :
    PointHeatGradient.Stmt := by
  intro n hn a ha l hl
  obtain ⟨C, B₀, hC, hB₀, hbound⟩ := hcomp n hn a ha l hl
  refine ⟨4 * C, B₀, by positivity, hB₀, ?_⟩
  intro β r B hr hB R _ hR hsize x
  let μ := torusLaw β R R n
  let t := pointTime β r
  let S := spinAmplitude n l β B
  have hG := (ModelClosable.proof.1 n hn β (beta_pos hr)).1 R R hR hR
  obtain ⟨P, hP, _, heq⟩ := ModelHeatCalculus.proof μ hG
  have ht : 0 < t := time_pos hr
  have hS : 0 < S := amplitude_pos hr
  have hxx : (siteDist x x : ℝ) ≤ r := by
    rw [show siteDist x x = 0 by simp [siteDist]]
    simpa only [Nat.cast_zero] using zero_le_one.trans hr.1
  obtain ⟨A, hx, _, _, hlow, hhigh⟩ := hbound β r B hr hB R hR hsize x x hxx P hP
  let X (v : Site R R) (i : Fin l → Fin n) := ((S⁻¹ : ℝ) : ℂ) • harmonicL2 μ l v i
  let U (i : Fin l → Fin n) := (((A.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A, X v i
  let W := P (fun r => (energyMultiplier t r : ℂ))
  have hb := energy_pairing_bound hP.calculus ht.le (X x) U (hlow x hx) hhigh
  change (∑ i, (⟪X x i, W (X x i)⟫_ℂ).re) ≤ 4 * (C / B) at hb
  choose d hd hen using fun i : Fin l → Fin n =>
    scaled_energy_smoothing hP ht (harmonicL2 μ l x i)
  refine ⟨d, fun i => ?_, ?_⟩
  · rw [heq]
    exact hd i
  · change t * (∑ i, ‖d i‖ ^ 2) ≤ _ 
    have hs : t * (∑ i, ‖d i‖ ^ 2) = S ^ 2 * ∑ i, (⟪X x i, W (X x i)⟫_ℂ).re := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [X, scale_pairing S hS.ne', W, hen]
    rw [hs, ← amplitude_sq (l := l) hr]
    calc
      _ ≤ S ^ 2 * (4 * (C / B)) := mul_le_mul_of_nonneg_left hb (sq_nonneg S)
      _ = _ := by ring

end SigmaModel
