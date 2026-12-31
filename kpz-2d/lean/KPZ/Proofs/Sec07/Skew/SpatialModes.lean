module

public import KPZ.Proofs.Sec07.Skew.Modes
public import KPZ.Proofs.Sec07.Skew.GradientSeries
import KPZ.Proofs.Foundations.LinearField.FourierModes
import KPZ.Proofs.Foundations.LinearField.Convolution
import KPZ.Proofs.Sec07.Covariance.RandomSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Function.Holder

/-! Fourier modes of the centred heat source and its mixed expectation with
two stationary modes. The probability integral uses absolute L² summability. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations Foundations.LinearField

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

@[expose] public noncomputable def pastSource (η : Mollifier) (d : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (ω : Ω) (x : Plane) : ℝ :=
  let L := stationaryHeatHeight η d 1 ξ s ω
  let g := fun y => ⟪gradient L y, gradient L y⟫_ℝ
  heatFlow (t-s) g x - cellMean l g

/-- The deterministic factor for an ordered pair in the centred heat source. -/
@[expose] public noncomputable def pastFactor (l : ℝ≥0∞) (m n : Fin 2 → ℤ)
    (r : ℝ) (x : Plane) : ℂ :=
  if m + n = 0 then 0 else
    ((Real.exp (-r * ‖angularFrequency l (m + n)‖ ^ 2 / 2) : ℝ) : ℂ) *
      -(⟪angularFrequency l m, angularFrequency l n⟫_ℝ : ℂ) *
      character (angularFrequency l (m + n)) x

private theorem norm_pastFactor_le (l : ℝ≥0∞) (m n : Fin 2 → ℤ)
    {r : ℝ} (hr : 0 ≤ r) (x : Plane) :
    ‖pastFactor l m n r x‖ ≤ ‖angularFrequency l m‖ * ‖angularFrequency l n‖ := by
  unfold pastFactor
  split_ifs
  · rw [norm_zero]
    positivity
  · simp only [norm_mul, norm_character, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
      (abs_real_inner_le_norm _ _)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (sq_nonneg _)) (by norm_num)

private theorem pastSource_series (η : Mollifier) {d : ℝ} (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s < t) (x : Plane) :
    let X := fun m => heightCoefficient η d ξ 1 m s
    ∀ᵐ ω ∂P, HasSum (fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      pastFactor l u.1 u.2 (t-s) x * (X u.1 ω * X u.2 ω)) (pastSource η d ξ s t ω x : ℂ) := by
  obtain ⟨_, _, h⟩ := stationaryHeatConvolution η d l hd.1 hd.2 hl hlt 1 one_pos 1 1 le_rfl
  filter_upwards [heightCoefficient_series_ae η hd hl hlt hξ s, ((h Ω P ξ hξ).2.1 s).1] with
    ω hω hL
  let X := fun m => heightCoefficient η d ξ 1 m s ω
  have hnorm : Summable (fun m => ‖X m‖ * ‖angularFrequency l m‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => by
      simpa only [X, pow_one, add_mul, one_mul, mul_comm ‖X m‖] using
        (le_add_of_nonneg_left (norm_nonneg (X m)) :
          ‖angularFrequency l m‖ * ‖X m‖ ≤ ‖X m‖ + ‖angularFrequency l m‖ * ‖X m‖))
      (hω.1 1)
  have he := centered_heat_gradient_hasSum (zero_lt_one.trans_le hl) hlt
    (hL.2.2.of_le (by simp)) X hnorm hω.2 (sub_pos.mpr hst) x
  refine he.congr_fun fun u => ?_
  simp only [pastFactor]
  split_ifs
  · rw [zero_mul]
  · unfold gradientProductMode
    dsimp only [X]
    ring

private theorem pastSource_bound_sum (η : Mollifier) {d : ℝ} (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s < t) (x : Plane) :
    let X := fun m => heightCoefficient η d ξ 1 m s
    let V := fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) => fun ω =>
      pastFactor l u.1 u.2 (t-s) x * (X u.1 ω * X u.2 ω)
    (∀ m r, MemLp (heightCoefficient η d ξ 1 m r) 4 P) ∧
      (∀ u, MemLp (V u) 2 P) ∧ (∑' u, eLpNorm (V u) 2 P) < ⊤ := by
  let X := fun m => heightCoefficient η d ξ 1 m s
  let V := fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) => fun ω =>
    pastFactor l u.1 u.2 (t-s) x * (X u.1 ω * X u.2 ω)
  have h := stationaryHeatFourierModes η Ω P l ξ hξ hl hlt d hd 1 one_pos
  obtain ⟨hLp, hsum, htime⟩ := h.2.2.2.2.1 4 (by norm_num) 1
  have he (m : Fin 2 → ℤ) (y : Plane) :
      Complex.exp (-(⟪angularFrequency l m, y⟫_ℝ : ℂ) * Complex.I) =
      character (-angularFrequency l m) y := by
    rw [character, inner_neg_left, Complex.ofReal_neg]
  simp only [he, ENNReal.ofReal_ofNat, pow_one] at hLp hsum htime
  change (∀ r m, MemLp (heightCoefficient η d ξ 1 m r) 4 P) at hLp
  change (∑' (m : Fin 2 → ℤ), ENNReal.ofReal (1 + ‖angularFrequency l m‖) *
    eLpNorm (heightCoefficient η d ξ 1 m 0) 4 P) < ⊤ at hsum
  change (∀ m r, eLpNorm (heightCoefficient η d ξ 1 m r) 4 P =
    eLpNorm (heightCoefficient η d ξ 1 m 0) 4 P) at htime
  let : ENNReal.HolderTriple 4 4 2 := by
    have hh : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  let B (m : Fin 2 → ℤ) := ENNReal.ofReal (1 + ‖angularFrequency l m‖) * eLpNorm (X m) 4 P
  have hB : (∑' m, B m) < ⊤ := by
    simpa only [B, X, htime] using hsum
  refine ⟨fun m r => hLp r m, fun u =>
    ((hLp s u.1).fun_mul (hLp s u.2)).const_mul _, ?_⟩
  have hV (u : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : eLpNorm (V u) 2 P ≤ B u.1 * B u.2 := by
    have hcoeff : ‖pastFactor l u.1 u.2 (t-s) x‖ₑ ≤
        ENNReal.ofReal (1 + ‖angularFrequency l u.1‖) *
          ENNReal.ofReal (1 + ‖angularFrequency l u.2‖) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_pastFactor_le l _ _ (sub_nonneg.mpr hst.le) x).trans ?_)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hprod : eLpNorm (fun ω => X u.1 ω * X u.2 ω) 2 P ≤
        eLpNorm (X u.1) 4 P * eLpNorm (X u.2) 4 P :=
      eLpNorm_smul_le_mul_eLpNorm (hLp s u.1).aestronglyMeasurable (hLp s u.2).aestronglyMeasurable
    calc
      _ ≤ ‖pastFactor l u.1 u.2 (t-s) x‖ₑ *
          eLpNorm (fun ω => X u.1 ω * X u.2 ω) 2 P := eLpNorm_const_smul_le
      _ ≤ _ := mul_le_mul' hcoeff hprod
      _ = _ := mul_mul_mul_comm ..
  refine (ENNReal.tsum_le_tsum hV).trans_lt ?_
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top hB hB

/-- At fixed past and observation times the expectation of the heat source
against two outside modes is the sum of the two Wick pairings. -/
private theorem integral_pastSource_modes (η : Mollifier) {d : ℝ} (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s < t) (x : Plane) (p q : Fin 2 → ℤ) (r₁ r₂ : ℝ) :
    let X := heightCoefficient η d ξ 1
    (∫ ω, (pastSource η d ξ s t ω x : ℂ) * (X p r₁ ω * X q r₂ ω) ∂P) =
      ∑' u : (Fin 2 → ℤ) × (Fin 2 → ℤ), pastFactor l u.1 u.2 (t-s) x *
        (modeCovariance η d l u.1 p s r₁ * modeCovariance η d l u.2 q s r₂ +
        modeCovariance η d l u.1 q s r₂ * modeCovariance η d l u.2 p s r₁) := by
  let X := heightCoefficient η d ξ 1
  obtain ⟨hLp, hmem, hsum⟩ := pastSource_bound_sum η hd hl hlt hξ hst x
  let : ENNReal.HolderTriple 4 4 2 := by
    have hh : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have hZ : MemLp (fun ω => X p r₁ ω * X q r₂ ω) 2 P := (hLp p r₁).fun_mul (hLp q r₂)
  dsimp only
  rw [Covariance.integral_mul_hasSum_two hmem hsum (pastSource_series η hd hl hlt hξ hst x) hZ]
  apply tsum_congr
  intro u
  change (∫ ω, (pastFactor l u.1 u.2 (t-s) x * (X u.1 s ω * X u.2 s ω)) *
    (X p r₁ ω * X q r₂ ω) ∂P) = _
  simp_rw [mul_assoc (pastFactor ..)]
  rw [integral_const_mul]
  by_cases hu : u.1 + u.2 = 0
  · simp only [pastFactor, hu, ite_true, zero_mul]
  · rw [heightCoefficient_four η hd hl hlt hξ _ _ _ _ _ _ _ hu]

private theorem covariance_pair_support (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (m n p q : Fin 2 → ℤ) (s r₁ r₂ : ℝ) :
    modeCovariance η d l m p s r₁ * modeCovariance η d l n q s r₂ =
      if (m,n) = (-p,-q) then
        modeCovariance η d l (-p) p s r₁ * modeCovariance η d l (-q) q s r₂ else 0 := by
  classical
  by_cases h : (m,n) = (-p,-q)
  · obtain ⟨hm, hn⟩ := Prod.mk.inj h
    simp only [hm, hn, ite_true]
  · rw [ite_eq_right h]
    by_cases hm : p = -m
    · have he : ¬ q = -n := by
        intro hn
        apply h
        rw [hm, hn, neg_neg, neg_neg]
      rw [show modeCovariance η d l n q s r₂ = 0 from ite_eq_right (fun hc => he hc.2), mul_zero]
    · rw [show modeCovariance η d l m p s r₁ = 0 from ite_eq_right (fun hc => hm hc.2), zero_mul]

private theorem pastFactor_comm (l : ℝ≥0∞) (m n : Fin 2 → ℤ) (a : ℝ) (x : Plane) :
    pastFactor l m n a x = pastFactor l n m a x := by
  simp only [pastFactor, add_comm m n, real_inner_comm (angularFrequency l m) (angularFrequency l n)]

/-- Opposite outside frequencies determine the inside modes. The two
ordered pairings have identical contributions, even when the modes coincide. -/
public theorem integral_pastSource_two_modes (η : Mollifier) {d : ℝ}
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) (x : Plane)
    (p q : Fin 2 → ℤ) (r₁ r₂ : ℝ) :
    let X := heightCoefficient η d ξ 1
    (∫ ω, (pastSource η d ξ s t ω x : ℂ) * (X p r₁ ω * X q r₂ ω) ∂P) =
      2 * pastFactor l (-p) (-q) (t-s) x *
        (modeCovariance η d l (-p) p s r₁ * modeCovariance η d l (-q) q s r₂) := by
  classical
  dsimp only
  rw [integral_pastSource_modes η hd hl hlt hξ hst x p q r₁ r₂]
  let F (u : (Fin 2 → ℤ) × (Fin 2 → ℤ)) := pastFactor l u.1 u.2 (t-s) x
  let U := F (-p,-q) * (modeCovariance η d l (-p) p s r₁ * modeCovariance η d l (-q) q s r₂)
  let V := F (-q,-p) * (modeCovariance η d l (-q) q s r₂ * modeCovariance η d l (-p) p s r₁)
  have he (u : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
      F u * (modeCovariance η d l u.1 p s r₁ * modeCovariance η d l u.2 q s r₂ +
        modeCovariance η d l u.1 q s r₂ * modeCovariance η d l u.2 p s r₁) =
      (if u = (-p,-q) then U else 0) + (if u = (-q,-p) then V else 0) := by
    rw [mul_add, covariance_pair_support η d l u.1 u.2 p q s r₁ r₂,
      covariance_pair_support η d l u.1 u.2 q p s r₂ r₁, Prod.mk.eta]
    congr 1
    · split_ifs with hp
      · rw [hp]
      · rw [mul_zero]
    · split_ifs with hq
      · rw [hq]
      · rw [mul_zero]
  change (∑' u, F u * _) = _
  rw [tsum_congr he, ((hasSum_ite_eq (-p,-q) U).add (hasSum_ite_eq (-q,-p) V)).tsum_eq]
  dsimp only [U, V, F]
  rw [pastFactor_comm l (-q) (-p), mul_comm (modeCovariance η d l (-q) q s r₂)]
  ring

end KPZ.Skew
