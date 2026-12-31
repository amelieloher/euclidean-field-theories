module

public import SigmaModel.Statements.Geom.ShortRotation
public import SigmaModel.Proofs.Geom.ShortRotation.GaussianPower
public import SigmaModel.Proofs.Bg.Sphere.Polar.Polar
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-! CutoffSphereNoiseMoment, P2:L5594 and P2:L5598–5603.
The upper bound uses the uncut normalizer of L773–775 and the lower bound uses
the chord ball of radius B⁻¹/² from the cap estimate. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel

namespace ShortRotation

local instance (n : ℕ) : IsFiniteMeasure (sphUnif n) := by
  unfold sphUnif
  infer_instance

private theorem cutoff_integrable {n : ℕ} {B p : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p)
    (χ : ℝ → ℝ) (hm : Measurable χ) (hχ : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (u : Sph n) :
    let f := fun w : Sph n => Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w)
    let g := fun w : Sph n => f w * dist u w ^ p
    Integrable f (sphUnif n) ∧ Integrable g (sphUnif n) := by
  intro f g
  have hmeas : Measurable f := by
    dsimp only [f]
    exact (by fun_prop : Measurable (fun w : Sph n => Real.exp (-B * dist u w ^ 2 / 2))).mul
      (hm.comp (by fun_prop))
  have hcont : Continuous (fun w : Sph n => dist u w ^ p) :=
    (continuous_const.dist continuous_id).rpow_const (fun _ => Or.inr hp)
  have hf0 (w : Sph n) : 0 ≤ f w := mul_nonneg (Real.exp_pos _).le (hχ _).1
  have hf1 (w : Sph n) : f w ≤ 1 := by
    dsimp only [f]
    calc
      _ ≤ Real.exp (-B * dist u w ^ 2 / 2) * 1 :=
        mul_le_mul_of_nonneg_left (hχ _).2 (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [mul_one]
        exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hB (sq_nonneg (dist u w))])
  refine ⟨(integrable_const 1).mono' hmeas.aestronglyMeasurable
    (.of_forall fun w => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (hf0 w)]
    exact hf1 w
  · refine (integrable_const (2 ^ p : ℝ)).mono'
      (hmeas.mul hcont.measurable).aestronglyMeasurable (.of_forall fun w => ?_)
    have hd : dist u w ≤ 2 := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      exact Tools.chord_norm_le_two u w
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 w) (Real.rpow_nonneg dist_nonneg _))]
    calc
      _ ≤ 1 * (2 : ℝ) ^ p := mul_le_mul (hf1 w) (Real.rpow_le_rpow dist_nonneg hd hp)
        (Real.rpow_nonneg dist_nonneg _) zero_le_one
      _ = _ := one_mul _

private theorem cutoff_lower {n : ℕ} {B r c : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hBr : (r ^ 2)⁻¹ ≤ B) (hc : 0 < c) (u : Sph n)
    (hcap : ∀ t, 0 < t → t ≤ 1 →
      ENNReal.ofReal (c * t ^ (n - 1)) ≤ sphUnif n (ball u t))
    (hr₁ : r ≤ 1) (χ : ℝ → ℝ) (hχ : ∀ s, 0 ≤ χ s)
    (hχ₁ : ∀ s ∈ Icc 0 r, χ s = 1)
    (hi : Integrable (fun w => Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w))
      (sphUnif n)) :
    Real.exp (-1 / 2) * c * B ^ (-(↑(n - 1) : ℝ) / 2) ≤
      ∫ w, Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w) ∂sphUnif n := by
  let t := (Real.sqrt B)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t ≤ r := by
    dsimp only [t]
    rw [← Real.sqrt_inv, Real.sqrt_le_left hr.le]
    exact (inv_le_comm₀ (by positivity : 0 < r ^ 2) hB).mp hBr
  have ht_B : B * t ^ 2 = 1 := by
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt hB.le, mul_inv_cancel₀ hB.ne']
  have hpower : t ^ (n - 1) = B ^ (-(↑(n - 1) : ℝ) / 2) := by
    dsimp only [t]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hB.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le]
    congr 1
    ring
  have hmass : c * t ^ (n - 1) ≤ (sphUnif n).real (ball u t) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ c * t ^ (n - 1))]
      using ENNReal.toReal_mono (measure_ne_top _ _) (hcap t ht (htr.trans hr₁))
  rw [← hpower]
  calc
    _ ≤ (sphUnif n).real (ball u t) * Real.exp (-1 / 2) := by
      rw [mul_assoc, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le
    _ = ∫ _ in ball u t, Real.exp (-1 / 2) ∂sphUnif n := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ w in ball u t, Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w) ∂sphUnif n := by
      refine integral_mono_ae (integrable_const _) hi.integrableOn ?_
      filter_upwards [ae_restrict_mem (μ := sphUnif n) measurableSet_ball] with w hw
      have hd : dist u w ≤ t := by
        rw [mem_ball, dist_comm] at hw
        exact hw.le
      rw [hχ₁ _ ⟨dist_nonneg, hd.trans htr⟩, mul_one]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) hB.le
      rw [ht_B] at h
      linarith
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun w =>
      mul_nonneg (Real.exp_pos _).le (hχ _))

private theorem cutoff_upper {n : ℕ} {B p k A : ℝ} (hB : 0 < B) (hp : 0 < p)
    (hk : k ≤ 0) (hA : 0 < A) (u : Sph n) (χ : ℝ → ℝ) (hχ : ∀ s, χ s ≤ 1)
    (hZ : (∫ w : Sph n, Real.exp (-(B / 2 + 1) * dist u w ^ 2 / 2) ∂sphUnif n)
      ≤ A * (B / 2 + 1) ^ k)
    (hi : Integrable (fun w => Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w) *
      dist u w ^ p) (sphUnif n)) :
    (∫ w, Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w) *
      dist u w ^ p ∂sphUnif n) ≤
      (Real.exp (p ^ 2) * Real.exp 2 * A * (1 / 2 : ℝ) ^ k) *
        B ^ (-p / 2) * B ^ k := by
  let G := fun w : Sph n => Real.exp (-(B / 2 + 1) * dist u w ^ 2 / 2)
  let K := Real.exp (p ^ 2) * B ^ (-p / 2) * Real.exp 2
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hI : Integrable G (sphUnif n) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound (w : Sph n) :
      Real.exp (-B * dist u w ^ 2 / 2) * χ (dist u w) * dist u w ^ p ≤ K * G w := by
    let s := dist u w
    have hs : 0 ≤ s := dist_nonneg
    have hs₂ : s ≤ 2 := by
      dsimp only [s]
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      exact Tools.chord_norm_le_two u w
    have hexp : Real.exp (-B * s ^ 2 / 4) ≤ Real.exp 2 * G w := by
      change _ ≤ Real.exp 2 * Real.exp (-(B / 2 + 1) * s ^ 2 / 2)
      rw [← Real.exp_add]
      have hss : s ^ 2 ≤ 4 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs₂) hs, hs₂]
      exact Real.exp_le_exp.2 (by nlinarith only [hss])
    change Real.exp (-B * s ^ 2 / 2) * χ s * s ^ p ≤ K * G w
    calc
      _ ≤ Real.exp (-B * s ^ 2 / 2) * s ^ p := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_right (hχ s) (Real.rpow_nonneg hs _)).trans_eq
          (one_mul _)
      _ ≤ Real.exp (p ^ 2) * B ^ (-p / 2) * Real.exp (-B * s ^ 2 / 4) :=
        gaussian_power_le hB hp hs
      _ ≤ K * G w := by
        calc
          _ ≤ (Real.exp (p ^ 2) * B ^ (-p / 2)) * (Real.exp 2 * G w) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = _ := by dsimp only [K]; ring
  have hscale : (B / 2 + 1) ^ k ≤ (1 / 2 : ℝ) ^ k * B ^ k := by
    calc
      _ ≤ (B / 2) ^ k := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hk
      _ = _ := by
        rw [show B / 2 = (1 / 2) * B by ring, Real.mul_rpow (by norm_num) hB.le]
  have h := integral_mono hi (hI.const_mul K) hbound
  rw [integral_const_mul] at h
  calc
    _ ≤ K * (∫ w, G w ∂sphUnif n) := h
    _ ≤ K * (A * (B / 2 + 1) ^ k) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ ≤ K * (A * ((1 / 2 : ℝ) ^ k * B ^ k)) := by gcongr
    _ = _ := by dsimp only [K]; ring

end ShortRotation

open ShortRotation in
theorem CutoffSphereNoiseMoment.proof : CutoffSphereNoiseMoment.Stmt := by
  intro n hn p r hp hr hr₁
  have hn' : 0 < n := by omega
  obtain ⟨c, _, hc, _, hl, _⟩ := Bg.SpherePolar.cap_bounds n hn'
  obtain ⟨_, A, _, hA, hnorm⟩ := Bg.SpherePolarNormalizer.proof n hn'
  let k : ℝ := -(↑(n - 1) : ℝ) / 2
  let L := Real.exp (-1 / 2) * c
  let U := Real.exp (p ^ 2) * Real.exp 2 * A * (1 / 2 : ℝ) ^ k
  have hL : 0 < L := by dsimp only [L]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  refine ⟨U / L, div_pos hU hL, ?_⟩
  intro B hBr χ hm hχ hχ₁ u f g
  have hB : 0 < B := (inv_pos.mpr (pow_pos hr 2)).trans_le hBr
  have hp' : 0 < p := by linarith
  have hk : k ≤ 0 := by dsimp only [k]; linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]
  obtain ⟨hf, hg⟩ := cutoff_integrable hB.le hp'.le χ hm hχ u
  have hlo := cutoff_lower hB hr hBr hc u (hl u) hr₁ χ (fun s => (hχ s).1) hχ₁ hf
  have hnorm' := (hnorm (B / 2 + 1) (by linarith) u).2
  have hhi := cutoff_upper hB hp' hk hA u χ (fun s => (hχ s).2) hnorm' hg
  change L * B ^ k ≤ (∫ w, f w ∂sphUnif n) at hlo
  change (∫ w, g w ∂sphUnif n) ≤ U * B ^ (-p / 2) * B ^ k at hhi
  have hz : 0 < (∫ w, f w ∂sphUnif n) := (by positivity : 0 < L * B ^ k).trans_le hlo
  refine ⟨hf, hg, hz, (div_le_iff₀ hz).2 ?_⟩
  calc
    _ ≤ U * B ^ (-p / 2) * B ^ k := hhi
    _ = (U / L * B ^ (-p / 2)) * (L * B ^ k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

end SigmaModel
