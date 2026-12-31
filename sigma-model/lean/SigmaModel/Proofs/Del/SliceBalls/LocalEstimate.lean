module

public import SigmaModel.Proofs.Del.SliceBalls.LocalVariance
public import SigmaModel.Proofs.Del.SliceBalls.Comparison
public import SigmaModel.Proofs.Del.SliceBalls.Oscillation
import SigmaModel.Proofs.Grad.ProjectionVariance.Basic

/-! Weighted one-ball estimates used in `DelSliceBalls`, P2:L3927–3937 and L3943. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del Grad MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

/-- Data and local estimates that are shared by all centres on one fibre. -/
structure FibreBounds (R : ℕ) [NeZero R] where
  tests : Tests
  b : ℝ
  U : Spins R 3 → ℝ
  patch : Finset (Site R R)
  exterior : Spins R 3
  f : Spins R 3 → ℂ
  eps : ℝ
  δ : ℝ
  r : ℝ
  cap : ℝ≥0∞
  poincare : ℝ≥0∞
  b_nonneg : 0 ≤ b
  eps_pos : 0 < eps
  r_pos : 0 < r
  r_small : 3 * r < δ
  Z_pos : 0 < compactZ tests b U
  cap_ne_zero : cap ≠ 0
  cap_ne_top : cap ≠ ∞
  f_meas : Measurable f
  oscillation : ∀ q a : Spins R 3, marginAt tests patch δ q →
    agreesOff patch q a → dist a q ≤ 3 * r →
      |spinEnergy tests U a - spinEnergy tests U q| ≤ eps
  ball_mass : ∀ q : Spins R 3, agreesOff patch exterior q →
    cap ≤ area patch exterior (ball q (r / 2))
  ball_variance : ∀ q : Spins R 3, agreesOff patch exterior q → marginAt tests patch δ q →
    (∫⁻ a, sqDist (f a) (∫ y, f y ∂ballArea patch exterior q r) ∂ballArea patch exterior q r) ≤
      poincare * ∫⁻ a, ENNReal.ofReal (∑ x ∈ patch, complexSiteSq f a x)
        ∂ballArea patch exterior q (3 * r)

namespace FibreBounds

variable {R : ℕ} [NeZero R] (F : FibreBounds R)

abbrev μ := sliceLaw F.tests F.b F.U F.patch F.exterior
abbrev areaMeasure := area F.patch F.exterior
abbrev E := spinEnergy F.tests F.U
abbrev G := ∫⁻ a, ENNReal.ofReal (∑ x ∈ F.patch, complexSiteSq F.f a x) ∂F.μ

def density (h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exteriorCutoff F.tests F.patch F.exterior / compactZ F.tests F.b F.U) *
    ENNReal.ofReal (Real.exp (-F.b * h))

def expFactor (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (F.b * a))

def average (q : Spins R 3) : ℂ := ∫ y, F.f y ∂ballArea F.patch F.exterior q F.r

def variation (q : Spins R 3) : ℝ≥0∞ :=
  ∫⁻ a, sqDist (F.f a) (F.average q) ∂ballArea F.patch F.exterior q F.r

theorem density_ratio (a b : ℝ) : F.density a = F.expFactor (b - a) * F.density b := by
  unfold density expFactor
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

theorem expFactor_mono : Monotone F.expFactor := fun _ _ h =>
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h F.b_nonneg))

theorem cap_le_ball {q : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    {r : ℝ} (hr : F.r / 2 ≤ r) : F.cap ≤ F.areaMeasure (ball q r) :=
  (F.ball_mass q hq).trans (measure_mono (ball_subset_ball hr))

theorem measurable_variation (q : Spins R 3) :
    Measurable fun a => sqDist (F.f a) (F.average q) := by
  unfold sqDist
  exact ((F.f_meas.sub measurable_const).norm.pow_const 2).ennreal_ofReal

theorem comparison {q : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hm : marginAt F.tests F.patch F.δ q) {r : ℝ} (hr : r ≤ 3 * F.r) :
    F.density (F.E q + F.eps) • F.areaMeasure.restrict (ball q r) ≤ F.μ.restrict (ball q r) ∧
      F.μ.restrict (ball q r) ≤ F.density (F.E q - F.eps) •
        F.areaMeasure.restrict (ball q r) := by
  apply density_comparison F.b_nonneg F.Z_pos (hr.trans_lt F.r_small) hm
  intro a ha he
  have h := F.oscillation q a hm (fun x hx => (hq x hx).symm.trans (he x hx))
    ((mem_ball.mp ha).le.trans hr)
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem raw_ball_le_prob (q : Spins R 3) :
    F.areaMeasure.restrict (ball q F.r) ≤ ballArea F.patch F.exterior q F.r := by
  have := area_probability F.patch F.exterior
  unfold ballArea normalize
  rw [Measure.restrict_apply_univ]
  intro s
  rw [Measure.smul_apply, smul_eq_mul, ← one_mul ((F.areaMeasure.restrict (ball q F.r)) s)]
  simp only [one_mul]
  have h : 1 ≤ (F.areaMeasure (ball q F.r))⁻¹ := by
    simpa only [inv_one] using
      ENNReal.inv_le_inv.mpr (prob_le_one : F.areaMeasure (ball q F.r) ≤ 1)
  exact (one_mul _).symm.le.trans (mul_le_mul_left h _)

theorem weighted_variation {q : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hm : marginAt F.tests F.patch F.δ q) {H : ℝ} :
    F.density H * F.variation q ≤
      F.poincare * F.cap⁻¹ * F.expFactor (F.E q + F.eps - H) * F.G := by
  let g := fun a : Spins R 3 => ENNReal.ofReal (∑ x ∈ F.patch, complexSiteSq F.f a x)
  have hp := F.ball_variance q hq hm
  have hcap := F.cap_le_ball hq (r := 3 * F.r) (by linarith [F.r_pos])
  have harea := lintegral_mono' (ballArea_le hcap) (f := g) le_rfl
  rw [lintegral_smul_measure, smul_eq_mul] at harea
  have hd := lintegral_mono' (F.comparison hq hm le_rfl).1 (f := g) le_rfl
  rw [lintegral_smul_measure, smul_eq_mul] at hd
  change F.variation q ≤ F.poincare * _ at hp
  rw [F.density_ratio H (F.E q + F.eps)]
  calc
    _ ≤ (F.expFactor (F.E q + F.eps - H) * F.density (F.E q + F.eps)) *
        (F.poincare * (F.cap⁻¹ * ∫⁻ a in ball q (3 * F.r), g a ∂F.areaMeasure)) :=
      mul_le_mul_right (hp.trans (mul_le_mul_right harea _)) _
    _ = (F.poincare * F.cap⁻¹ * F.expFactor (F.E q + F.eps - H)) *
        (F.density (F.E q + F.eps) * ∫⁻ a in ball q (3 * F.r), g a ∂F.areaMeasure) := by ac_rfl
    _ ≤ _ := mul_le_mul_right (hd.trans (lintegral_mono' Measure.restrict_le_self le_rfl)) _

theorem endpoint_variation {q : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hm : marginAt F.tests F.patch F.δ q) :
    (∫⁻ a in ball q F.r, sqDist (F.f a) (F.average q) ∂F.μ) ≤
      F.poincare * F.cap⁻¹ * F.expFactor (2 * F.eps) * F.G := by
  have h := lintegral_mono' (F.comparison hq hm (by linarith [F.r_pos] : F.r ≤ 3 * F.r)).2
    (f := fun a => sqDist (F.f a) (F.average q)) le_rfl
  rw [lintegral_smul_measure, smul_eq_mul] at h
  refine h.trans ((mul_le_mul_right (lintegral_mono' (F.raw_ball_le_prob q) le_rfl) _).trans ?_)
  simpa only [variation, show F.E q + F.eps - (F.E q - F.eps) = 2 * F.eps by ring] using
    F.weighted_variation (H := F.E q - F.eps) hq hm

/-- A common half-radius ball can be used for two nearby centres. -/
theorem nearby_average {q v : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hv : agreesOff F.patch F.exterior v) (hmq : marginAt F.tests F.patch F.δ q)
    (hmv : marginAt F.tests F.patch F.δ v) (hclose : dist q v ≤ F.r / 2)
    {H l : ℝ} (hHq : F.E q + F.eps - H ≤ l) (hHv : F.E v + F.eps - H ≤ l) :
    F.density H * sqDist (F.average q) (F.average v) ≤
      (6 * F.poincare * F.cap⁻¹ ^ 2) * F.expFactor l * F.G := by
  let ν := F.areaMeasure.restrict (ball q (F.r / 2))
  have hνq : ν ≤ ballArea F.patch F.exterior q F.r :=
    (Measure.restrict_mono (ball_subset_ball (by linarith [F.r_pos])) le_rfl).trans
      (F.raw_ball_le_prob q)
  have hνv : ν ≤ ballArea F.patch F.exterior v F.r := by
    refine (Measure.restrict_mono (show ball q (F.r / 2) ⊆ ball v F.r from ?_) le_rfl).trans
      (F.raw_ball_le_prob v)
    intro a ha
    exact (dist_triangle a q v).trans_lt (by linarith [mem_ball.mp ha])
  have h := integrate_split (μ := ν) F.f_meas F.f_meas (F.average q) (F.average v)
  simp only [sqDist_self, lintegral_zero, add_zero] at h
  simp_rw [sqDist_comm (F.average q) (F.f _)] at h
  have hc : F.cap ≤ ν univ := by simpa [ν] using F.ball_mass q hq
  have hb : F.cap * sqDist (F.average q) (F.average v) ≤
      3 * (F.variation q + F.variation v) :=
    (mul_le_mul_left hc _).trans (h.trans (mul_le_mul_right
      (add_le_add (lintegral_mono' hνq le_rfl) (lintegral_mono' hνv le_rfl)) _))
  have hh := mul_le_mul_right hb (F.cap⁻¹ * F.density H)
  rw [mul_comm F.cap⁻¹ (F.density H), mul_assoc (F.density H), ← mul_assoc F.cap⁻¹,
    ENNReal.inv_mul_cancel F.cap_ne_zero F.cap_ne_top, one_mul] at hh
  refine hh.trans ?_
  let L := F.poincare * F.cap⁻¹ * F.expFactor l * F.G
  have hvq : F.density H * F.variation q ≤ L :=
    (F.weighted_variation hq hmq).trans (mul_le_mul_left
      (mul_le_mul_right (F.expFactor_mono hHq) _) _)
  have hvv : F.density H * F.variation v ≤ L :=
    (F.weighted_variation hv hmv).trans (mul_le_mul_left
      (mul_le_mul_right (F.expFactor_mono hHv) _) _)
  have heq : F.density H * F.cap⁻¹ * (3 * (F.variation q + F.variation v)) =
      3 * F.cap⁻¹ * (F.density H * F.variation q + F.density H * F.variation v) := by
    rw [← mul_add]
    ac_rfl
  rw [heq]
  refine (mul_le_mul_right (add_le_add hvq hvv) _).trans_eq ?_
  dsimp only [L]
  rw [← two_mul, pow_two, show (6 : ℝ≥0∞) = 3 * 2 by norm_num]
  ac_rfl

end FibreBounds

end

end SigmaModel.DelSliceBalls
