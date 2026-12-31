module

public import KPZ.Proofs.Sec11.Derivative.RateControl
import KPZ.Proofs.Sec11.Derivative.AreaScale
import KPZ.Proofs.Sec11.Derivative.CostPointwise
import KPZ.Proofs.Sec11.Derivative.DiskCover
import KPZ.Proofs.Sec11.Derivative.Displacement
import KPZ.Proofs.Sec11.Derivative.ProbeTails
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Convergence in probability of the log-cost error -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

private theorem probability_budget {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ b : ℝ≥0∞, 0 < b ∧ (7 : ℝ≥0∞) * b < p := by
  by_cases h : p = ⊤
  · exact ⟨1, zero_lt_one, by rw [h]; simp⟩
  let b := p.toReal / 8
  have hb : 0 < b := div_pos (ENNReal.toReal_pos hp.ne' h) (by norm_num)
  refine ⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr hb, ?_⟩
  rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_ofNat (n := 7),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7)]
  exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by dsimp [b] at hb ⊢; linarith only [hb], ENNReal.toReal_pos hp.ne' h⟩

private theorem gaussian_error_small {A T R κ Q e : ℝ} (hA : 1 ≤ A)
    (hRT : R ^ 2 = T * A) (hlarge : Q + 5 * e + Real.log 4 ≤ T * (κ ^ 2 / 16)) :
    2 * Real.exp (-((R * κ) ^ 2) / 16) ≤ Real.exp (-(A * (Q + 5 * e))) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_pow, hRT]
  have h₁ := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans hA)
  have h₂ := mul_le_mul_of_nonneg_right hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  rw [show 2 * Real.exp (-(T * A * κ ^ 2) / 16) * 2 =
    Real.exp (Real.log 4 - T * A * κ ^ 2 / 16) by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), neg_div]
      ring, Real.exp_le_exp]
  linarith only [h₁, h₂]

/-- At each disk the observed logarithmic cost differs from the prelimit
minimum by a quantity tending to zero in probability. -/
public theorem diskCost_error_tendsto
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw)
    (hbox : PeriodicBoxBounds.Stmt) (hheight : StationaryHeightBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) (d : DerivativeDisk) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (S n).P {ω | ε <
      |(if 2 ≤ (S n).T * (d.times.1.2 - d.times.1.1) then derivativeDiskCost (S n) d ω else 0) -
        diskMinimum (S n) d ω|}) atTop (𝓝 0) := by
  let e := ε / 5
  have he : 0 < e := by dsimp [e]; positivity
  let K := Metric.closedBall d.center (d.radius + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let τ := d.times.1.2 - d.times.1.1
  have hτ : 0 < τ := sub_pos.mpr d.times.2
  let β := 1 / (8 * τ)
  have hβ : 0 < β := by dsimp [β]; positivity
  apply ENNReal.tendsto_nhds_zero.2
  intro p hp
  obtain ⟨p₀, hp₀, hp₀'⟩ := probability_budget hp
  obtain ⟨ρ, hρ, hosc⟩ := eventually_diskRate_oscillation hS d hK (half_pos he) hp₀
  let κ := min (ρ / 4) (min (d.radius / 4) 1)
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (div_pos d.radius_pos (by norm_num)) one_pos)
  have hκ₁ : κ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hκr : 3 * κ < d.radius := by
    have h := (min_le_right (ρ / 4) _).trans (min_le_left (d.radius / 4) 1)
    linarith [d.radius_pos]
  have hρκ : 4 * κ ≤ ρ := by have := min_le_left (ρ / 4) (min (d.radius / 4) 1); linarith
  obtain ⟨F, hF, hcov⟩ := interior_disk_net d.center hκ hκr
  obtain ⟨Q, hQ, hmin⟩ := eventually_diskMinimum_bounded hS d hp₀
  obtain ⟨V, hV, henv⟩ := eventually_normalized_parabolic hCw hbox hheight hG hS d hp₀
  let L := Real.sqrt (2 * (V + Q) / β)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hcut : V - β * L ^ 2 / 2 ≤ -Q := by
    rw [show L ^ 2 = 2 * (V + Q) / β from Real.sq_sqrt (by positivity)]
    field_simp [hβ.ne']
    linarith
  let C₁ := Real.pi * (d.radius + κ) ^ 2
  let C₂ := ∫ x : Plane, Real.exp (-(β / 2) * ‖x‖ ^ 2)
  let C₃ := Real.pi * Real.exp (-1 / 2)
  have hC₃ : 0 < C₃ := mul_pos Real.pi_pos (Real.exp_pos _)
  let A (n : ℕ) := (S n).size η (S n).T
  let R (n : ℕ) := (S n).radius η
  have htA : Tendsto A atTop atTop := size_tendsto hS.1 hG
  have hsc : ∀ᶠ n in atTop, max (Real.log 3) (-Real.log C₃) ≤ A n * e :=
    (htA.atTop_mul_const he).eventually_ge_atTop _
  have hRinv : ∀ᶠ n in atTop, (R n)⁻¹ ≤ min ρ 1 := by
    filter_upwards [(radius_tendsto_atTop hS.1).eventually_ge_atTop (min ρ 1)⁻¹] with n hn
    have hp : 0 < min ρ 1 := lt_min hρ one_pos
    exact (inv_le_comm₀ ((inv_pos.mpr hp).trans_le hn) hp).2 hn
  have hside := eventually_box_threshold hS.1 hG zero_lt_one (L + ‖d.center‖ + (d.radius + κ))
  have hshift := (diskRate_shift_tendsto hCw hbox hG hS d hK (half_pos he)).eventually_lt_const hp₀
  have hjump := (jump_mass_tendsto hCw hbox hheight hG hS d hκ).eventually_lt_const hp₀
  have hu := (disk_probe_upper_tendsto hCw hG hS.1 d κ he).eventually_lt_const hp₀
  have hl := (gaussian_probes_lower_tendsto hCw hG hS.1 d F he).eventually_lt_const hp₀
  filter_upwards [hmin, henv, hosc, hshift, hjump, hu, hl, hsc, hRinv, hside,
    hS.1.1.eventually_gt_atTop 0, (time_mul_tendsto hS.1 hτ).eventually_ge_atTop (2 : ℝ),
    eventually_area_le_exp hS.1 hG (C := C₁) he, eventually_area_le_exp hS.1 hG (C := C₂) he,
    (hS.1.1.atTop_mul_const (show 0 < κ ^ 2 / 16 by positivity)).eventually_ge_atTop
      (Q + 5 * e + Real.log 4)]
    with n hminₙ henvₙ hoscₙ hshiftₙ hjumpₙ huₙ hlₙ hscₙ hinvₙ hsideₙ hTₙ hguardₙ
      hareaₙ hgaussₙ hdecayₙ
  let S₀ := S n
  let a := S₀.T * d.times.1.1
  let b := S₀.T * d.times.1.2
  let M := diskInitialMass S₀ d (Icc a b)
  let N := diskInitialMass S₀ d (Icc a b \ Icc a (a + 2))
  let g := (periodicDisk S₀.side (R n) d.center (d.radius + κ)).indicator (1 : Plane → ℝ≥0∞)
  let k := ENNReal.ofReal (Real.exp (e * A n))
  let E₁ : Set S₀.Ω := {ω | Q < |diskMinimum S₀ d ω|}
  let E₂ : Set S₀.Ω := {ω | ¬ ∀ (j : ℝ), (j = 1 ∨ j = 2) → ∀ x : Plane,
    smoothedHeight j (center S₀.side (S₀.H a ω)) (R n • x) +
      freeHeight η S₀.d S₀.v S₀.ξ (a + 1) (b + 1) (R n • x) (R n • d.endpoint) ω -
      (smoothedHeight 1 (S₀.H b ω) (R n • d.endpoint) - cellMean S₀.side (S₀.H a ω)) ≤
        A n * (V - ‖x‖ ^ 2 / (8 * τ))}
  let E₃ : Set S₀.Ω := {ω | ∃ x ∈ K, ∃ y ∈ K, dist x y ≤ ρ ∧
    e / 2 ≤ |diskRate S₀ d ω x - diskRate S₀ d ω y|}
  let E₄ : Set S₀.Ω := {ω | ∃ x ∈ K, e / 2 < |shiftedDiskRate S₀ d ω x - diskRate S₀ d ω x|}
  let E₅ : Set S₀.Ω := {ω | ENNReal.ofReal (Real.exp (-((R n * κ) ^ 2) / 16)) <
    M (jumpFactor a (R n * κ)) ω / M 1 ω}
  let E₆ : Set S₀.Ω := {ω | k * N (fun X => g (X (a + 1))) ω < M (fun X => g (X (a + 1))) ω}
  let E₇ : Set S₀.Ω := {ω | ∃ q ∈ F, k * M (fun X => gaussian (R n • q) (X (a + 1))) ω <
    N (fun X => gaussian (R n • q) (X (a + 1))) ω}
  let E : Fin 7 → Set S₀.Ω := ![E₁, E₂, E₃, E₄, E₅, E₆, E₇]
  have hE (i : Fin 7) : S₀.P (E i) ≤ p₀ := by
    fin_cases i
    exacts [hminₙ.le, henvₙ.le, hoscₙ.le, hshiftₙ.le, hjumpₙ.le, huₙ.le, hlₙ.le]
  have hmeasure : S₀.P (⋃ i, E i) < p := by
    apply (measure_iUnion_fintype_le _ _).trans_lt
    apply (Finset.sum_le_sum (fun i _ => hE i)).trans_lt
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat] using hp₀'
  have harea' : ENNReal.ofReal (R n ^ 2) * volume (Metric.ball d.center (d.radius + κ)) ≤
      ENNReal.ofReal (Real.exp (A n * e)) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (add_nonneg d.radius_pos.le hκ.le),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change C₁ * R n ^ 2 ≤ Real.exp (e * A n) at hareaₙ
    rw [mul_comm (A n) e]
    convert hareaₙ using 1
    dsimp [C₁]
    ring
  have hgauss' : ENNReal.ofReal (R n ^ 2) * ENNReal.ofReal C₂ ≤
      ENNReal.ofReal (Real.exp (A n * e)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (R n ^ 2) C₂, mul_comm (A n) e]
    exact ENNReal.ofReal_le_ofReal hgaussₙ
  have hside' : R n * (L + ‖d.center‖ + (d.radius + κ)) ≤ S₀.side.toReal := by
    rw [mul_comm (R n)]
    simpa only [R, S₀, KernelScale.radius, mul_one] using hsideₙ
  have hconst : Real.exp (-(A n * e)) ≤ C₃ := by
    rw [← Real.exp_log hC₃, Real.exp_le_exp]
    have := (le_max_right (Real.log 3) (-Real.log C₃)).trans hscₙ
    linarith
  have hA₁ : 1 ≤ A n := one_le_twoEndedGrowthSize η S₀.v S₀.Pp S₀.d S₀.ξp S₀.T
  have hRT : R n ^ 2 = S₀.T * A n :=
    Real.sq_sqrt (mul_nonneg hTₙ.le (zero_le_one.trans hA₁))
  have hpt := ae_cost_error_of_good_bounds S₀ d hTₙ hguardₙ he hκ hκ₁ hρκ hL F hF hcov hinvₙ
    hside' hcut harea' hgauss' ((le_max_left _ _).trans hscₙ) hconst
    (gaussian_error_small hA₁ hRT hdecayₙ)
  apply le_of_lt
  refine (measure_mono_ae (t := ⋃ i, E i) ?_).trans_lt hmeasure
  filter_upwards [hpt] with ω hpt hx
  by_contra hb
  have hbad (i : Fin 7) : ω ∉ E i := fun hi => hb (mem_iUnion.mpr ⟨i, hi⟩)
  have hhmin : diskMinimum S₀ d ω ≤ Q :=
    (le_abs_self _).trans (le_of_not_gt (hbad 0))
  have hhenv : ¬ (ω ∈ E₂) := hbad 1
  have hhosc : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ ρ →
      |diskRate S₀ d ω x - diskRate S₀ d ω y| ≤ e / 2 := by
    intro x hxx y hyy hxy
    exact le_of_not_ge (fun hh => hbad 2 ⟨x, hxx, y, hyy, hxy, hh⟩)
  have hhshift : ∀ x ∈ K, |shiftedDiskRate S₀ d ω x - diskRate S₀ d ω x| ≤ e / 2 := by
    intro x hxx
    exact le_of_not_gt (fun hh => hbad 3 ⟨x, hxx, hh⟩)
  have hhjump : M (jumpFactor a (R n * κ)) ω / M 1 ω ≤
      ENNReal.ofReal (Real.exp (-((R n * κ) ^ 2) / 16)) := le_of_not_gt (hbad 4)
  have hhu : M (fun X => g (X (a + 1))) ω ≤ k * N (fun X => g (X (a + 1))) ω :=
    le_of_not_gt (hbad 5)
  have hhl (q : Plane) (hq : q ∈ F) : N (fun X => gaussian (R n • q) (X (a + 1))) ω ≤
      k * M (fun X => gaussian (R n • q) (X (a + 1))) ω :=
    le_of_not_gt (fun hh => hbad 6 ⟨q, hq, hh⟩)
  have h := hpt hhmin (not_not.mp hhenv) hhosc hhshift hhjump hhu hhl
  change ε < |(if 2 ≤ S₀.T * τ then derivativeDiskCost S₀ d ω else 0) - diskMinimum S₀ d ω| at hx
  rw [ite_eq_left hguardₙ] at hx
  have hε' : 5 * e = ε := by dsimp [e]; ring
  exact hx.not_ge (h.trans_eq hε')

end KPZ.DerivativeProof
