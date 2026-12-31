module

public import SigmaModel.Proofs.Loc.Bonds.Integrand
public import SigmaModel.Statements.Loc.History
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The exponential Markov estimates of `LocBondTail` (L2808–L2812). -/

public section

open MeasureTheory

namespace SigmaModel.LocBonds

private theorem log_half_le {b h : ℝ} (hb : Real.exp 2 ≤ b) (hl : b / 2 ≤ h) :
    1 ≤ Real.log b / 2 ∧ Real.log b / 2 ≤ Real.log h := by
  have hb₀ : 0 < b := (Real.exp_pos _).trans_le hb
  have hb₂ : 2 ≤ Real.log b := (Real.le_log_iff_exp_le hb₀).mpr hb
  have hh : 0 < h := (by positivity : 0 < b / 2).trans_le hl
  have hlog := Real.log_le_log (by positivity : 0 < b / 2) hl
  rw [Real.log_div hb₀.ne' (by norm_num)] at hlog
  have hlog₂ : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  constructor <;> linarith

theorem cutoff_lower {b h P : ℝ} (hb : Real.exp 2 ≤ b) (hl : b / 2 ≤ h)
    (hh : h ≤ 2 * b) (hP : 0 ≤ P) :
    let u := Real.log h ^ P / Real.sqrt h
    0 < u ∧ (1 / 2 / (2 : ℝ) ^ (2 * P)) * Real.log b ^ (2 * P) ≤ b * u ^ 2 := by
  dsimp
  have hb₀ : 0 < b := (Real.exp_pos _).trans_le hb
  have hh₀ : 0 < h := (by positivity : 0 < b / 2).trans_le hl
  obtain ⟨hs, hlog⟩ := log_half_le hb hl
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log b / 2) hlog
    (by positivity : 0 ≤ 2 * P)
  rw [Real.div_rpow (by linarith : 0 ≤ Real.log b) (by norm_num)] at hp
  refine ⟨div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 hh₀), ?_⟩
  calc
    _ = (Real.log b ^ (2 * P) / (2 : ℝ) ^ (2 * P)) / 2 := by ring
    _ ≤ Real.log h ^ (2 * P) / 2 := by linarith
    _ ≤ b * (Real.log h ^ P / √h) ^ 2 := by
      rw [mul_comm (2 : ℝ) P, Real.rpow_mul (by linarith : 0 ≤ Real.log h),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_pow, Real.sq_sqrt hh₀.le, ← mul_div_assoc]
      apply (le_div_iff₀ hh₀).2
      have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg (Real.log h ^ P) : _)
      linarith

theorem half_surrogate_ge_short_tail {b u c d A r : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hc : 0 < c) (hd : 0 < d)
    (hU : A * Real.log b ^ 16 ≤ b * u ^ 2)
    (hr : (√b)⁻¹ * Real.log b ^ 8 < r) :
    min (c / 4) (d * A / 2) * Real.log b ^ 16 ≤ b / 2 * surrogate c d u r := by
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ (√b)⁻¹ * Real.log b ^ 8).trans hr.le
  unfold surrogate
  split_ifs with hru
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ (√b)⁻¹ * Real.log b ^ 8) hr.le 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hb.le, ← pow_mul] at h
    norm_num at h
    have h' : Real.log b ^ 16 ≤ b * r ^ 2 := by
      rwa [← div_eq_inv_mul, div_le_iff₀ hb, mul_comm] at h
    calc
      _ ≤ c / 4 * Real.log b ^ 16 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ c / 4 * (b * r ^ 2) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by ring
  · have h' : b * u ^ 2 ≤ b * (u * r) := by
      rw [pow_two]
      gcongr
      exact le_of_not_ge hru
    calc
      _ ≤ (d * A / 2) * Real.log b ^ 16 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (d / 2) * (A * Real.log b ^ 16) := by ring
      _ ≤ (d / 2) * (b * (u * r)) := mul_le_mul_of_nonneg_left (hU.trans h') (by positivity)
      _ = _ := by ring

theorem half_surrogate_ge_cutoff_tail {b u c d ε A S r : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hU : A * S ≤ b * u ^ 2) (hr : ε * u < r) :
    (A * min (c * ε ^ 2 / 4) (d * ε / 2)) * S ≤ b / 2 * surrogate c d u r := by
  have hmin : 0 ≤ min (c * ε ^ 2 / 4) (d * ε / 2) := le_min (by positivity) (by positivity)
  calc
    _ = min (c * ε ^ 2 / 4) (d * ε / 2) * (A * S) := by ring
    _ ≤ min (c * ε ^ 2 / 4) (d * ε / 2) * (b * u ^ 2) :=
      mul_le_mul_of_nonneg_left hU hmin
    _ ≤ _ := by
      unfold surrogate
      split
      · calc
          _ ≤ (c * ε ^ 2 / 4) * (b * u ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (b * c / 4) * (ε * u) ^ 2 := by ring
          _ ≤ (b * c / 4) * r ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hr.le 2) (by positivity)
          _ = _ := by ring
      · calc
          _ ≤ (d * ε / 2) * (b * u ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (b * d * u / 2) * (ε * u) := by ring
          _ ≤ (b * d * u / 2) * r := mul_le_mul_of_nonneg_left hr.le (by positivity)
          _ = _ := by ring

private theorem measure_le_exp_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ} (hF : Integrable (fun q => Real.exp (F q)) μ)
    {E : Set Ω} {s B : ℝ} (hE : ∀ q ∈ E, s ≤ F q)
    (hm : ∫ q, Real.exp (F q) ∂μ ≤ Real.exp B) :
    μ E ≤ ENNReal.ofReal (Real.exp (B - s)) := by
  have hf := hF.aemeasurable.ennreal_ofReal
  calc
    μ E ≤ μ {q | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (F q))} :=
      measure_mono fun q hq => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hE q hq))
    _ ≤ (∫⁻ q, ENNReal.ofReal (Real.exp (F q)) ∂μ) / ENNReal.ofReal (Real.exp s) :=
      meas_ge_le_lintegral_div hf (by simp [Real.exp_pos]) (by simp)
    _ = ENNReal.ofReal ((∫ q, Real.exp (F q) ∂μ) / Real.exp s) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ => Real.exp_nonneg _),
        ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    _ ≤ _ := by
      rw [Real.exp_sub]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hm (Real.exp_nonneg _))

private theorem tail_of_moment {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (T : Periods G) (μ : Measure (Config G n)) [IsFiniteMeasure μ] (I : Finset (EdgeOf G))
    {b c d u a k S C : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (hm : ∫ q, Real.exp (b / 2 * ∑ e ∈ I, surrogate c d u ‖T.diff q e‖) ∂μ ≤
      Real.exp (C * I.card * Real.log b))
    (hpoint : ∀ r, a < r → k * S ≤ b / 2 * surrogate c d u r)
    (habsorb : C * Real.log b ≤ k / 2 * S) :
    μ {q | ∀ e ∈ I, a < ‖T.diff q e‖} ≤ ENNReal.ofReal (Real.exp (-(k / 2) * I.card * S)) := by
  have hF : Integrable (fun q => Real.exp (b / 2 * ∑ e ∈ I, surrogate c d u ‖T.diff q e‖)) μ :=
    Integrable.of_bound (measurable_chordMoment T I (b / 2) c d u).aestronglyMeasurable _
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact chordMoment_le_bound T I (by positivity) hc.le hd.le hu.le q)
  have h := measure_le_exp_sub μ hF (E := {q | ∀ e ∈ I, a < ‖T.diff q e‖})
    (s := I.card * (k * S)) (fun q hq => by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun e he => hpoint _ (hq e he)) hm
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  linarith only [show C * I.card * Real.log b - I.card * (k * S) -
      (-(k / 2) * I.card * S) = I.card * (C * Real.log b - k / 2 * S) by ring,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) I.card) (sub_nonpos.mpr habsorb)]

end SigmaModel.LocBonds

namespace SigmaModel

open LocBonds

private theorem absorb_log_cost {C k x S : ℝ} (hk : 0 < k) (hx : 0 ≤ x)
    (hCx : 2 * C / k ≤ x) (hS : x ^ 2 ≤ S) : C * x ≤ k / 2 * S := by
  have hC := (div_le_iff₀ hk).mp hCx
  calc
    C * x ≤ (k / 2 * x) * x := mul_le_mul_of_nonneg_right (by linarith) hx
    _ = k / 2 * x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

/-- Exponential Markov with the two branches of the chord surrogate (L2808–L2812). -/
theorem LocBondTail.proof_of (hMoment : LocBondMoment.Stmt)
    (hHistory : LocHistoryMarginals.Stmt) : LocBondTail.Stmt := by
  intro n L _ hn hL φ A K C_L σ hreg hgrid hgeom hc₁ hcoef P D hP
  obtain ⟨C, B, hC, hB, hMoment⟩ :=
    hMoment n L hn hL φ A K C_L σ hreg hgrid hgeom hc₁ hcoef P D hP
  let c := K.geom.c₀
  let d := K.geom.dStar
  have hc : 0 < c := by
    have h := hgeom.pos
    dsimp [c]
    linarith [h.1, h.2.1]
  have hd : 0 < d := hgeom.pos.1
  let α : ℝ := 1 / 2 / (2 : ℝ) ^ (2 * P)
  have hα : 0 < α := by dsimp [α]; positivity
  let k := min (c / 4) (d * α / 2)
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  refine ⟨k / 2, by positivity, ?_⟩
  intro ε hε
  let kε := α * min (c * ε ^ 2 / 4) (d * ε / 2)
  have hkε : 0 < kε := mul_pos hα (lt_min (by positivity) (by positivity))
  let R := max 2 (max (2 * C / k) (2 * C / kε))
  refine ⟨kε / 2, max B (Real.exp R), by positivity, hB.trans_le (le_max_left ..), ?_⟩
  intro s β b Y i t w _ _ hb₀ hbpos hrange hb h4t h4w
  dsimp only
  intro hav I
  let X := rectChain (towerSide L t i) (towerSide L w i)
  let μ := X.locMarginal (n := n) K.grid b β i
  have hcompat : X.IsCompatible K.grid i := by
    rw [hgrid]
    exact rectChain_isCompatible φ L _ _ i
      (fun _ hj => towerSide_eq_mul L t hj) (fun _ hj => towerSide_eq_mul L w hj)
  have hprefix j (hj : j < i) : (K.grid j).IsRegular A ∧ 0 < b j :=
    ⟨by rw [hgrid]; exact hreg, hbpos j hj⟩
  let : IsProbabilityMeasure μ :=
    ((hHistory n hn K.grid A b β i X hcompat hprefix).2
      ⟨i, Nat.lt_succ_self _⟩).2.2.1
  have hB' : B ≤ b i := (le_max_left ..).trans hb
  have hExp : Real.exp R ≤ b i := (le_max_right ..).trans hb
  have hbpos' : 0 < b i := (Real.exp_pos _).trans_le hExp
  have hlog : R ≤ Real.log (b i) := (Real.le_log_iff_exp_le hbpos').mpr hExp
  have hlog₂ : 2 ≤ Real.log (b i) := (le_max_left ..).trans hlog
  have hlog₁ : 1 ≤ Real.log (b i) := by linarith
  have hlog₀ : 0 ≤ Real.log (b i) := by linarith
  have hExp₂ : Real.exp 2 ≤ b i := (Real.le_log_iff_exp_le hbpos').mp hlog₂
  have hh₁ : b i / 2 ≤ s.h i := by linarith [hrange.2.2.2.2.2.2]
  have hh₂ : s.h i ≤ 2 * b i := by linarith [hrange.2.2.2.2.2.1]
  have huEq : s.u i = Real.log (s.h i) ^ P / Real.sqrt (s.h i) := by
    simp only [StepScales.u, StepScales.h, stepU, stepP, hrange.2.1]
  obtain ⟨hu, huLower⟩ : 0 < s.u i ∧ α * Real.log (b i) ^ (2 * P) ≤ b i * s.u i ^ 2 := by
    rw [huEq]
    exact cutoff_lower hExp₂ hh₁ hh₂ (by linarith)
  have hpow (m : ℕ) (hm : (m : ℝ) ≤ 2 * P) :
      Real.log (b i) ^ m ≤ Real.log (b i) ^ (2 * P) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog₁ hm
  have hm := hMoment s β b Y i t w hb₀ hbpos hrange hB' h4t h4w hav I
  constructor
  · have hU : α * Real.log (b i) ^ 16 ≤ b i * s.u i ^ 2 :=
      (mul_le_mul_of_nonneg_left (hpow 16 (by norm_num; linarith)) hα.le).trans huLower
    apply tail_of_moment (X.per i) μ I hbpos' hc hd hu hm
      (fun r hr => half_surrogate_ge_short_tail hbpos' hu hc hd hU hr)
    exact absorb_log_cost hk hlog₀ ((le_max_left ..).trans ((le_max_right ..).trans hlog))
      (pow_le_pow_right₀ hlog₁ (by decide))
  · apply tail_of_moment (X.per i) μ I hbpos' hc hd hu hm
      (fun r hr => half_surrogate_ge_cutoff_tail hbpos' hu hc hd hε huLower hr)
    exact absorb_log_cost hkε hlog₀ ((le_max_right ..).trans ((le_max_right ..).trans hlog))
      (hpow 2 (by norm_num; linarith))

end SigmaModel

