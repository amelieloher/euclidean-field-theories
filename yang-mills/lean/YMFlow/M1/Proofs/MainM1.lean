module

public import YMFlow.M1.Statements.Main
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Volume
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YMFlow.Lib.LatticeSym.RJ1

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace YMFlow.M1.MainM1

variable {N : ℕ} {ε : ℝ}

/-! ## The choice of `R` and the bound on `γ_M(R)` -/

private theorem choose_R (C₂ : ℝ) (R₀ : ℕ) (hC₂ : 0 < C₂) :
    ∃ R : ℕ, 4 ∣ R ∧ 1 ≤ R ∧ 2 * Real.pi ^ 2 * C₂ ≤ R ∧
      3 * ((R₀ : ℝ) + 2) / 2 + 3 ≤ (R : ℝ) / 4 := by
  refine ⟨4 * (⌈Real.pi ^ 2 * C₂⌉₊ + 3 * R₀ + 9), dvd_mul_right _ _, by omega, ?_, ?_⟩
  · have h1 := Nat.le_ceil (Real.pi ^ 2 * C₂)
    have h2 : 0 ≤ Real.pi ^ 2 * C₂ := by positivity
    push_cast
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith
  · push_cast
    have : (0 : ℝ) ≤ ⌈Real.pi ^ 2 * C₂⌉₊ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith

private theorem gamma_lower {C₂ γ : ℝ} {R : ℕ} (hR1 : 1 ≤ R)
    (hRC : 2 * Real.pi ^ 2 * C₂ ≤ R) (hγ : |γ - 1 / (Real.pi ^ 2 * (R : ℝ) ^ 4)| ≤ C₂ / (R : ℝ) ^ 5) :
    1 / (2 * Real.pi ^ 2 * (R : ℝ) ^ 4) ≤ γ := by
  have hR : (0 : ℝ) < R := by exact_mod_cast hR1
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have h1 : C₂ / (R : ℝ) ^ 5 ≤ 1 / (2 * Real.pi ^ 2 * (R : ℝ) ^ 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hRC (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 4)
    nlinarith
  have h2 : 1 / (Real.pi ^ 2 * (R : ℝ) ^ 4) - 1 / (2 * Real.pi ^ 2 * (R : ℝ) ^ 4) =
      1 / (2 * Real.pi ^ 2 * (R : ℝ) ^ 4) := by
    field_simp
    ring
  have := (abs_le.mp hγ).1
  linarith

/-! ## Step 1: the covariance at the scale `ℓ_M` -/

private theorem cov_lower {N : ℕ} (hN : 2 ≤ N) {g₀ γ CR βM β e cov : ℝ} (hg₀ : 0 < g₀)
    (hγ : g₀ ≤ γ) (he : 0 < e) (heM : e ≤ βM) (hMβ : βM ≤ β)
    (hCR : |CR| * e ^ (-(1 / 3 : ℝ)) ≤ ((N : ℝ) ^ 2 - 1) / 4 * g₀ ^ 2)
    (hP : |βM ^ 2 * cov - ((N : ℝ) ^ 2 - 1) / 2 * γ ^ 2| ≤ CR * βM ^ (-(1 / 3 : ℝ))) :
    ((N : ℝ) ^ 2 - 1) / 4 * g₀ ^ 2 / β ^ 2 ≤ cov := by
  have hN' : (3 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hβM : 0 < βM := he.trans_le heM
  have hγ2 : g₀ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hg₀.le hγ 2
  have hr : βM ^ (-(1 / 3 : ℝ)) ≤ e ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos he heM (by norm_num)
  have hr0 : 0 ≤ βM ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hβM.le _
  have h1 : CR * βM ^ (-(1 / 3 : ℝ)) ≤ |CR| * e ^ (-(1 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self CR) hr0).trans
      (mul_le_mul_of_nonneg_left hr (abs_nonneg CR))
  have h2 := (abs_le.mp hP).1
  have h3 : ((N : ℝ) ^ 2 - 1) / 2 * g₀ ^ 2 ≤ ((N : ℝ) ^ 2 - 1) / 2 * γ ^ 2 :=
    mul_le_mul_of_nonneg_left hγ2 (by linarith)
  set c₃ := ((N : ℝ) ^ 2 - 1) / 4 * g₀ ^ 2 with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  have h4 : c₃ ≤ βM ^ 2 * cov := by
    have : ((N : ℝ) ^ 2 - 1) / 2 * g₀ ^ 2 = 2 * c₃ := by rw [hc₃]; ring
    linarith
  have h5 : c₃ / βM ^ 2 ≤ cov := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ h5
  exact div_le_div_of_nonneg_left hc₃0.le (by positivity) (pow_le_pow_left₀ hβM.le hMβ 2)

/-! ## The set `Y_0` and the height `h` -/

private theorem Y0_disjoint {h : ℕ} (hh : 1 ≤ h) :
    Disjoint (CondExp.Y0 h) (shiftLinks (CondExp.y4 h) (CondExp.Y0 h)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [shiftLinks, Finset.mem_image] at he'
  obtain ⟨f, hf, rfl⟩ := he'
  have h1 := (Lib.LatticeSym.Y0_slab he).1
  have h2 := (Lib.LatticeSym.Y0_slab hf).1
  simp only [Pi.add_apply, CondExp.y4, Pi.single_eq_same] at h1
  push_cast at h1
  rw [abs_le] at h1 h2
  omega

private theorem hgt_cast {K : Construction N ε} {β : ℝ} {R : ℕ} (hR4 : 4 ∣ R) :
    (CondExp.hgt K β R : ℝ) = R * (K.b : ℝ) ^ K.levelM β / 4 := by
  unfold CondExp.hgt
  rw [Nat.cast_div (dvd_mul_of_dvd_left hR4 _) (by norm_num)]
  push_cast
  ring

private theorem one_le_hgt {K : Construction N ε} {β : ℝ} {R : ℕ} (hR4 : 4 ∣ R) (hR1 : 1 ≤ R) :
    1 ≤ CondExp.hgt K β R := by
  obtain ⟨R', rfl⟩ := hR4
  unfold CondExp.hgt
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have : 0 < K.b ^ K.levelM β := Nat.pow_pos K.b_pos
  have : 1 ≤ R' := by omega
  nlinarith

private theorem side0_eq {K : Construction N ε} {F : Flow K} {β : ℝ} {L : ℕ+}
    (hF : F.IsLevelFlow β L) : F.side 0 = L := by
  apply PNat.eq
  rw [← hF.2.1]
  simp [Flow.side, sideAt, mul_comm]

/-! ## The conditions on large `β` -/

private theorem eventually_log_le {A c₃ : ℝ} (hA : 0 < A) :
    ∀ᶠ β : ℝ in atTop, Real.log (8 / (c₃ / β ^ 2 / 4)) ≤ A * β := by
  have h1 := Real.isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < A / 4)
  have h2 := (tendsto_atTop.mp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < A / 2)))
    (|Real.log (32 / c₃)|)
  filter_upwards [h1, h2, eventually_gt_atTop 0] with β h1 h2 hβ
  rcases eq_or_ne c₃ 0 with hc | hc
  · subst hc
    simp only [zero_div, div_zero, Real.log_zero]
    positivity
  have e : 8 / (c₃ / β ^ 2 / 4) = 32 / c₃ * β ^ 2 := by
    field_simp
    ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  simp only [Real.norm_eq_abs, id, abs_of_pos hβ] at h1
  have := le_abs_self (Real.log (32 / c₃))
  have := le_abs_self (Real.log β)
  push_cast
  simp only [id] at h2
  linarith

private theorem eventually_main {κ ε η R C₁ c₃ CR : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hη : 0 < η)
    (hR : 0 < R) (hc₃ : 0 < c₃) :
    ∀ᶠ β : ℝ in atTop, |CR| * (ε * β) ^ (-(1 / 3 : ℝ)) ≤ c₃ ∧
      2 * R < Real.exp (ε * β / (2 * κ)) ∧
      Real.log (8 / (c₃ / β ^ 2 / 4)) ≤ R / 2 * Real.exp (η * β / (2 * κ) - C₁) := by
  have t1 : Tendsto (fun β : ℝ => |CR| * (ε * β) ^ (-(1 / 3 : ℝ))) atTop (𝓝 (|CR| * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_id.const_mul_atTop hε)).const_mul _
  rw [mul_zero] at t1
  have t2 : Tendsto (fun β : ℝ => Real.exp (ε * β / (2 * κ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop hε).atTop_div_const (by positivity))
  have hA : 0 < R / 2 * Real.exp (-C₁) * (η / (2 * κ)) := by positivity
  filter_upwards [(tendsto_order.1 t1).2 c₃ hc₃, t2.eventually_gt_atTop (2 * R),
    eventually_log_le (c₃ := c₃) hA, eventually_ge_atTop 0] with β h1 h2 h3 h4
  refine ⟨h1.le, h2, h3.trans ?_⟩
  have e : Real.exp (η * β / (2 * κ) - C₁) = Real.exp (η * β / (2 * κ)) * Real.exp (-C₁) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have h5 := Real.add_one_le_exp (η * β / (2 * κ))
  have h6 : 0 ≤ η * β / (2 * κ) := by positivity
  have h7 : 0 < R / 2 * Real.exp (-C₁) := by positivity
  have : R / 2 * Real.exp (-C₁) * (η / (2 * κ)) * β = R / 2 * Real.exp (-C₁) * (η * β / (2 * κ)) := by
    ring
  rw [this]
  have := mul_le_mul_of_nonneg_left (h5.trans' (le_add_of_nonneg_right zero_le_one)) h7.le
  linarith

/-! ## Step 5: the bound -/

private theorem final_bound {κ β η ε R C₁ ℓM ℓ h : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β) (hε : 3 * ε ≤ η / 2)
    (hR : 0 < R) (hℓM : 0 < ℓM) (hlog : (1 - 3 * ε) * β / κ - C₁ ≤ Real.log ℓM)
    (hh : h = R * ℓM / 4) (hℓ : 0 < ℓ) (hbig : ℓ ≤ R / 2 * Real.exp (η * β / (2 * κ) - C₁)) :
    Real.exp ((1 - η) * β / κ) ≤ 2 * h / ℓ := by
  rw [le_div_iff₀ hℓ, hh]
  have h1 : Real.exp ((1 - 3 * ε) * β / κ - C₁) ≤ ℓM := by
    rw [← Real.exp_log hℓM]; exact Real.exp_le_exp.mpr hlog
  have h2 : (1 - η / 2) * β / κ - C₁ ≤ (1 - 3 * ε) * β / κ - C₁ := by
    have : (1 - η / 2) * β ≤ (1 - 3 * ε) * β := mul_le_mul_of_nonneg_right (by linarith) hβ
    have := div_le_div_of_nonneg_right this hκ.le
    linarith
  have h3 : Real.exp ((1 - η) * β / κ) * Real.exp (η * β / (2 * κ) - C₁) =
      Real.exp ((1 - η / 2) * β / κ - C₁) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h4 := (Real.exp_le_exp.mpr h2).trans h1
  have h5 := mul_le_mul_of_nonneg_left hbig (Real.exp_pos ((1 - η) * β / κ)).le
  have h6 : Real.exp ((1 - η) * β / κ) * (R / 2 * Real.exp (η * β / (2 * κ) - C₁)) =
      R / 2 * Real.exp ((1 - η / 2) * β / κ - C₁) := by rw [← h3]; ring
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ R / 2)
  nlinarith

/-! ## Step 2: the initial field -/

private theorem step2 {K : Construction N ε} (hCE : CondExp.Stmt N ε K) {cstar βbar1 : ℝ}
    (hLH : LevelsHold K cstar βbar1) {β : ℝ} (hβ : βbar1 ≤ β) {R : ℕ} (hR4 : 4 ∣ R)
    (hRq : 3 * ((K.R₀ : ℝ) + 2) / 2 + 3 ≤ (R : ℝ) / 4)
    (hRlt : 2 * (R : ℝ) < (K.b : ℝ) ^ (3 * ε * (K.stepsM1 β : ℝ)))
    {L : ℕ+} (hL : (K.sideM1 β : ℕ) ∣ (L : ℕ)) {F : Flow K} (hF : F.IsLevelFlow β L)
    (hM : F.Def (K.levelM β)) {a : ℝ}
    (hcov : a ≤ covM F (K.levelM β) hM (plaqFn 0) (plaqFn R)) :
    ∃ H : (↥(CondExp.Y0 (CondExp.hgt K β R)) → SU N) → ℝ, Measurable H ∧
      (∀ u, 0 ≤ H u ∧ H u ≤ 2) ∧ InfVol.GaugeInvY (CondExp.Y0 (CondExp.hgt K β R)) H ∧
      a ≤ covariance (fun U => H (InfVol.restr (CondExp.Y0 (CondExp.hgt K β R)) (periodic L U)))
        (fun U => H (InfVol.restr (CondExp.Y0 (CondExp.hgt K β R))
          (translate (CondExp.y4 (CondExp.hgt K β R)) (periodic L U)))) (wilsonLaw L β) := by
  obtain ⟨-, -, -, -, ⟨H, hHm, hHb, hHg, hH0, hHR⟩, -, hc⟩ :=
    hCE cstar βbar1 hLH β hβ R hR4 hRq hRlt L hL F hF hM
  have e0 := funext hH0
  have eR := funext hHR
  rw [e0, eR, hF.2.2] at hc
  have hs := side0_eq hF
  rw [hs] at hc
  exact ⟨H, hHm, hHb, hHg, hc ▸ hcov⟩

/-! ## Step 4: the last step -/

private theorem step4 (hLast : LastStep.Stmt N) {μ : ProbabilityMeasure (Field ℤ (SU N))}
    (hP : Murp.Props μ) {h : ℕ} (hh : 1 ≤ h) {Hh : Field ℤ (SU N) → ℝ} (hc : Continuous Hh)
    (hg : GaugeInv Hh) (hd : DependsOn Hh (CondExp.Y0 h : Set (Link ℤ)))
    (hb : ∀ U, 0 ≤ Hh U ∧ Hh U ≤ 2) {c' : ℝ} (hc' : 0 < c')
    (hcov : c' ≤ covariance Hh (fun U => Hh (translate (CondExp.y4 h) U))
      (μ : Measure (Field ℤ (SU N)))) :
    c' ≤ 4 ∧ ∀ X : ℝ, 0 < X → X ≤ 2 * h / Real.log (8 / c') → CorrelationLengthAtLeast μ X := by
  set m := ∫ U, Hh U ∂(μ : Measure (Field ℤ (SU N))) with hm
  have hint : Integrable Hh (μ : Measure (Field ℤ (SU N))) :=
    Integrable.of_bound hc.aestronglyMeasurable 2 (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hb U).1], (hb U).2⟩)
  have hm0 : 0 ≤ m := integral_nonneg fun U => (hb U).1
  have hm2 : m ≤ 2 := by
    have := integral_mono hint (integrable_const 2) fun U => (hb U).2
    simpa using this
  have hy : (Pi.single 3 (4 * (h : ℤ)) : Pt ℤ) = CondExp.y4 h := by
    simp [CondExp.y4]
  have hshift : ∫ U, Hh (translate (CondExp.y4 h) U) ∂(μ : Measure (Field ℤ (SU N))) = m :=
    (hP.1 Hh ⟨hc, _, hd⟩ (CondExp.y4 h)).1
  refine hLast μ hP h hh (fun U => Hh U - m) (hc.sub continuous_const)
    (fun g U => by simp only [hg g U]) ⟨CondExp.Y0 h, fun e he => Lib.LatticeSym.Y0_slab he,
      fun U U' hUU => by simp only [hd U U' hUU]⟩
    (fun U => abs_le.mpr ⟨by linarith [(hb U).1], by linarith [(hb U).2]⟩) ?_ c' hc' ?_
  · rw [integral_sub hint (integrable_const m)]
    simp [hm]
  · rw [hy]
    unfold covariance at hcov
    rw [hshift] at hcov
    exact hcov

/-! ## Theorem M1 -/

theorem proof : ∀ (N : ℕ) (η : ℝ) (K : _root_.YMFlow.Construction N (min (1 / 4) (η / 6))),
    (_root_.YMFlow.Levels.Stmt N (min (1 / 4) (η / 6)) K) →
    (_root_.YMFlow.Scaling.Stmt N (min (1 / 4) (η / 6)) K) →
    (_root_.YMFlow.Maxwell.Stmt N (min (1 / 4) (η / 6)) K) →
    (_root_.YMFlow.ManySteps.Stmt N (min (1 / 4) (η / 6)) K) →
    (_root_.YMFlow.Plaquette.Stmt N (min (1 / 4) (η / 6)) K) →
    (_root_.YMFlow.CondExp.Stmt N (min (1 / 4) (η / 6)) K) →
    (_root_.YMFlow.Murp.Stmt N) → (_root_.YMFlow.Witness.Stmt N) → (_root_.YMFlow.LastStep.Stmt N) →
    _root_.YMFlow.MainM1.Stmt N η K := by
  intro N η K hLev hSc hMax hMany hPl hCE hMurp hWit hLast hN hη0 _hη1
  have hε0 : 0 < min (1 / 4 : ℝ) (η / 6) := lt_min (by norm_num) (by linarith)
  have hε3 : 3 * min (1 / 4 : ℝ) (η / 6) ≤ η / 2 := by
    have := min_le_right (1 / 4 : ℝ) (η / 6); linarith
  have hκ : 0 < kappa N := by
    unfold kappa
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  -- the constants
  obtain ⟨cstar, hcs⟩ := isCstar_exists (hSc 1 le_rfl 1 one_pos)
    (by obtain ⟨c, hc, hm, -⟩ := hMany 1 one_pos 4; exact ⟨c, hc, hm⟩)
  obtain ⟨hcs0, hcs1⟩ := hcs.mem_Ioc
  obtain ⟨βbar1, hLH, hFlow⟩ := hLev cstar hcs0 hcs1
  obtain ⟨C₂, hC₂, hγ⟩ := Maxwell.gammaM_bound hMax
  obtain ⟨R, hR4, hR1, hRC, hRq⟩ := choose_R C₂ K.R₀ hC₂
  obtain ⟨βbarR, CR, hPR⟩ := hPl.1 cstar hcs βbar1 hLH R hR1
  have hR : (0 : ℝ) < R := by exact_mod_cast hR1
  set g₀ : ℝ := 1 / (2 * Real.pi ^ 2 * (R : ℝ) ^ 4) with hg₀
  have hg₀0 : 0 < g₀ := by positivity
  set c₃ : ℝ := ((N : ℝ) ^ 2 - 1) / 4 * g₀ ^ 2 with hc₃
  have hc₃0 : 0 < c₃ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  obtain ⟨βbar, hbig⟩ := eventually_atTop.mp
    ((eventually_main (C₁ := K.βstar / kappa N + 2 * Real.log K.b) (CR := CR) hκ hε0 hη0 hR
      hc₃0).and (eventually_ge_atTop (max (max βbar1 βbarR) 1)))
  refine ⟨βbar, fun β hβ μ hμ => ?_⟩
  obtain ⟨⟨hCRb, hexpR, hlogb⟩, hβmax⟩ := hbig β hβ
  have hβ1 : βbar1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβmax
  have hβR : βbarR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβmax
  have hβone : 1 ≤ β := le_trans (le_max_right _ _) hβmax
  have hL := hLH.2 β hβ1
  -- `2R < b^{3εn}`
  have hRlt : 2 * (R : ℝ) < (K.b : ℝ) ^ (3 * min (1 / 4 : ℝ) (η / 6) * (K.stepsM1 β : ℝ)) := by
    have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
    have hn0 : 0 ≤ min (1 / 4 : ℝ) (η / 6) * (K.stepsM1 β : ℝ) := by positivity
    have := Real.rpow_le_rpow_of_exponent_le hb1
      (by linarith : min (1 / 4 : ℝ) (η / 6) * (K.stepsM1 β : ℝ) ≤
        3 * min (1 / 4 : ℝ) (η / 6) * K.stepsM1 β)
    exact hexpR.trans_le (hL.2.2.2.2.2.1.trans this)
  -- Steps 1 and 2 for every multiple `L` of `L₂`
  set a : ℝ := c₃ / β ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have hstep12 : ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) →
      ∃ H : (↥(CondExp.Y0 (CondExp.hgt K β R)) → SU N) → ℝ, Measurable H ∧
        (∀ u, 0 ≤ H u ∧ H u ≤ 2) ∧ InfVol.GaugeInvY (CondExp.Y0 (CondExp.hgt K β R)) H ∧
        a ≤ covariance
          (fun U => H (InfVol.restr (CondExp.Y0 (CondExp.hgt K β R)) (periodic L U)))
          (fun U => H (InfVol.restr (CondExp.Y0 (CondExp.hgt K β R))
            (translate (CondExp.y4 (CondExp.hgt K β R)) (periodic L U)))) (wilsonLaw L β) := by
    intro L hLd
    obtain ⟨F, hF⟩ := hFlow β hβ1 L hLd
    have hFL := hL.2.2.2.2.2.2.2 L hLd F hF
    have hM : F.Def (K.levelM β) := hFL.1 _ (by omega)
    have hβs := hFL.2.1 (K.levelM β) (by omega)
    have hcov : a ≤ covM F (K.levelM β) hM (plaqFn 0) (plaqFn R) :=
      cov_lower hN hg₀0 (gamma_lower hR1 hRC (hγ (K.levelM β) R hR1)) (by positivity) hβs.1
        hβs.2 hCRb (hPR β hβR L hLd F hF hM)
    exact step2 hCE hLH hβ1 hR4 hRq hRlt hLd hF hM hcov
  -- `L₂` is even, and the properties of Statement 9.4
  obtain ⟨F₂, hF₂⟩ := hFlow β hβ1 (K.sideM1 β) dvd_rfl
  have h4 := (hL.2.2.2.2.2.2.2 _ dvd_rfl F₂ hF₂).2.2.2 0 (Nat.zero_le _)
  rw [side0_eq hF₂] at h4
  have heven : Even (K.sideM1 β : ℕ) := even_iff_two_dvd.mpr (dvd_trans (by norm_num) h4)
  have hP := hMurp β (by linarith) (K.sideM1 β) heven μ hμ
  -- Step 3
  obtain ⟨Lk, hdiv, htend, hconv⟩ := hμ
  have hh : 1 ≤ CondExp.hgt K β R := one_le_hgt hR4 hR1
  obtain ⟨Hh, hHc, hHg, hHd, hHb, hHcov⟩ := hWit β (K.sideM1 β) μ Lk hdiv htend hconv
    (CondExp.Y0 (CondExp.hgt K β R)) (CondExp.y4 (CondExp.hgt K β R)) (Y0_disjoint hh) a ha
    (Eventually.of_forall fun k => hstep12 (Lk k) (hdiv k))
  -- Step 4
  obtain ⟨hc4, hX⟩ := step4 hLast hP hh hHc hHg hHd hHb (by positivity) hHcov
  -- Step 5
  have hℓ : 0 < Real.log (8 / (a / 4)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hXle : Real.exp ((1 - η) * (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)) * β) ≤
      2 * (CondExp.hgt K β R : ℝ) / Real.log (8 / (a / 4)) := by
    have e : (1 - η) * (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)) * β = (1 - η) * β / kappa N := by
      unfold kappa
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      field_simp
    rw [e]
    exact final_bound hκ (by linarith) hε3 hR (pow_pos (by exact_mod_cast K.b_pos) _)
      hL.2.2.2.2.2.2.1 (hgt_cast hR4) hℓ hlogb
  have hXpos := Real.exp_pos ((1 - η) * (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)) * β)
  unfold correlationLength
  exact le_iSup₂ (f := fun (X : ℝ) (_ : 0 < X ∧ CorrelationLengthAtLeast μ X) => ENNReal.ofReal X)
    _ ⟨hXpos, hX _ hXpos hXle⟩

end YMFlow.M1.MainM1
