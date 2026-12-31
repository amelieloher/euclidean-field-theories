module

public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.Concentration.Crossing
import KPZ.Proofs.Sec09a.Concentration.Disks
import KPZ.Proofs.Sec09a.Concentration.Geometry
import KPZ.Proofs.Sec09a.Concentration.Join
import KPZ.Proofs.Sec09a.Concentration.Regional
import KPZ.Proofs.Sec09a.Concentration.Scales
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Upper tail at the velocity threshold

The contradiction argument in the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem trial_from_exit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {u s q H ρ : ℝ}
    (hs : 2 ≤ s) (hq : 0 < q)
    (hlarge : q ≤ P.real {ω | H < twoEndedHeight η d v ξ 0 s 0 0 ω})
    (o x y : Plane)
    (hexit : let I := Icc (u + 1) (u + s - 1)
      let T := {X : Path | ∀ r ∈ I ∩ Icc u (u + s), X r ∈ Metric.closedBall o (2 * ρ)}
      sampledLaw η d v P ξ I u (u + s) (Kernel.const Ω (Measure.dirac (x, y)))
        (Prod.snd ⁻¹' Tᶜ) ≤ ENNReal.ofReal (q / 8)) :
    q / 2 ≤ P.real {ω | ENNReal.ofReal (Real.exp (H - 1)) <
      restrictedMass η d v ξ (Icc (u + 1) (u + s - 1)) u (u + s)
        (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o (2 * ρ)) ω} := by
  let U := {ω | H < twoEndedHeight η d v ξ u (u + s) x y ω}
  let U₀ := {ω | H < twoEndedHeight η d v ξ 0 s 0 0 ω}
  let V := {ω | ENNReal.ofReal (Real.exp (H - 1)) <
    restrictedMass η d v ξ (Icc (u + 1) (u + s - 1)) u (u + s)
      (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o (2 * ρ)) ω}
  have hst : u + 2 ≤ u + s := by linarith
  have hh := concentration_confined_crossing (η := η) hξ hd hv hst x y
    (Metric.closedBall o (2 * ρ)) Metric.isClosed_closedBall H
  have hle : (1 / 2 : ℝ≥0∞) * P U ≤ (1 / 2 : ℝ≥0∞) * P V + ENNReal.ofReal (q / 8) :=
    hh.trans (add_le_add_right hexit _)
  have heq : P U = P U₀ := by
    have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise u (u + s) hst).2.1
    have hm₀ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 s
      (by linarith)).2.1
    have he := concentration_height_law (η := η) (u := u) hξ.toIsWhiteNoise hd hv hs x y
    have h := congrArg (fun μ : Measure ℝ => μ (Ioi H)) he
    rw [Measure.map_apply (hm x y) measurableSet_Ioi,
      Measure.map_apply (hm₀ 0 0) measurableSet_Ioi] at h
    exact h
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) (measure_ne_top P V), ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top P V))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf, heq,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  change _ ≤ P.real V
  change q ≤ P.real U₀ at hlarge
  change (1 / 2 : ℝ) * P.real U₀ ≤ (1 / 2 : ℝ) * P.real V + q / 8 at hreal
  linarith only [hreal, hlarge, hq]

theorem concentration_upper_tail (hJensen : JensenJoin.Stmt) (hDef : Deficit.Stmt)
    (hPath : SampledPathTails.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw)
    (Λ : ℝ) (hΛ : 2 ≤ Λ) :
    ∃ C α₀ : ℝ, 1 ≤ C ∧ 4 ≤ α₀ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow Cw d v →
      ∀ s : ℕ, 4 ≤ s → ∀ b α : ℝ, 1 ≤ b → α₀ ≤ α → α ≤ b / C →
      (∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s + 2 * ⌈(s : ℝ) * Real.exp (3 * α)⌉ →
        hatGrowthSize η d v P ξ j ≤ Λ * b) →
      P.real {ω | velocity η d v P ξ * s + (2 * Λ + 1) * b <
        twoEndedHeight η d v ξ 0 s 0 0 ω} ≤ Real.exp (-α) := by
  obtain ⟨CJ, hCJ, hJ⟩ := hJensen η Cw hCw
  obtain ⟨CD, hCD, hD⟩ := hDef η Cw hCw
  obtain ⟨CP, cP, hCP, hcP, hP⟩ := hPath
  let C := 32 * (CD + CJ + Real.log 512 + 2)
  have hlog : 0 ≤ Real.log 512 := Real.log_nonneg (by norm_num)
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hCD, hCJ, hlog]
  let α₀ := 16 + 8 * CP + 32 / cP + 1008 * Λ
  have hα₀ : 16 ≤ α₀ := by
    dsimp [α₀]
    linarith only [hCP, div_pos (by norm_num : (0 : ℝ) < 32) hcP, hΛ]
  refine ⟨C, α₀, hC, by linarith only [hα₀], ?_⟩
  intro Ω _ P _ ξ hξ d v hwin s hs b α hb hα hαb hmax
  have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith only [hs4]
  have hα16 : 16 ≤ α := hα₀.trans hα
  have hαp : 0 < α := by linarith only [hα16]
  have hC0 : 0 < C := by linarith only [hC]
  have hbC := (le_div_iff₀ hC0).mp hαb
  have hCb : C ≤ b := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ α by linarith only [hα16]) hC0.le
    linarith only [hbC, h]
  let H := velocity η d v P ξ * s + (2 * Λ + 1) * b
  let q := Real.exp (-α)
  let a := Real.exp (α / 2)
  let uN := ⌈(s : ℝ) * Real.exp (3 * α)⌉₊
  let u : ℝ := uN
  let ρ := Real.sqrt (a * s * (Λ * b))
  have haq : 1 ≤ a := Real.one_le_exp (by positivity)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hαp])
  have hu₁ : (s : ℝ) * Real.exp (3 * α) ≤ u := Nat.le_ceil _
  have hex3 : 1 ≤ Real.exp (3 * α) := Real.one_le_exp (by positivity)
  have hu_s₀ : (s : ℝ) ≤ s * Real.exp (3 * α) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hex3 hs0.le
  have hu_s : (s : ℝ) ≤ u := hu_s₀.trans hu₁
  have hu₄ : 4 ≤ u := hs4.trans hu_s
  have hu₂ : u ≤ 2 * ((s : ℝ) * Real.exp (3 * α)) := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ (s : ℝ) * Real.exp (3 * α) by positivity)
    linarith only [he, hu_s₀, hs4]
  have hu_eq : u = (⌈(s : ℝ) * Real.exp (3 * α)⌉ : ℝ) :=
    natCast_ceil_eq_intCast_ceil (by positivity)
  have hAs := hmax s hs (by rw [← hu_eq]; linarith only [hu₄])
  have huN₄ : 4 ≤ uN := by
    change (4 : ℝ) ≤ (uN : ℝ) at hu₄
    exact_mod_cast hu₄
  have hAu := hmax uN huN₄ (by rw [← hu_eq]; change u ≤ _; linarith only [hu₄, hs4])
  have hΛb : 0 < Λ * b := mul_pos (by linarith only [hΛ]) (by linarith only [hb])
  have hΛb1 : 1 ≤ Λ * b := by nlinarith only [hΛ, hb, mul_nonneg (sub_nonneg.mpr hΛ) (sub_nonneg.mpr hb)]
  have hAs' : twoEndedGrowthSize η d v P ξ s ≤ Λ * b := (le_max_left _ _).trans hAs
  have hρs : Real.sqrt (s : ℝ) ≤ ρ := by
    apply Real.sqrt_le_sqrt
    calc
      (s : ℝ) = 1 * (s : ℝ) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right haq hs0.le) hΛb1
        (by norm_num) (by positivity)
  have hρm : Real.sqrt (s : ℝ) / 2 ≤ ρ := by
    linarith only [Real.sqrt_nonneg (s : ℝ), hρs]
  have hdρ : d / 4 < ρ := by
    have h := Real.sqrt_le_sqrt hs4
    rw [show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]] at h
    linarith only [h, hρs, hwin.d_le_one]
  by_contra! hbad
  have htrial (o x y : Plane) (hx : x ∈ Metric.closedBall o (Real.sqrt (s : ℝ) / 2))
      (hy : y ∈ Metric.closedBall o (Real.sqrt (s : ℝ) / 2)) :
      q / 2 ≤ P.real {ω | ENNReal.ofReal (Real.exp (H - 1)) <
        restrictedMass η d v ξ (Icc (u + 1) (u + s - 1)) u (u + s)
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o (2 * ρ)) ω} := by
    refine trial_from_exit hξ hwin.d_pos hwin.v_pos.le (by linarith only [hs4]) hq hbad.le o x y ?_
    have hpath := (hP η d v ⊤ hwin.d_pos hwin.v_pos le_top Ω P ξ hξ u (u + s)
      (by linarith only [hs4]) x y).2
    have hzsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by positivity)
    have hzρ : Real.sqrt a * Real.sqrt ((u + s - u) *
        twoEndedGrowthSize η d v P ξ (u + s - u)) ≤ ρ := by
      rw [add_sub_cancel_left, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by rw [mul_assoc]; gcongr)
    have hsmall := concentration_exit_bound hpath (by linarith only [hs4] : u < u + s)
      (Metric.closedBall_subset_closedBall hρm hx) (Metric.closedBall_subset_closedBall hρm hy)
      (Real.sqrt_nonneg a) hzρ
    rw [hzsq] at hsmall
    refine hsmall.trans (ENNReal.ofReal_le_ofReal (concentration_exit_error hCP hcP hαp.le ?_ ?_))
    · dsimp [α₀] at hα
      linarith only [hα, div_pos (by norm_num : (0 : ℝ) < 32) hcP, hΛ]
    · dsimp [α₀] at hα
      linarith only [hα, hCP, hΛ]
  obtain ⟨S, F, B, hS, hF, hB, hvol, hmass, hfail, hoff, hsupp, hgood⟩ :=
    concentration_try_disks hξ hwin.d_pos hwin.v_pos.le (by linarith only [hs4]) hq hq1
      hρm hdρ htrial
  let R := 11 * ρ / q
  let E := 121 * (Λ * b) * Real.exp (-(α / 2))
  let κ := Real.exp (-(E + 1 / 2)) / ((2 * Real.pi) ^ 2 * (u * s))
  let V := (Real.pi * (s : ℝ) / 4) ^ 2
  let τ := q / 4 * V
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hτ : 0 < τ := mul_pos (by positivity) hV
  have hu0 : 0 < u := by linarith only [hu₄]
  have hdensity z ω (hw : (z, ω) ∈ S) :
      κ ≤ bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z :=
    concentration_cut_density hu0 hs0 (hsupp z ω hw).1 (hsupp z ω hw).2.1
      (hsupp z ω hw).2.2 (concentration_radius_error hs0 hΛb hu₁)
  have ⟨_, _, _, _, hdef, _, _⟩ := hD Ω P ξ hξ d v hwin
  have hds : deficit η d v P ξ s ≤ Λ * b - 1 := by
    have h := (le_max_right _ _ : 1 + deficit η d v P ξ s ≤ hatGrowthSize η d v P ξ s).trans hAs
    linarith only [h]
  have hdu : deficit η d v P ξ u ≤ Λ * b - 1 := by
    have h := (le_max_right _ _ : 1 + deficit η d v P ξ u ≤ hatGrowthSize η d v P ξ u).trans hAu
    linarith only [h]
  have hdtotal := (hdef (2 * u + s) (by linarith only [hu₄, hs4])).1
  have hM : Real.sqrt (∫ ω, (twoEndedHeight η d v ξ 0 s 0 0 ω - (H - 1)) ^ 2 ∂P) ≤
      5 * Λ * b := by
    have hLp := Foundations.twoEndedIntegrable η d v ⊤ hwin.d_pos hwin.v_pos.le le_top
      Ω P ξ hξ.toIsWhiteNoise 0 s (by linarith only [hs4]) 0 0 2 (by simp)
    rw [concentration_shifted_square hLp]
    let m := meanHeight η d v P ξ s
    let σ := Real.sqrt (variance (twoEndedHeight η d v ξ 0 s 0 0) P)
    have hσ : σ ≤ Λ * b := by
      change 1 + σ ≤ Λ * b at hAs'
      linarith only [hAs']
    have hσ2 := Real.sq_sqrt (variance_nonneg (twoEndedHeight η d v ξ 0 s 0 0) P)
    have hdeflo := (hdef s (by linarith only [hs4])).1
    have hdefeq : deficit η d v P ξ s = velocity η d v P ξ * s - m := rfl
    have hh : |m - (H - 1)| ≤ 4 * (Λ * b) := by
      rw [abs_le]
      rw [hdefeq] at hds hdeflo
      have hΛb2 : 2 * b ≤ Λ * b := mul_le_mul_of_nonneg_right hΛ (by linarith only [hb])
      have hCDb : CD ≤ b := by dsimp [C] at hCb; linarith only [hCb, hCJ, hlog, hCD]
      dsimp only [H]
      constructor <;> nlinarith only [hds, hdeflo, hΛb2, hb, hCDb]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    change variance (twoEndedHeight η d v ξ 0 s 0 0) P + (m - (H - 1)) ^ 2 ≤ _
    have hσsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hσ 2
    rw [hσ2] at hσsq
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    nlinarith only [hσsq, hh', sq_nonneg (Λ * b)]
  let r : Fin 4 → ℝ := ![0, u, u + s, 2 * u + s]
  have hr (j : Fin 3) : r j.castSucc + 2 ≤ r j.succ := by
    fin_cases j
    · change 0 + 2 ≤ u; linarith only [hu₄]
    · change u + 2 ≤ u + s; linarith only [hs4]
    · change u + s + 2 ≤ 2 * u + s; linarith only [hu₄]
  obtain ⟨Ξ, _, _, hΞ, hΞb, _, hJ⟩ := hJ Ω P ξ hξ d v hwin 2 (by norm_num) r hr 0 0
  have hjoin := concentration_join_disks hξ hwin.d_pos hwin.v_pos.le
    (show 2 ≤ u by linarith only [hu₄]) (show 2 ≤ (s : ℝ) by linarith only [hs4])
    hτ hκ hV S F B hS (concentration_regional_le hξ.toIsWhiteNoise _ hF)
    hB hvol hmass hoff (fun z ω hz i => by
      fin_cases i
      · exact (hsupp z ω hz).1
      · exact (hsupp z ω hz).2.1) hdensity hgood hM Ξ hΞ hΞb hJ
  have hent := concentration_entropy_error (a := E) hs0 hu0 hu₂
  have hpf : Real.sqrt (P.real F) ≤ Real.exp (-(α / 2)) :=
    (Real.sqrt_le_sqrt hfail).trans (concentration_failure_error hα16)
  have hsm : 126 * Λ * Real.exp (-(α / 2)) ≤ 1 / 4 := by
    have hh : 1008 * Λ ≤ α := by
      dsimp [α₀] at hα
      linarith only [hα, hCP, div_pos (by norm_num : (0 : ℝ) < 32) hcP]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hh, Real.add_one_le_exp (α / 2)]
  have herr := mul_le_mul_of_nonneg_right hpf (show 0 ≤ 5 * Λ * b by positivity)
  have herr' := mul_le_mul_of_nonneg_right hsm (show 0 ≤ b by linarith only [hb])
  change -4 * α - E - (1 / 2 + Real.log 512) ≤ Real.log (τ * κ) at hent
  have hsmallC : 2 * CJ + CD + (1 / 2 + Real.log 512) ≤ b / 8 := by
    dsimp [C] at hCb
    linarith only [hCb, hCD, hCJ, hlog]
  have hsmallα : 4 * α ≤ b / 8 := by
    have hep := mul_le_mul_of_nonneg_left (show 32 ≤ C by
      dsimp [C]; linarith only [hCD, hCJ, hlog]) hαp.le
    nlinarith only [hbC, hep]
  dsimp only [deficit] at hdu hdtotal
  dsimp only [H, E] at hjoin hent
  norm_num at hjoin
  nlinarith only [hjoin, hent, herr, herr', hdtotal, hdu, hsmallC, hsmallα, hb]

end KPZ
