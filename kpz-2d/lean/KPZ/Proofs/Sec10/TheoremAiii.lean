module

public import KPZ.Statements.Sec10.TheoremAiii
public import KPZ.Statements.Sec10.Radii
public import KPZ.Statements.Sec06.Measurements
import KPZ.Proofs.AssemblyAii
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.Foundations.Law.Size
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Sanity

/-! # Deduction of Theorem A(iii) from the weak- and strong-radius estimates

The proof follows Section 10.7.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

private theorem scale_band {a b x c d : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hx : x ∈ Set.Icc c d) (hc : 0 < c)
    {C : ℝ} (hC : 1 ≤ C) (hlo : b / c ≤ C) (hhi : d ≤ C) :
    x / a ∈ Set.Icc C⁻¹ C := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨(le_div_iff₀ ha0).2 ?_, (div_le_iff₀ ha0).2 ?_⟩
  · have hb : b ≤ C * c := (div_le_iff₀ hc).1 hlo
    rw [inv_mul_eq_div, div_le_iff₀ hC0]
    calc
      a ≤ b := hab
      _ ≤ C * c := hb
      _ ≤ x * C := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.1 hC0.le
  · calc
      x ≤ d := hx.2
      _ ≤ C := hhi
      _ ≤ C * a := le_mul_of_one_le_right hC0.le ha

private theorem widen_band {x B C : ℝ} (hB : 1 ≤ B) (hBC : B ≤ C)
    (hx : x ∈ Set.Icc B⁻¹ B) : x ∈ Set.Icc C⁻¹ C :=
  ⟨(inv_anti₀ (zero_lt_one.trans_le hB) hBC).trans hx.1, hx.2.trans hBC⟩

private theorem coupling_band {B n q : ℝ} (hB : 1 ≤ B)
    (hn : n ∈ Set.Icc B⁻¹ B) (hq : q ∈ Set.Icc B⁻¹ B) :
    let D := max (2 * Real.pi * B ^ 4) (B ^ 4 / (2 * Real.pi))
    q / (2 * Real.pi * n ^ 3) ∈ Set.Icc D⁻¹ D := by
  dsimp
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hn0 : 0 < n := (inv_pos.mpr hB0).trans_le hn.1
  have hp : 0 < 2 * Real.pi := by positivity
  have hnum : 0 ≤ q := (inv_pos.mpr hB0).le.trans hq.1
  constructor
  · apply (inv_anti₀ (by positivity : 0 < 2 * Real.pi * B ^ 4) (le_max_left _ _)).trans
    calc
      (2 * Real.pi * B ^ 4)⁻¹ = B⁻¹ / (2 * Real.pi * B ^ 3) := by
        field_simp
      _ ≤ q / (2 * Real.pi * n ^ 3) :=
        div_le_div₀ hnum hq.1 (by positivity) (by gcongr; exact hn.2)
  · apply le_trans _ (le_max_right _ _)
    calc
      q / (2 * Real.pi * n ^ 3) ≤ B / (2 * Real.pi * (B⁻¹) ^ 3) :=
        div_le_div₀ hB0.le hq.2 (by positivity) (by gcongr; exact hn.1)
      _ = B ^ 4 / (2 * Real.pi) := by
        field_simp

private theorem reciprocal_bare_bound {a v C : ℝ} (hv : 0 < v) (ha : v ≤ a)
    (hhi : a ≤ v + C * v ^ 2) :
    0 ≤ 1 / v - 1 / a ∧ 1 / v - 1 / a ≤ C := by
  have ha0 := hv.trans_le ha
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ C * v ^ 2) (by positivity)
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le hv ha)
  · rw [div_sub_div _ _ hv.ne' ha0.ne', div_le_iff₀ (mul_pos hv ha0)]
    have h := mul_le_mul_of_nonneg_left ha (mul_nonneg hC hv.le)
    nlinarith

private theorem positive_part_error {a x : ℝ} (ha : 0 ≤ a) :
    |a - max x 0| ≤ |a - x| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
  rw [max_eq_right (le_of_not_ge hx), sub_zero, abs_of_nonneg ha,
    abs_of_nonneg (by linarith : 0 ≤ a - x)]
  linarith

private theorem measurements_at_strong_radii
    (hLarge : LargeStrongRadiusMeasurements.Stmt) (hShort : BoundedStrongRadiusMeasurements.Stmt)
    (η : Mollifier) (u Cw : ℝ) (hu : 0 < u) (hCw : 1 ≤ Cw) :
    ∃ B K : ℝ, 1 ≤ B ∧ 1 ≤ K ∧
    ∀ (l : ℝ≥0∞), l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ v : ℝ, TwoSidedWindow Cw (exitCutoff η v u) v →
    ∀ T : ℝ, 1 ≤ T →
      let A := growthSize η v u P ξ (max T 2)
      let d := exitCutoff η v u / Real.sqrt T
      K * Real.sqrt (T * A) ≤ l.toReal * Real.sqrt T →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      spread μ / A ∈ Set.Icc B⁻¹ B ∧
      pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc B⁻¹ B ∧
      measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc B⁻¹ B := by
  obtain ⟨Kl, Cl, T₀, hKl, hCl, hT₀, large⟩ := hLarge η Cw hCw
  obtain ⟨Ks, Cs, c, hKs, hCs, hc, short⟩ := hShort η Cw T₀ hCw (by linarith)
  obtain ⟨cs, Cu, hcs, upper⟩ := growthUpperBound η Cw hCw
  let L := 1 + |Cu| * T₀
  let c' := min c 1
  let B := max Cl (max Cs (L ^ 3 / c'))
  have hL : 1 ≤ L := by
    dsimp [L]
    nlinarith [abs_nonneg Cu]
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hB : 1 ≤ B := hCl.trans (le_max_left _ _)
  have hBs : Cs ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBlo : L ^ 3 / c' ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, max Kl Ks, hB, (by linarith [le_max_left Kl Ks]), ?_⟩
  intro l hl Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl v hw T hT
  dsimp only
  let A := growthSize η v u P ξ (max T 2)
  change max Kl Ks * Real.sqrt (T * A) ≤ l.toReal * Real.sqrt T → _
  intro hperiod μ hμ
  have hmax := le_max_right T (2 : ℝ)
  have heq := (Foundations.growthSizeWellDefined η v u hw.v_pos hu).2 Ω P ξ hξ.toIsWhiteNoise (max T 2) hmax
  have hA : 1 ≤ A := by
    rw [show A = _ from heq]
    exact one_le_twoEndedGrowthSize η v P _ ξ _
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.2 (zero_lt_one.trans_le hT)
  by_cases hlarge : T₀ ≤ T
  · have hT₂ := hT₀.trans hlarge
    have hAT : A = twoEndedGrowthSize η (exitCutoff η v u) v P ξ T := by
      simpa only [A, max_eq_left hT₂] using heq
    have hp : Kl * growthRadius η (exitCutoff η v u) v P ξ T ≤ l.toReal * Real.sqrt T := by
      unfold growthRadius
      rw [← hAT]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hperiod
    obtain ⟨hN, hV, hQ⟩ := large l hl Ω P ξ hξ Ωl Pl ξl hξl _ v hw T hlarge hp μ hμ
    rw [← hAT] at hN hV hQ
    exact ⟨widen_band hCl (le_max_left _ _) hN, widen_band hCl (le_max_left _ _) hV,
      widen_band hCl (le_max_left _ _) hQ⟩
  · have hT₀' := (le_of_not_ge hlarge)
    have hmax₀ : max T 2 ≤ T₀ := max_le hT₀' hT₀
    have hA₂ : twoEndedGrowthSize η (exitCutoff η v u) v P ξ 2 = 1 :=
      ((Foundations.growthSizeWellDefined η v u hw.v_pos hu).2 Ω P ξ hξ.toIsWhiteNoise 2 le_rfl).symm.trans
        (growthSize_two η v u P ξ)
    have hU := upper Ω P ξ hξ _ v hw 2 (max T 2) le_rfl hmax
    rw [hA₂, div_one, ← heq] at hU
    have hx : 1 ≤ max T 2 / 2 := (le_div_iff₀ (by norm_num)).2 (by simp)
    have hy : (max T 2 / 2) ^ cs ≤ T₀ := calc
      _ ≤ (max T 2 / 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := by rw [Real.rpow_one]; linarith
    have hAL : A ≤ L := by
      calc
        A ≤ Cu * (max T 2 / 2) ^ cs := hU
        _ ≤ |Cu| * T₀ :=
          mul_le_mul (le_abs_self _) hy (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
        _ ≤ L := by dsimp [L]; linarith
    have hKs' : Ks ≤ l.toReal := by
      apply le_of_mul_le_mul_right _ hsqrt
      calc
        Ks * Real.sqrt T ≤ max Kl Ks * Real.sqrt T :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt.le
        _ ≤ max Kl Ks * Real.sqrt (T * A) := by
          gcongr
          exact le_mul_of_one_le_right (zero_lt_one.trans_le hT).le hA
        _ ≤ _ := hperiod
    obtain ⟨hN, hV, hQ⟩ := short l hl Ωl Pl ξl hξl _ v hw T ⟨hT, hT₀'⟩ hKs' μ hμ
    have h₁ : A ≤ L ^ 3 := hAL.trans (by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 3))
    have h₂ : A ^ 2 ≤ L ^ 3 := (by gcongr : A ^ 2 ≤ L ^ 2).trans (pow_le_pow_right₀ hL (by decide))
    have h₃ : A ^ 3 ≤ L ^ 3 := by gcongr
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
    have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
    exact ⟨scale_band hA h₁ ⟨(min_le_right _ _).trans hN.1, hN.2⟩ hc' hB hBlo hBs,
      scale_band hA2 h₂ ⟨(min_le_left _ _).trans hV.1, hV.2⟩ hc' hB hBlo hBs,
      scale_band hA3 h₃ ⟨(min_le_left _ _).trans hQ.1, hQ.2⟩ hc' hB hBlo hBs⟩

/-- The deduction in Section 10.7. The plane is passed to a regular version
for the growth-window estimates; the paper's A is unchanged by that passage. -/
theorem strongCouplingMeasurements_of
    (h1 : WeakRadiusMeasurements.Stmt) (h2 : LargeStrongRadiusMeasurements.Stmt)
    (h3 : BoundedStrongRadiusMeasurements.Stmt) : StrongCouplingMeasurements.Stmt := by
  intro η
  obtain ⟨v₁, Cd, hv₁, hCd, -, -, -, hbare, hdisk⟩ := diskProblem η
  obtain ⟨uW, θ, Cw', a₀, a₁, huW, hθ, hCw', weak⟩ := h1 η
  refine ⟨min 1 uW, lt_min zero_lt_one huW, ?_⟩
  intro uStar hu hu₀
  obtain ⟨v₀, Cw, hv₀, hCw, window⟩ :=
    exitCutoff_twoSidedWindow η v₁ Cd uStar hv₁ hCd hu hbare
  obtain ⟨B, K, hB, hK, strong⟩ := measurements_at_strong_radii h2 h3 η
    uStar Cw hu hCw
  let D := max B (max (2 * Real.pi * B ^ 4) (B ^ 4 / (2 * Real.pi)))
  let E := 2 * Real.pi * (1 / uStar + Cd)
  let W := 2 * Real.pi * (3 * Cw' + |a₀| + |a₁| + Cd)
  let C := D + E + W
  have hp : 0 < 2 * Real.pi := by positivity
  have hD : 1 ≤ D := hB.trans (le_max_left _ _)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hDC : D ≤ C := by dsimp [C]; linarith
  refine ⟨min v₀ v₁, lt_min hv₀ hv₁, C, K, hD.trans hDC, hK, ?_⟩
  intro l hl Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl v ε L R hv hv₀' hε hεL hR hlR
  dsimp only
  intro μ hμ
  let Re := exitRadius η v uStar ε
  let T := (R / Re) ^ 2
  let d := ε / R
  let A := growthSize η v uStar P ξ (max T 2)
  let g := measuredCoupling η d v μ Pl ξl
  let x := 2 * Real.pi / v - Real.log (R / ε)
  have hRe : 0 < Re := by unfold Re exitRadius; positivity
  have hd : 0 < d := div_pos hε hR
  have hlreal : l.toReal = L / R := by
    rw [hlR, ENNReal.toReal_ofReal (div_nonneg (hε.le.trans hεL) hR.le)]
  have hw := window v hv (hv₀'.trans (min_le_left _ _))
  have hvle := hv₀'.trans (min_le_right _ _)
  obtain ⟨hbare₁, hbare₂⟩ := hbare v ⟨hv.le, hvle⟩
  have ha := hv.trans_le hbare₁
  obtain ⟨hbare_nonneg, hbare_le⟩ := reciprocal_bare_bound hv hbare₁ hbare₂
  have hlog_exit : Real.log (Re / ε) = 2 * Real.pi / cutoffCoupling η v - 2 * Real.pi / uStar := by
    unfold Re exitRadius
    rw [mul_div_cancel_left₀ _ hε.ne', Real.log_exp]
  constructor
  · intro hRR hperiod
    have hq : 1 ≤ R / Re := (le_div_iff₀ hRe).2 (by simpa using hRR)
    have hT : 1 ≤ T := one_le_pow₀ hq
    have hsqrt : Real.sqrt T = R / Re := Real.sqrt_sq (zero_le_one.trans hq)
    have hd_eq : exitCutoff η v uStar / Real.sqrt T = d := by
      rw [hsqrt, exitCutoff_eq_div η v uStar hε]
      change (ε / Re) / (R / Re) = ε / R
      field_simp
    have hl_scale : l.toReal * Real.sqrt T = L / Re := by
      rw [hlreal, hsqrt]
      field_simp
    have hperiod' : K * Real.sqrt (T * A) ≤ l.toReal * Real.sqrt T := by
      rw [hl_scale, le_div_iff₀ hRe]
      nlinarith only [hperiod]
    obtain ⟨ξr, hξr, -⟩ := Foundations.regularVersion ⊤ Ω P ξ hξ
    have hAr : A = growthSize η v uStar P ξr (max T 2) :=
      (Foundations.growthSizeWellDefined η v uStar hv hu).1 Ω P ξ hξ Ω P ξr hξr.toIsWhiteNoise _
    have hμ' : IsStationaryLaw η (exitCutoff η v uStar / Real.sqrt T) v l μ := by
      rw [hd_eq]
      exact hμ
    obtain ⟨hN, hV, hQ⟩ :=
      strong l hl Ω P ξr hξr Ωl Pl ξl hξl v hw T hT (hAr ▸ hperiod') μ hμ'
    rw [hd_eq] at hV hQ
    rw [← hAr] at hN hV hQ
    have hA0 : 0 < A := zero_lt_one.trans_le (one_le_growthSize η v uStar P ξ (max T 2))
    have hN0 : 0 < spread μ / A := (inv_pos.mpr (zero_lt_one.trans_le hB)).trans_le hN.1
    have hNne : spread μ ≠ 0 := by
      intro hzero
      rw [hzero, zero_div] at hN0
      exact (lt_irrefl _ hN0)
    have hg : g = (measuredNoise η d v μ Pl ξl / A ^ 3) / (2 * Real.pi * (spread μ / A) ^ 3) := by
      unfold g measuredCoupling
      field_simp
    have hgD : g ∈ Set.Icc D⁻¹ D := by
      rw [hg]
      have h := coupling_band hB hN hQ
      exact ⟨(inv_anti₀ (by positivity) (le_max_right _ _)).trans h.1,
        h.2.trans (le_max_right _ _)⟩
    have hg0 : 0 < g := (inv_pos.mpr (zero_lt_one.trans_le hD)).trans_le hgD.1
    have hgInv : g⁻¹ ≤ D := by
      simpa using inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le hD)) hgD.1
    have hx : x ≤ E := by
      have hh := Real.log_le_log (div_pos hRe hε) (div_le_div_of_nonneg_right hRR hε.le)
      rw [hlog_exit] at hh
      unfold x E
      have hm := mul_le_mul_of_nonneg_left hbare_le hp.le
      simp only [div_eq_mul_inv, one_mul] at hh hm ⊢
      linarith
    have hError : |g⁻¹ - max x 0| ≤ C := by
      rw [abs_le]
      have hx' : max x 0 ≤ E := max_le hx hE
      have hx0 : 0 ≤ max x 0 := le_max_right _ _
      constructor <;> linarith [inv_nonneg.mpr hg0.le]
    have hBC : B ≤ C := (le_max_left _ _).trans hDC
    exact ⟨widen_band hB hBC hN, widen_band hB hBC hV, widen_band hB hBC hQ,
      widen_band hD hDC hgD, hError⟩
  · intro hεR hRmin
    obtain ⟨hRRe, hRL⟩ := le_min_iff.mp hRmin
    have hd1 : d ≤ 1 := (div_le_one hR).2 hεR
    have hl1 : 1 ≤ l := by
      rw [hlR, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hR).2 (by simpa using hRL))
    have hinv : 1 / d = R / ε := by dsimp [d]; field_simp
    have hlog_le : Real.log (1 / d) ≤
        2 * Real.pi / cutoffCoupling η v - 2 * Real.pi / uStar := by
      rw [hinv, ← hlog_exit]
      exact Real.log_le_log (div_pos hR hε) (div_le_div_of_nonneg_right hRRe hε.le)
    have hden : 1 / uStar ≤ 1 / cutoffCoupling η v -
        (2 * Real.pi)⁻¹ * Real.log (1 / d) := by
      have h := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hp.le)
      rw [mul_sub] at h
      have h₁ : (2 * Real.pi)⁻¹ * (2 * Real.pi / cutoffCoupling η v) =
          1 / cutoffCoupling η v := by field_simp
      have h₂ : (2 * Real.pi)⁻¹ * (2 * Real.pi / uStar) = 1 / uStar := by field_simp
      linarith
    have hpole : (2 * Real.pi)⁻¹ * Real.log (1 / d) < 1 / cutoffCoupling η v := by
      linarith [one_div_pos.mpr hu]
    let u := referenceCoupling η d v
    have hueq : 1 / u = 1 / cutoffCoupling η v -
        (2 * Real.pi)⁻¹ * Real.log (1 / d) := (hdisk v hv hvle d hd hd1 hpole).1
    have hu_pos : 0 < u := one_div_pos.mp (hueq.symm ▸ (one_div_pos.mpr hu).trans_le hden)
    have hu_le : u ≤ uStar :=
      (div_le_div_iff_of_pos_left zero_lt_one hu hu_pos).1 (hueq.symm ▸ hden)
    have hu1 : u ≤ 1 := hu_le.trans (hu₀.trans (min_le_left _ _))
    have hwu : WeakCoupling η uW d v := ⟨hd, hd1, hv, hpole, hu_pos,
      hu_le.trans (hu₀.trans (min_le_right _ _))⟩
    obtain ⟨hg, -, -, hb⟩ := weak Ωl Pl l ξl hξl hl1 hl d v hwu μ hμ
    refine ⟨hg, ?_⟩
    have hb' : |(2 * Real.pi * g)⁻¹ - u⁻¹ - a₀ - a₁ * u| ≤ 3 * Cw' := by
      refine hb.trans ?_
      have hdθ : d ^ θ ≤ 1 := Real.rpow_le_one hd.le hd1 hθ.le
      have hlt : 1 ≤ l.toReal := by rw [hlreal]; exact (le_div_iff₀ hR).2 (by simpa using hRL)
      have hlθ : l.toReal ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlt (by linarith)
      have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu_pos.le hu1
      have htot : u ^ 2 + d ^ θ + l.toReal ^ (-θ) ≤ 3 := by linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left htot hCw'
    have hbare_abs : |1 / v - 1 / cutoffCoupling η v| ≤ Cd := by
      rw [abs_of_nonneg hbare_nonneg]
      exact hbare_le
    have hx : x = (2 * Real.pi) * (u⁻¹ + (1 / v - 1 / cutoffCoupling η v)) := by
      unfold x
      rw [← hinv]
      rw [← one_div u, hueq]
      field_simp
      ring
    have herr :
        g⁻¹ - x = (2 * Real.pi) * (((2 * Real.pi * g)⁻¹ - u⁻¹ - a₀ - a₁ * u) +
          a₀ + a₁ * u - (1 / v - 1 / cutoffCoupling η v)) := by
      rw [hx, mul_inv_rev]
      field_simp
      ring
    have ha₁' : |a₁ * u| ≤ |a₁| := by
      rw [abs_mul, abs_of_pos hu_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) hu1
    have hsum : |((2 * Real.pi * g)⁻¹ - u⁻¹ - a₀ - a₁ * u) +
          a₀ + a₁ * u - (1 / v - 1 / cutoffCoupling η v)| ≤ 3 * Cw' + |a₀| + |a₁| + Cd := by
      let J := (2 * Real.pi * g)⁻¹ - u⁻¹ - a₀ - a₁ * u
      have hJ : |J + a₀| ≤ 3 * Cw' + |a₀| :=
        (abs_add_le J a₀).trans (add_le_add hb' le_rfl)
      rw [← abs_neg (1 / v - 1 / cutoffCoupling η v)] at hbare_abs
      change |J + a₀ + a₁ * u - (1 / v - 1 / cutoffCoupling η v)| ≤ _
      rw [sub_eq_add_neg (J + a₀ + a₁ * u)]
      calc
        _ ≤ |J + a₀ + a₁ * u| + |-(1 / v - 1 / cutoffCoupling η v)| := abs_add_le _ _
        _ ≤ (|J + a₀| + |a₁ * u|) + Cd := add_le_add (abs_add_le _ _) hbare_abs
        _ ≤ _ := add_le_add (add_le_add hJ ha₁') le_rfl
    calc
      |g⁻¹ - max x 0| ≤ |g⁻¹ - x| := positive_part_error (by positivity)
      _ ≤ W := by rw [herr, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left hsum hp.le
      _ ≤ C := by dsimp [C]; linarith

end KPZ
