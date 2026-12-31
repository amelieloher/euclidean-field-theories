module

public import SigmaModel.Statements.Range.Gap
public import SigmaModel.Statements.Range.Tests
public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Statements.Range.Upper
public import SigmaModel.Statements.Range.Time
public import SigmaModel.Statements.Model.Closable

/-!
# Assembly of t.gap, t.range and t.time
P2:L6341–6347, L6461–6481, L6544–6560, L6567–6611, L6615–6631.
Every unproved mathematical step is taken by its statement name.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

private theorem relaxation_time_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < tBeta n β := by
  unfold tBeta rBeta
  positivity

private theorem gap_from_poincare {ι : Type} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (K T : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hP : ∀ p ∈ gradGraph μ, varL2 μ p.fst ≤ K * T * ‖p.snd‖ ^ 2) :
    ENNReal.ofReal (K⁻¹ / T) ≤ gap μ := by
  unfold gap
  refine le_iInf fun p => le_iInf fun hp => le_iInf fun hv => ?_
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hv).mpr
  calc
    K⁻¹ / T * varL2 μ p.fst = varL2 μ p.fst / (K * T) := by field_simp
    _ ≤ ‖p.snd‖ ^ 2 := (div_le_iff₀ (mul_pos hK hT)).mpr
      (by simpa only [mul_comm] using hP p hp)

/-- P2:L6341–6347, from the smooth Poincaré estimate and Theorem E. -/
theorem assembleRelaxGap (lower : RelaxGapLower.Stmt) (close : RelaxGapClosure.Stmt)
    (slow : TheoremE.Stmt) : TheoremGap.Stmt := by
  intro n hn a ha
  obtain ⟨K, b₁, hK, hb₁, hlow⟩ := lower n hn a ha
  obtain ⟨M, b₂, hb₂, hupp⟩ := slow n hn a ha
  refine ⟨K⁻¹, max 1 M, max b₁ b₂, inv_pos.mpr hK, by positivity,
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ R μ _ hμ
  have hb₁β := (le_max_left b₁ b₂).trans hβ
  have hb₂β := (le_max_right b₁ b₂).trans hβ
  have hT := relaxation_time_pos n (hb₁.trans_le hb₁β)
  have hp := close μ (K * tBeta n β) (by positivity) (hlow β hb₁β R μ hμ)
  obtain ⟨h1, h2⟩ := hupp β hb₂β R μ hμ
  refine ⟨gap_from_poincare μ K _ hK hT hp, h1, h2.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) hT.le)

/-- The two Paper 1 model facts, for the same carriers as Main2. -/
private theorem model_graph (closable : ModelClosable.Stmt) (plane : PlaneGibbs.Stmt)
    (torus : Bg.TorusDisintegration.Stmt) {n R : ℕ} {a β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) {μ : Measure (Config (Site R R) n)}
    (hμ : IsModelLaw n a β R μ) :
    Bg.Spectrum.IsClosedGraph (gradGraph μ) ∧ Bg.IsGibbsLaw β μ ∧ (R = 0 ∨ 3 ≤ R) := by
  cases hμ with
  | torus R h3 _ => exact ⟨(closable.1 n hn β hβ).1 R R h3 h3,
      torus n (by omega) β R R, Or.inr h3⟩
  | plane μ h => exact ⟨closable.2 n hn β hβ μ h, plane n hn β hβ μ h, Or.inl rfl⟩

private theorem test_weaken {n R : ℕ} {μ : Measure (Config (Site R R) n)}
    [IsProbabilityMeasure μ] {β z c C c' C' : ℝ}
    {A B : Finset (Site R R)} {F G : RangeState μ}
    (hξ : 0 < rangeLength n β z) (hβ : 0 < β)
    (hc : c' ≤ c) (hC : C ≤ C') (h : RelaxTestPair μ β z c C A B F G) :
    RelaxTestPair μ β z c' C' A B F G := by
  obtain ⟨hA, hB, hF, hG, hFm, hGm, hFn, hGn, hd, hD, hE, hv⟩ := h
  refine ⟨hA, hB, hF, hG, hFm, hGm, hFn, hGn, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact (mul_le_mul_of_nonneg_right hc hξ.le).trans (hd x hx y hy)
  · intro x hx y hy
    exact (hD x hx y hy).trans (mul_le_mul_of_nonneg_right hC hξ.le)
  · exact hE.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hβ.le)
      (sq_nonneg _))
  · intro v hv₀ hv₁
    exact hc.trans (hv v hv₀ hv₁)

private theorem common_weaken {n : ℕ} {a β z c C c' C' : ℝ}
    {F G : LocalFun (Site 0 0) n} (hξ : 0 < rangeLength n β z) (hβ : 0 < β)
    (hc : c' ≤ c) (hC : C ≤ C') (h : RelaxCommonTestPair n a β z c C F G) :
    RelaxCommonTestPair n a β z c' C' F G := by
  obtain ⟨hF, hG, hd, hD, hh⟩ := h
  refine ⟨hF, hG, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact (mul_le_mul_of_nonneg_right hc hξ.le).trans (hd x hx y hy)
  · intro x hx y hy
    exact (hD x hx y hy).trans (mul_le_mul_of_nonneg_right hC hξ.le)
  · intro R _ hR hside μ hprob
    let : IsProbabilityMeasure (torusLaw β R R n) := hprob
    obtain ⟨hgeom, f, g, ht, hf, hg⟩ := hh R hR hside
    exact ⟨hgeom, f, g, test_weaken hξ hβ hc hC ht, hf, hg⟩

private theorem tests_on_law (pass : RelaxPlaneTests.Stmt) {n R : ℕ}
    {a β z c C : ℝ} (hn : 3 ≤ n) (ha : 0 < a) (hβ : 0 < β)
    (hz : 0 ≤ z) (hz' : z ≤ β) (hc : 0 < c) (hC : 0 < C)
    {μ : Measure (Config (Site R R) n)} [hprob : IsProbabilityMeasure μ]
    (hμ : IsModelLaw n a β R μ) {F G : LocalFun (Site 0 0) n}
    (hTest : RelaxCommonTestPair n a β z c C F G) :
    ∃ A B f g, RelaxTestPair μ β z c C A B f g := by
  cases hμ with
  | torus R h3 hR =>
    obtain ⟨_, f, g, hfg, _, _⟩ := @hTest.2.2.2.2 R _ h3 hR hprob
    exact ⟨_, _, f, g, hfg⟩
  | plane μ h =>
    obtain ⟨f, g, hfg⟩ := pass n hn a β z c C ha hβ hz hz' hc hC F G hTest μ h
    exact ⟨_, _, f, g, hfg⟩

/-- P2:L310–331, both upper estimates through the weighted heat route,
and the simultaneous lower tests including the inverse component. -/
theorem assembleRelaxRange
    (gapThm : TheoremGap.Stmt)
    (closable : ModelClosable.Stmt) (plane : PlaneGibbs.Stmt)
    (torus : Bg.TorusDisintegration.Stmt) (calculus : ModelHeatCalculus.Stmt.{0})
    (gapSupport : RelaxGapSupport.Stmt)
    (existsInv : RelaxInverseExists.Stmt)
    (scalar : RelaxScalarPairing.Stmt)
    (orbit : RelaxHeatOrbit.Stmt)
    (specEnergy : RelaxSpectralEnergy.Stmt)
    (dissipation : RangeDissipation.Stmt.{0})
    (offSupport : RelaxModelOffSupport.Stmt) (weight : RelaxHeatWeight.Stmt)
    (cross : RelaxHeatCross.Stmt)
    (component : RelaxHeatComponent.Stmt)
    (heatInv : RelaxHeatInverse.Stmt)
    (sep : RelaxRadiusSeparation.Stmt) (scale : RelaxRangeScale.Stmt)
    (empty : RelaxEmptySupport.Stmt)
    (small : RelaxSmallShiftTests.Stmt) (bonds : RelaxBondTests.Stmt)
    (pass : RelaxPlaneTests.Stmt) (mask : RelaxTestMask.Stmt) : TheoremRange.Stmt := by
  intro n hn a ha
  obtain ⟨dg, _, bg, hdg, _, hbg, hg⟩ := gapThm n hn a ha
  obtain ⟨K, hK, hoff⟩ := offSupport
  obtain ⟨cw, Cw, hcw, hCw, hw⟩ := weight K hK
  let d := min 1 dg
  have hd : 0 < d := lt_min (by norm_num) hdg
  have hd₁ : d ≤ 1 := min_le_left _ _
  obtain ⟨cu, Cu, hcu, hCu, hscale⟩ := scale d cw Cw hd hd₁ hcw hCw
  obtain ⟨C₀, cs, Cs, bs, hC₀, hcs, hCs, hbs, hs⟩ := small n hn a ha
  obtain ⟨cb, Cb, bb, hcb, hCb, hbb, hb⟩ := bonds n hn a ha C₀ hC₀
  let cl := min cs cb
  let Cl := max Cs Cb
  have hcl : 0 < cl := lt_min hcs hcb
  have hCl : 0 < Cl := hCs.trans_le (le_max_left _ _)
  let c := min cu (min cl (cl / √Cl))
  let C := max Cu Cl
  let b := max 1 (max bg (max bs bb))
  have hc : 0 < c := lt_min hcu (lt_min hcl (div_pos hcl (Real.sqrt_pos.2 hCl)))
  have hC : 0 < C := hCu.trans_le (le_max_left _ _)
  refine ⟨c, C, b, hc, hC, (by dsimp [b]; positivity), ?_⟩
  intro β hβ R μ _ hμ
  have hβs : 1 ≤ β ∧ bg ≤ β ∧ bs ≤ β ∧ bb ≤ β := by
    simpa only [b, max_le_iff] using hβ
  obtain ⟨hβ₁, hβg, hβsmall, hβbond⟩ := hβs
  have hβp : 0 < β := lt_of_lt_of_le zero_lt_one hβ₁
  have hT := relaxation_time_pos n hβp
  let g := d / tBeta n β
  have hg₀ : 0 < g := div_pos hd hT
  have hgGap : ENNReal.ofReal g ≤ gap μ := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hg β hβg R μ hμ).1
    exact div_le_div_of_nonneg_right (min_le_right 1 dg) hT.le
  obtain ⟨hgraph, hgibbs, hR⟩ := model_graph closable plane torus hn hβp hμ
  obtain ⟨P, hP, _, hHeat⟩ := calculus μ hgraph
  refine ⟨fun z hz _ F hF => existsInv (Site R R) n μ hgraph g hg₀ hgGap z hz F hF, ?_⟩
  intro z hz hzβ ξ
  let ell := relaxHeatLength β g z
  obtain ⟨_, hgβ, hξ, hzξ, hscalePair, hscaleComp⟩ := hscale n hn β z hβ₁ hz hzβ
  have hh : 0 < g + z := add_pos_of_pos_of_nonneg hg₀ hz
  have hell : 0 < ell := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · intro A B F G X hF hG hX s hsAB
    have hcp : c ≤ cu := min_le_left _ _
    have hCC : Cu ≤ C := le_max_left _ _
    have hexp : Real.exp (-(cu * s / ξ)) ≤ Real.exp (-(c * s / ξ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      gcongr
    by_cases hempty : A = ∅ ∨ B = ∅
    · obtain ⟨hzero, hzero'⟩ := empty μ hgraph A B F G X z hz hF hG hX hempty
      rw [hzero, norm_zero, hzero', norm_zero, mul_zero]
      constructor <;> positivity
    have hAn : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hempty (Or.inl h))
    have hBn : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hempty (Or.inr h))
    obtain ⟨hsep, hsepB⟩ := sep R A B hAn hBn s hsAB
    obtain ⟨U, hU⟩ := orbit (Site R R) n μ hgraph F.fst
    obtain ⟨V, hV⟩ := orbit (Site R R) n μ hgraph G.fst
    have weighted (A : Finset (Site R R)) (f : FunL2 μ) (U : ℝ → FormL2 μ)
        (hsupp : RangeSupported A f) (hcent : (∫ q, f q ∂μ) = 0)
        (hU : IsRelaxHeatOrbit f U) :
        (∫⁻ t in Set.Ioi (0 : ℝ), relaxWeightedEnergy (rangeRadius A) cw
          (g + z) ell z U t) ≤ ENNReal.ofReal (Cw * ‖f‖ ^ 2) := by
      obtain ⟨D, hD, hdi, hde⟩ := dissipation (Site R R) n μ f hgraph
      have heq : ∀ t : ℝ, 0 < t → U t = D t := by
        intro t ht
        have hh' := (gradGraph μ).sub_mem (hU.2 t ht) (hD t ht)
        have hh'' : WithLp.toLp 2 ((0 : FunL2 μ), U t - D t) ∈ gradGraph μ := by
          simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using hh'
        exact sub_eq_zero.mp (hgraph.single_valued _ hh'')
      have hE : (fun t => ‖U t‖ ^ 2) =ᵐ[volume.restrict (Set.Ioi 0)]
          (fun t => ‖D t‖ ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [heq t ht]
      have hDiss : IntegrableOn (fun t => ‖U t‖ ^ 2) (Set.Ioi 0) ∧
          (∫ t in Set.Ioi (0 : ℝ), ‖U t‖ ^ 2) ≤ ‖f‖ ^ 2 / 2 :=
        ⟨hdi.congr hE.symm, by rw [integral_congr_ae hE]; exact hde⟩
      have hsupport := gapSupport (Site R R) n μ P hP g hg₀ hgGap f hcent
      have henergy := specEnergy (Site R R) n μ P hP hHeat g z hg₀.le hz hh f U hsupport hU
      exact (hw (Site R R) n μ β g z hβp hg₀.le hgβ hz hh (rangeRadius A)
        f U hU (hoff n R hn hR β hβp μ hgibbs A f hsupp U hU) hDiss henergy).2
    have hWU := weighted A F.fst U hF.supported hF.centred hU
    have hWV := weighted B G.fst V hG.supported hG.centred hV
    obtain ⟨hi, hXi, hiPair, hPair⟩ := heatInv (Site R R) n μ hgraph g hg₀ hgGap z hz
      F G hF.mem hG.mem hF.centred U V hU hV X hX
    obtain ⟨_, hcross⟩ := cross (Site R R) n μ cw Cw (g + z) ell z hcw hCw hh hell hz
      (rangeRadius A) (rangeRadius B) F.fst G.fst U V hU hV hWU hWV
      s 0 le_rfl (Nat.cast_nonneg _) (fun x => by exact_mod_cast hsep x)
    have hpairBound : ‖⟪G.snd, X⟫_ℂ‖ ≤
        2 * Cw * Real.exp (-(cw * s / (2 * ell))) * (‖G.fst‖ * ‖F.fst‖) := by
      rw [hPair]
      have hnorm := norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (fun t => (Real.exp (-z * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ)
      apply hnorm.trans
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Real.exp_nonneg _)] 
      simp only [mul_zero, zero_div, sub_zero] at hcross
      exact hcross.trans (by ring_nf; rfl)
    have hpair' := hscalePair s (Nat.cast_nonneg _) (‖G.fst‖ * ‖F.fst‖)
      ‖⟪G.snd, X⟫_ℂ‖ (by positivity) (norm_nonneg _) hpairBound
    have hcomp := component (Site R R) n μ cw Cw (g + z) ell z hcw hCw hh hell hz
      (rangeRadius A) F.fst U hU hWU hi B s (Nat.cast_nonneg _)
      (fun x hx => by exact_mod_cast hsepB x hx)
    rw [← hXi] at hcomp
    have hcomp' := hscaleComp s (Nat.cast_nonneg _) ‖F.fst‖ ‖formRestrict B X‖
      (norm_nonneg _) (norm_nonneg _) hcomp
    constructor
    · calc
        _ ≤ Cu * Real.exp (-(cu * s / ξ)) * (‖G.fst‖ * ‖F.fst‖) := hpair'
        _ ≤ C * Real.exp (-(c * s / ξ)) * (‖G.fst‖ * ‖F.fst‖) := by gcongr
        _ = _ := by ring
    · exact hcomp'.trans (by gcongr)
  · have hCommon : ∃ F G : LocalFun (Site 0 0) n,
        RelaxCommonTestPair n a β z cl Cl F G := by
      by_cases hband : z ≤ β / C₀ ^ 2
      · obtain ⟨F, G, hfg⟩ := hs β z hβsmall hz hband
        exact ⟨F, G, common_weaken hξ hβp (min_le_left _ _) (le_max_left _ _) hfg⟩
      · obtain ⟨F, G, _, _, hfg⟩ := hb β hβbond
        exact ⟨F, G, common_weaken hξ hβp (min_le_right _ _) (le_max_right _ _)
          (hfg z (le_of_not_ge hband) hzβ)⟩
    obtain ⟨F₀, G₀, hfg⟩ := hCommon
    obtain ⟨A, B, F, G, ht⟩ := tests_on_law pass hn ha hβp hz hzβ hcl hCl hμ hfg
    obtain ⟨hA, hB, hF, hG, hFm, hGm, hFn, hGn, hdsep, hdiam, hE, hv⟩ := ht
    have hccl : c ≤ cl := (min_le_right _ _).trans (min_le_left _ _)
    have hccomp : c ≤ cl / √Cl := (min_le_right _ _).trans (min_le_right _ _)
    have hCCl : Cl ≤ C := le_max_right _ _
    refine ⟨A, B, F, G, hA, hB, hF, hG, hFn, hGn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact (mul_le_mul_of_nonneg_right hccl hξ.le).trans (hdsep x hx y hy)
    · intro x hx y hy
      exact (hdiam x hx y hy).trans (mul_le_mul_of_nonneg_right hCCl hξ.le)
    · exact hE.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCCl hβp.le)
        (sq_nonneg _))
    · intro v hv₀ hv₁ X hX
      rw [(scalar (Site R R) n μ hgraph g hg₀ hgGap v hv₀ F G hFm hGm).2 X hX]
      exact hccl.trans (hv v hv₀ hv₁)
    · intro X hX
      have hpair := hv z hz (le_min hzβ hzξ)
      rw [← (scalar (Site R R) n μ hgraph g hg₀ hgGap z hz F G hFm hGm).2 X hX,
        mask μ B G hG X] at hpair
      have hcs' := hpair.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      have hGbound : ‖G.snd‖ ≤ √Cl * (√β / ξ) := by
        have hGsq : ‖G.snd‖ ^ 2 ≤ Cl * β / ξ ^ 2 :=
          (le_add_of_nonneg_left (sq_nonneg ‖F.snd‖)).trans hE
        calc
          ‖G.snd‖ = √(‖G.snd‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √(Cl * β / ξ ^ 2) := Real.sqrt_le_sqrt hGsq
          _ = _ := by rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCl.le,
                       Real.sqrt_sq hξ.le, mul_div_assoc]
      apply hccomp.trans
      apply (div_le_iff₀ (Real.sqrt_pos.2 hCl)).mpr
      calc
        cl ≤ ‖G.snd‖ * ‖formRestrict B X‖ := hcs'
        _ ≤ (√Cl * (√β / ξ)) * ‖formRestrict B X‖ :=
          mul_le_mul_of_nonneg_right hGbound (norm_nonneg _)
        _ = _ := by ring

/-- P2:L6615–6631. Use the fixed-K estimate of Theorem F at K=1. -/
theorem assembleRelaxTime (gapThm : TheoremGap.Stmt) (point : TheoremF.Stmt)
    (decay : RelaxHarmonicDecay.Stmt) (integral : RelaxTimeIntegral.Stmt) :
    TheoremTime.Stmt := by
  intro n hn a ha l hl
  obtain ⟨d, _, bg, hd, _, hbg, hg⟩ := gapThm n hn a ha
  obtain ⟨_, _, bf, _, _, _, hf⟩ := (point n hn a ha l hl).2
  -- The first positivity witness from Theorem F is for its spatial bound.
  obtain ⟨c₀, C₀, hc₀, htime⟩ := hf 1 zero_lt_one
  let M := max 1 C₀
  let c := min d c₀
  let C := max (M * Real.exp d) (M * (1 + d⁻¹))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : 0 < c := lt_min hd hc₀
  have hC : 0 < C := (mul_pos hM (Real.exp_pos _)).trans_le (le_max_left _ _)
  refine ⟨c, C, max bg bf, hc, hC, hbg.trans_le (le_max_left _ _), ?_⟩
  intro β hβ R μ _ hμ
  have hbG := (le_max_left bg bf).trans hβ
  have hbF := (le_max_right bg bf).trans hβ
  have hβp := hbg.trans_le hbG
  have hT := relaxation_time_pos n hβp
  have hpow : 0 < β ^ (-harmonicExponent n l) := Real.rpow_pos_of_pos hβp _
  obtain ⟨_, hlower, hupper⟩ := htime β hbF R μ hμ
  obtain ⟨hcont, hnonneg, hanti, hdecay⟩ := decay n l hn hl a β ha hβp R μ hμ
    (d / tBeta n β) (div_pos hd hT) (hg β hbG R μ hμ).1
  have hu : (∫ t in (0 : ℝ)..tBeta n β, corrHarmonic μ l t (0 : Site R R) 0) ≤
      M * (tBeta n β * β ^ (-harmonicExponent n l)) := by
    refine (by simpa only [one_mul] using hupper : _ ≤ _).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨htail, hint, hlo, hup⟩ := integral d (tBeta n β) (β ^ (-harmonicExponent n l))
    c₀ M hd hT hpow hc₀ hM _ hcont hnonneg hanti hdecay
    (by simpa only [one_mul] using hlower) hu
  have hcd : c ≤ d := min_le_left _ _
  have hcc : c ≤ c₀ := min_le_right _ _
  refine ⟨?_, hint, (mul_le_mul_of_nonneg_right hcc (by positivity)).trans hlo,
    hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  intro t ht
  obtain ⟨h0, h1⟩ := htail t ht
  have hexp : Real.exp (-(d * t / tBeta n β)) ≤
      Real.exp (-(c * t / tBeta n β)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    gcongr
    exact hT.le.trans ht
  exact ⟨h0, h1.trans (by gcongr; exact le_max_left _ _)⟩

end SigmaModel
