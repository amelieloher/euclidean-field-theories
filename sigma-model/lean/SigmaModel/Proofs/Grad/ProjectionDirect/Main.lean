module

public import SigmaModel.Proofs.Grad.ProjectionDirect.Fiber
public import SigmaModel.Proofs.Grad.ProjectionDirect.Moments
public import SigmaModel.Proofs.Grad.ProjectionDirect.Integrable
public import SigmaModel.Proofs.Grad.HistoryBlock.Main
public import SigmaModel.Proofs.Grad.HistoryCoupling.Closed
public import SigmaModel.Proofs.Hist.BirthScore.Proof

/-!
# GradProjectionDirect
P2:L3553–3579, the integration of the dual gradient of the projected test.
The history block estimate and the history coupling are the proved statements
`GradHistoryBlock` and `GradHistoryCoupling`. `GradProjectedRegularity` is not used:
only integrability of the removal forms under the coarse law is needed.

The Young step multiplies the leading constant `A` by `1 + ε`, while the statement
is uniform in `A`. The energy of the regular velocity is uniformly bounded, so `A`
is first replaced by the minimum of `A` and that bound.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory ProbabilityTheory Set Compact Stiff Hist Grad
open scoped ENNReal

/-- P2:L3553–3579. -/
theorem proof : GradProjectionDirect.Stmt := by
  intro d L hd hL C α c₀ cPath u₀ a B c Kvel aW BW hC hα hc₀ hcPath hu₀ hu₀α ha hB hc hK
    haW hBW P sStar
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, Hblock⟩ :=
    GradHistoryBlock.proof (d+1) (by omega) C α c₀ cPath u₀ hC hα hc₀ hcPath hu₀ hu₀α P sStar
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, -, Hcouple⟩ := GradHistoryCoupling.proof d L hd hL C α c₀
    cPath a B c aW BW Kvel hC hα hc₀ hcPath ha hB hc haW hBW hK P sStar
  obtain ⟨B₃, c₃, b₃, -, -, -, Hbirth⟩ :=
    HistoryBirthScore.proof (d+1) (by omega) α hα C P c₀ cPath sStar hC hc₀ hcPath
  have hK0 : 0 ≤ Kvel := zero_le_one.trans hK
  set CM := metricBound BW Kvel with hCM
  set CH := max (kernelBound a L) 0 with hCH
  set Ku := velocityBound a B L with hKu
  set C₀ := 2 * CM * B ^ 2 * CH with hC₀
  have hCM0 : 0 ≤ CM := metricBound_nonneg hBW.le hK0
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hKu0 : 0 < Ku := velocityBound_pos a B L
  have hC₀0 : 0 ≤ C₀ := by positivity
  set C' := C₀ + 4 * B₂ + 8 * B₁ * Ku with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨C', min (c₁/2) c₂, max b₁ (max b₂ b₃), hC'0, lt_min (half_pos hc₁) hc₂,
    hb₁.trans (le_max_left _ _), ?_⟩
  intro g _ D h θ alloc hgL hb0 hin W W' A hA hWrow hW'co hWco hlift f hf hfs hcost
  dsimp only
  have F := historyFacts hd hin
  have := F.finite
  obtain ⟨hVc, hκm, hqc, hom0, hmarg⟩ := observation_laws hd hin
  obtain ⟨hg, -, -, -, hDb, -, -, -, hprop, hsm, hinc, -, hstep, -⟩ := id hin
  have hchart : h.chart = {r | r.1 ∈ chart D.tests.τ} := hstep.2.2.2.1
  have : NeZero g.coarse := g.coarse_pos
  have hb1 : b₁ ≤ h.b := hDb ▸ (le_max_left _ _).trans hb0
  have hb2 : b₂ ≤ D.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb0)
  have hb3 : b₃ ≤ h.b := hDb ▸ (le_max_right _ _).trans ((le_max_right _ _).trans hb0)
  have hbpos : 0 ≤ D.b := hDb ▸ zero_le_one.trans (hb₁.trans hb1)
  have hWabs : ∀ x, ∑ y, |W x y| ≤ BW := by
    refine fun x => le_trans (Finset.sum_le_sum fun y _ => ?_) (hWrow x)
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg haW.le (by positivity)))
  -- the history inputs
  set κ := Real.sqrt (B₁ * Real.exp (-c₁ * h.b)) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr (mul_pos hB₁ (Real.exp_pos _))
  have hκ2 : κ ^ 2 = B₁ * Real.exp (-c₁ * h.b) :=
    Real.sq_sqrt (mul_nonneg hB₁.le (Real.exp_pos _).le)
  have hblock : BlockData h f u₀ κ := by
    intro r hr
    have hfs' : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f)
        (ambientChart (Prod.fst '' h.chart)) := by
      refine hfs.mono fun v hv => ⟨hv.choose, ?_⟩
      obtain ⟨s, hs, he⟩ := hv.choose_spec
      rw [hchart] at hs
      exact he ▸ hs
    obtain ⟨k1, k2, -, k4, -⟩ := Hblock g.coarse hg.1 g.X g.Y g.TestLabel h hb1 hprop hsm hinc
      f hf hfs' r hr
    refine ⟨k1, k2, fun u hu => ⟨(k4 u hu).1, fun o ho => ?_⟩⟩
    rw [hκ2]
    exact (k4 u hu).2 o ho
  have hsc : ∀ r ∈ h.chart, ∀ z v, MemLp (h.score ∅ r z v) 2 (h.π ∅ r) := by
    intro r hr z v
    refine score_memLp h r (fun z v hv => ?_) z v
    have k := Hbirth g.coarse hg.1 g.X g.Y g.TestLabel h hb3 hprop hsm hinc ∅
      MeasurableSet.empty r hr z v hv 0 le_rfl (by positivity)
    exact ⟨k.1, k.2.1⟩
  -- measurable versions of the dual norm
  obtain ⟨Hr, hHr, hHrv⟩ := exists_measurable_dual Kvel W (chart D.tests.τ) hWco
    (fun q => (f q).re)
  obtain ⟨Hi, hHi, hHiv⟩ := exists_measurable_dual Kvel W (chart D.tests.τ) hWco
    (fun q => (f q).im)
  set μ := compactLaw D.tests (D.b*θ) (D.output θ) with hμ
  set μ₀ := compactLaw D.tests D.b D.incoming.U with hμ₀
  set rev := g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) with hrev
  have huX : Measurable (fun y : State g.X g.Y (d+1) × h.Collection =>
      (Collection.undo y.2 y.1).1) :=
    (HistorySiteOmission.measurable_collection_undo hprop.normalized).fst
  have hΨ : Measurable (fun q => Hr q + Hi q) := hHr.add hHi
  set dV : Config g.Y (d+1) → ℝ≥0∞ := fun V =>
    ∫⁻ y, (Hr (Collection.undo y.2 y.1).1 + Hi (Collection.undo y.2 y.1).1) ∂rev V with hdV
  have hdm : AEMeasurable dV μ :=
    (Measure.measurable_lintegral (hΨ.comp huX)).comp_aemeasurable hκm
  set I₀ := ∫ q, complexDualSq Kvel W f q ∂μ₀ with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun q =>
    add_nonneg (gradDual_nonneg _ _ _) (gradDual_nonneg _ _ _)
  have hdint : ∫⁻ V, dV V ∂μ = ENNReal.ofReal I₀ := by
    refine (hmarg _ hΨ).trans ?_
    rw [hI₀, ofReal_integral_eq_lintegral_ofReal hcost.1 (.of_forall fun q =>
      add_nonneg (gradDual_nonneg _ _ _) (gradDual_nonneg _ _ _))]
    refine lintegral_congr_ae (hqc.mono fun q hq => ?_)
    change Hr q + Hi q = ENNReal.ofReal (complexDualSq Kvel W f q)
    unfold complexDualSq
    rw [ENNReal.ofReal_add (gradDual_nonneg _ _ _) (gradDual_nonneg _ _ _), hHrv q hq, hHiv q hq]
  have hdae : ∀ᵐ V ∂μ, dV V < ∞ :=
    ae_lt_top' hdm (hdint ▸ ENNReal.ofReal_ne_top)
  have hcm : MeasurableSet (chart D.tests.τ : Set (Config g.X (d+1))) :=
    (CompactLocalCentres.isOpen_chart _).measurableSet
  have hXc : ∀ᵐ V ∂μ, ∀ᵐ y ∂rev V, (Collection.undo y.2 y.1).1 ∈ chart D.tests.τ := by
    set I : Config g.X (d+1) → ℝ≥0∞ := (chart D.tests.τ)ᶜ.indicator 1 with hI
    have hIm : Measurable I := measurable_one.indicator hcm.compl
    have h1 : (∫⁻ V, ∫⁻ y, I (Collection.undo y.2 y.1).1 ∂rev V ∂μ) = 0 := by
      refine (hmarg I hIm).trans ?_
      refine (lintegral_congr_ae (hqc.mono fun q hq => ?_)).trans lintegral_zero
      exact indicator_of_notMem (notMem_compl_iff.mpr hq) _
    have hm : AEMeasurable (fun V => ∫⁻ y, I (Collection.undo y.2 y.1).1 ∂rev V) μ :=
      (Measure.measurable_lintegral (hIm.comp huX)).comp_aemeasurable hκm
    filter_upwards [(lintegral_eq_zero_iff' hm).1 h1] with V hV
    filter_upwards [(lintegral_eq_zero_iff (hIm.comp huX)).1 hV] with y hy
    by_contra hn
    rw [Pi.zero_apply, Function.comp_apply, hI, indicator_of_mem (mem_compl hn)] at hy
    exact one_ne_zero hy
  -- the removal forms
  set Rm : g.Y → Config g.Y (d+1) → ℝ := fun o V => residualRemoval D h u₀ (some o) f V
    with hRm
  have hRm0 (o : Option g.Y) (V : Config g.Y (d+1)) : 0 ≤ residualRemoval D h u₀ o f V :=
    integral_nonneg fun q => gradHistoryRemoval_nonneg h u₀ o f (q, V)
  have hRint (o : g.Y) : Integrable (Rm o) μ :=
    integrable_residual_removal hd hin u₀ hu₀.le f hf hfs o
  have hsumint : Integrable (fun V => ∑ o, Rm o V) μ :=
    integrable_finsetSum _ fun o _ => hRint o
  have hR : ∫ V, ∑ o, Rm o V ∂μ ≤
      removalCost D.tests (D.b*θ) (D.output θ) (fun o => residualRemoval D h u₀ o f) := by
    unfold removalCost
    rw [integral_finsetSum _ fun o _ => hRint o]
    refine le_add_of_nonneg_of_le (integral_nonneg (hRm0 none))
      (Finset.sum_le_sum fun o _ => le_csSup (Set.finite_range _).bddAbove ⟨∅, ?_⟩)
    simp only [hom0]
    rfl
  -- the bound at one endpoint
  set e' := Real.exp (-(min (c₁/2) c₂) * D.b) with he'
  have hpt : ∀ᵐ V ∂μ, complexDualSq Kvel W' (projectedTest D h f) V ≤
      (A + C' * e') * (dV V).toReal + C' * e' * ∑ o, Rm o V := by
    filter_upwards [hVc, hdae, hXc] with V hV hdV' hXV
    set ε := Real.exp (-c₁ * h.b / 2) with hε
    set e₂ := Real.exp (-c₂ * D.b) with he₂
    have hε0 : 0 < ε := Real.exp_pos _
    have hε1 : ε ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have := mul_nonneg hc₁.le (hDb ▸ hbpos)
      linarith
    have hεe : ε ≤ e' := by
      refine Real.exp_le_exp.mpr ?_
      rw [← hDb]
      have := mul_le_mul_of_nonneg_right (min_le_left (c₁/2) c₂) hbpos
      linarith
    have he₂e : e₂ ≤ e' := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right (min_le_right (c₁/2) c₂) hbpos
      linarith
    set mb := min A C₀ + 2 * B₂ * e₂ with hmb
    have hmb0 : 0 ≤ mb := add_nonneg (le_min hA hC₀0)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
    set dr := (∫⁻ y, Hr (Collection.undo y.2 y.1).1 ∂rev V).toReal with hdr
    set di := (∫⁻ y, Hi (Collection.undo y.2 y.1).1 ∂rev V).toReal with hdi
    have hfr : (∫⁻ y, Hr (Collection.undo y.2 y.1).1 ∂rev V) ≠ ∞ :=
      ne_top_of_le_ne_top hdV'.ne (lintegral_mono fun y => le_self_add)
    have hfi : (∫⁻ y, Hi (Collection.undo y.2 y.1).1 ∂rev V) ≠ ∞ :=
      ne_top_of_le_ne_top hdV'.ne (lintegral_mono fun y => le_add_self)
    have hsum : (dV V).toReal = dr + di := by
      have h1 : dV V = (∫⁻ y, Hr (Collection.undo y.2 y.1).1 ∂rev V) +
          ∫⁻ y, Hi (Collection.undo y.2 y.1).1 ∂rev V := lintegral_add_left (hHr.comp huX) _
      rw [h1, ENNReal.toReal_add hfr hfi]
    set R := ∑ o, Rm o V with hRdef
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun o _ => hRm0 (some o) V
    have key : ∀ w, Tangent V w → metric Kvel W' V w ≤ 1 →
        (derivative (fun q => (projectedTest D h f q).re) V w) ^ 2 ≤
          (1 + ε) * (mb * dr) + (1 + 1/ε) * (κ ^ 2 * (Ku * 2 * R)) ∧
        (derivative (fun q => (projectedTest D h f q).im) V w) ^ 2 ≤
          (1 + ε) * (mb * di) + (1 + 1/ε) * (κ ^ 2 * (Ku * 2 * R)) := by
      intro w hw hm1
      have hw2 : countSq w ≤ 2 := by
        have := hW'co V hV w hw
        linarith
      have hw0 := countSq_nonneg w
      obtain ⟨E, hE, u, hu, hresp, ν, hν, hInt, hle⟩ := hlift V hV w hw
      obtain ⟨-, hXm, hYm, htan, -, hMi, hMle⟩ :=
        Hcouple g D h θ alloc hgL hb2 hin W hWrow V hV w hw E hE u hu hresp ν hν
      have := hν.1
      have hreg := lift_energy_le hg ha hK0 hBW.le W hWabs hν hInt
      rw [hgL] at hreg
      have hm := hMle.trans (add_le_add (b := mb - 2 * B₂ * e₂) (d := 2 * B₂ * e₂)
        (by
          rw [hmb, add_sub_cancel_right]
          refine le_min (hle.trans (mul_le_of_le_one_right hA hm1)) (hreg.trans ?_)
          have h1 := mul_le_mul_of_nonneg_left hw2
            (mul_nonneg hCM0 (mul_nonneg (sq_nonneg B) hCH0))
          rw [← hCM, ← hCH, hC₀]
          linear_combination h1)
        (by
          have h1 := mul_le_mul_of_nonneg_left hw2
            (mul_nonneg hB₂.le (Real.exp_pos (-c₂ * D.b)).le)
          rw [← he₂] at h1 ⊢
          linear_combination h1))
      rw [sub_add_cancel] at hm
      obtain ⟨hcui, hcu⟩ := velocity_moment hg ha hB.le hc.le hbpos hν
      rw [hgL, ← hKu] at hcu
      exact direction_at hd hin hWco hf hfs hu₀.le hκ0 hblock hsc hV hw hXV ν hν.2.2.1
        hν.2.2.2.1 (fun F hF => hν.2.2.2.2.2 F hF) hXm hYm htan hMi hm Hr Hi hHr hHi hHrv
        hHiv hfr hfi hε0 hcui (hcu.trans (mul_le_mul_of_nonneg_left hw2 hKu0.le))
    have hre := dualSq_le Kvel W' V
      (derivative (fun q => (projectedTest D h f q).re) V).toLinearMap _
      fun w hw hm1 => (key w hw hm1).1
    have him := dualSq_le Kvel W' V
      (derivative (fun q => (projectedTest D h f q).im) V).toLinearMap _
      fun w hw hm1 => (key w hw hm1).2
    have hs : (1 + 1/ε) * κ ^ 2 ≤ 2 * B₁ * ε := by
      have h2 : κ ^ 2 = B₁ * ε ^ 2 := by
        rw [hκ2, hε, sq (Real.exp _), ← Real.exp_add, add_halves]
      have h3 : (1 + 1/ε) * κ ^ 2 = B₁ * (ε * ε + ε) := by
        rw [h2]
        field_simp
      rw [h3]
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hε0.le hε1) hB₁.le
      linear_combination this
    have hlead : (1 + ε) * mb ≤ A + C' * e' := by
      have h1 : ε * min A C₀ ≤ e' * C₀ :=
        mul_le_mul hεe (min_le_right _ _) (le_min hA hC₀0) (Real.exp_pos _).le
      have h2 : ε * e₂ ≤ e' := (mul_le_of_le_one_left (Real.exp_pos _).le hε1).trans he₂e
      have h3 := min_le_left A C₀
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hB₂.le)
      have h5 := mul_le_mul_of_nonneg_left he₂e (mul_nonneg zero_le_two hB₂.le)
      have h6 : 0 ≤ 8 * B₁ * Ku * e' := mul_nonneg (by positivity) (Real.exp_pos _).le
      rw [hmb, hC']
      linear_combination h1 + h3 + h4 + h5 + h6
    have hrest : 2 * ((1 + 1/ε) * (κ ^ 2 * (Ku * 2 * R))) ≤ C' * e' * R := by
      have h1 := mul_le_mul_of_nonneg_right hs (mul_nonneg (mul_nonneg hKu0.le zero_le_two) hR0)
      have h2 : 8 * B₁ * Ku * ε ≤ C' * e' :=
        mul_le_mul (le_add_of_nonneg_left (by positivity)) hεe hε0.le hC'0.le
      have h3 := mul_le_mul_of_nonneg_right h2 hR0
      linear_combination 2 * h1 + h3
    have hD : 0 ≤ dr + di := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h7 := mul_le_mul_of_nonneg_right hlead hD
    unfold complexDualSq
    rw [hsum]
    linear_combination hre + him + h7 + hrest
  -- integration
  have hdi : Integrable (fun V => (dV V).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hdm (hdint ▸ ENNReal.ofReal_ne_top)
  have hdval : ∫ V, (dV V).toReal ∂μ = I₀ := by
    rw [integral_toReal hdm hdae, hdint, ENNReal.toReal_ofReal hI₀0]
  have hP : I₀ ≤ gradientCost D.tests D.b Kvel D.incoming.U W f := by
    unfold gradientCost omittedGradient
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => Real.sSup_nonneg ?_)
    rintro z ⟨D', -, rfl⟩
    exact integral_nonneg fun q => gradSiteSq_nonneg f q x
  have hC'e : 0 ≤ C' * e' := mul_nonneg hC'0.le (Real.exp_pos _).le
  refine (integral_mono_of_nonneg (.of_forall fun V =>
    add_nonneg (gradDual_nonneg _ _ _) (gradDual_nonneg _ _ _))
    ((hdi.const_mul (A + C' * e')).add (hsumint.const_mul (C' * e'))) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hdi.const_mul _) (hsumint.const_mul _), integral_const_mul,
    integral_const_mul, hdval]
  exact add_le_add (mul_le_mul_of_nonneg_left hP (add_nonneg hA hC'e))
    (mul_le_mul_of_nonneg_left hR hC'e)

end SigmaModel.GradProjectionDirect
