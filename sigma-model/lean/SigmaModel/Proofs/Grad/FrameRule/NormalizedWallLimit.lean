module

public import SigmaModel.Proofs.Grad.FrameRule.Mass
public import SigmaModel.Proofs.Grad.FrameRule.CapChange

/-!
# GradNormalizedWallLimit (P2:L2465-2497, P2:L2516-2517, P2:L3188)

The normalized laws with smooth walls converge, with the first jet in the coarse field, to the
compact residual law.

The proof does not use `ConditionalWallLimit.Stmt`, whose support condition is global in the coarse
field while the hypotheses here concern one field. It writes the law in the ambient coarse field
(`Coordinates`), shows that the block means stay away from zero (`BlockMean`), dominates the
integrands and their derivatives (`Limit`, `Mass`) and identifies the hard wall integral by the
change to tangent coordinates (`CapChange`).
-/

public section

open MeasureTheory Set Filter Metric SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped Topology ENNReal

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} {Ft : Config g.X (d+1) → ℝ}

theorem normalizedExtension_ne {X : Type*} {n : ℕ} {E : Type*} [Zero E] (U : Config X n → E)
    {v : X → Amb n} (h : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U (fun x => unitSpin (v x) (h x)) := by
  rw [normalizedExtension, dite_eq_left h]

theorem coe_unitSpin_of_norm {n : ℕ} {v : Amb n} (h0 : v ≠ 0) (h : ‖v‖ = 1) :
    (unitSpin v h0 : Amb n) = v := by
  change hat v = v
  rw [hat, h, inv_one, one_smul]

/-- The coarse spins of an ambient field. -/
@[expose] def spinsA (u : g.Y → Amb (d+1)) (hu : ∀ Y, u Y ≠ 0) : Config g.Y (d+1) :=
  fun Y => unitSpin (u Y) (hu Y)

theorem spinsA_coarseA (h : ∀ Y, coarseA V Y ≠ 0) : spinsA (coarseA V) h = V := by
  funext Y
  exact Subtype.ext (hat_coarseA Y)

/-! ## The potential in the ambient coarse field -/

section Spins

variable {u : g.Y → Amb (d+1)} (hne : ∀ Y, u Y ≠ 0)

theorem pred_spinsA (x : g.X) : D.pred (spinsA u hne) x = baseA D u x := rfl

theorem localFrame_spinsA (E : Frame d g.X) (hE : ∀ x, E x = e x) (x : g.X) :
    D.localFrame V E (spinsA u hne) x = frameA D V e u x := by
  funext a
  rw [ConditionalData.localFrame, transport_frameA, hE]
  rfl

theorem centres_spinsA (x : g.X) :
    (D.centres (spinsA u hne) x : Amb (d+1)) = centA D u x := by
  rw [centA, normalizedExtension_ne _ hne]
  rfl

theorem q_spinsA (E : Frame d g.X) (hE : ∀ x, E x = e x) (z : EuclidCoords g.X d) :
    D.q (spinsA u hne) (D.localFrame V E (spinsA u hne)) z = qA D V e u (cutA D z) := by
  funext x
  rw [ConditionalData.q, pred_spinsA, localFrame_spinsA hne E hE]
  rfl

theorem centreCoord_spinsA (E : Frame d g.X) (hE : ∀ x, E x = e x) (x : g.X) :
    D.centreCoord (spinsA u hne) (D.localFrame V E (spinsA u hne)) x = coordA D V e u x := by
  ext k
  rw [coordA_apply, ConditionalData.centreCoord, localFrame_spinsA hne E hE, centres_spinsA]
  simp only [PiLp.toLp_single]

theorem WM_expand (E : Frame d g.X) (hE : ∀ x, E x = e x) (m : ℕ) (z : EuclidCoords g.X d)
    (hq : ∀ x, ‖qA D V e u (cutA D z) x‖ = 1) :
    D.WM (spinsA u hne) (D.localFrame V E (spinsA u hne)) m z =
      normalizedExtension D.incoming.U (qA D V e u (cutA D z)) +
        wzA D u (qA D V e u (cutA D z)) + quadA D V e u (euclidSite z) -
        quadA D V e u (cutA D z) +
        (∑ x, Real.log (1 - ‖cutA D z x‖^2)) / (2 * D.b) +
        (-Real.log (nZ D u (qA D V e u (cutA D z))) / D.b +
          ∑ x, (penExtension D.tests D.penCut (sA D V e u z x) +
            wallApprox D.tests D.wallCut m (sA D V e u z x) / D.b)) := by
  set q := qA D V e u (cutA D z) with hqd
  have hq0 : ∀ x, q x ≠ 0 := fun x h => by
    have := hq x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hqe : D.q (spinsA u hne) (D.localFrame V E (spinsA u hne)) z = q :=
    q_spinsA hne E hE z
  have hfr : D.localFrame V E (spinsA u hne) = fun x => ⇑(frameA D V e u x) :=
    funext fun x => localFrame_spinsA hne E hE x
  have hW : normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q (spinsA u hne)) q =
      normalizedExtension D.incoming.U q + wzA D u q := by
    rw [normalizedExtension_ne _ hq0, normalizedExtension_ne _ hq0]
    congr 1
    have hm : ∀ Y, g.mean D.φ (fun x => unitSpin (q x) (hq0 x)) Y = meanA D q Y := by
      intro Y
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coe_unitSpin_of_norm (hq0 x) (hq x)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Grid.noiseChord, hm]
    rfl
  have hZ : normalizedExtension (fun q => D.Z (q, spinsA u hne)) q = nZ D u q := by
    have hall : ∀ i, Sum.elim q u i ≠ 0 := by
      rintro (x | Y)
      · exact hq0 x
      · exact hne Y
    rw [normalizedExtension_ne _ hq0, nZ, normalizedExtension_ne _ hall]
    rfl
  have hs : ∀ x, radialChord D.radial (euclidSite z x)
      (D.centreCoord (spinsA u hne) (D.localFrame V E (spinsA u hne)) x) = sA D V e u z x := by
    intro x
    rw [centreCoord_spinsA hne E hE]
    rfl
  simp only [ConditionalData.WM, Pi.add_apply, ConditionalData.W, ConditionalData.J, hqe, hs]
  rw [hW, hZ, hfr]
  rfl

end Spins

/-- The Boltzmann weight with a test is the dominated integrand. -/
theorem weight_eq (F : Facts D V e) (E : Frame d g.X) (hE : ∀ x, E x = e x)
    {u : g.Y → Amb (d+1)} (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) (hne : ∀ Y, u Y ≠ 0)
    (m : ℕ) (z : EuclidCoords g.X d) :
    Real.exp (-D.b * D.WM (spinsA u hne) (D.localFrame V E (spinsA u hne)) m z) *
      normalizedExtension Ft (qA D V e u (cutA D z)) = gA D V e Ft m u z := by
  have hp := hg _ (cutA_mem F.tau_pos z)
  have hq : ∀ x, ‖qA D V e u (cutA D z) x‖ = 1 := fun x =>
    norm_qA F.frame F.tangent hp.good (hp.small x).le
  have hq0 : ∀ x, qA D V e u (cutA D z) x ≠ 0 := fun x => hp.chart.1 x
  have hall : ∀ i, Sum.elim (qA D V e u (cutA D z)) u i ≠ 0 := by
    rintro (x | Y)
    · exact hq0 x
    · exact hne Y
  have hZ : 0 < nZ D u (qA D V e u (cutA D z)) := by
    rw [nZ, normalizedExtension_ne _ hall]
    refine F.posZ _ ⟨hp.chart.2, ?_⟩
    have h4 : (fun Y => unitSpin (u Y) (hne Y)) ∈ chart (4 * D.tests.τ) := fun b =>
      (hp.good.chart.2 b).trans_le (by linarith [F.tau_pos])
    exact h4
  have hb : D.b ≠ 0 := F.b_pos.ne'
  have hsum : ∑ x, (penExtension D.tests D.penCut (sA D V e u z x) +
        wallApprox D.tests D.wallCut m (sA D V e u z x) / D.b) =
      -(∑ x, (-(D.b * penExtension D.tests D.penCut (sA D V e u z x)) -
        wallApprox D.tests D.wallCut m (sA D V e u z x))) / D.b := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
    ring
  have hexp : -D.b * D.WM (spinsA u hne) (D.localFrame V E (spinsA u hne)) m z =
      (-D.b * (normalizedExtension D.incoming.U (qA D V e u (cutA D z)) +
          wzA D u (qA D V e u (cutA D z))) + D.b * quadA D V e u (cutA D z) -
        (∑ x, Real.log (1 - ‖cutA D z x‖^2)) / 2) +
      Real.log (nZ D u (qA D V e u (cutA D z))) +
      -(D.b * quadA D V e u (euclidSite z)) +
      ∑ x, (-(D.b * penExtension D.tests D.penCut (sA D V e u z x)) -
        wallApprox D.tests D.wallCut m (sA D V e u z x)) := by
    rw [WM_expand hne E hE m z hq, hsum]
    field_simp
    ring
  have hprod : Real.exp (∑ x, (-(D.b * penExtension D.tests D.penCut (sA D V e u z x)) -
        wallApprox D.tests D.wallCut m (sA D V e u z x))) =
      ∏ x, siteFactor D.tests D.penCut D.wallCut D.b m (sA D V e u z x) := Real.exp_sum _ _
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hZ, hprod, gA, ampA, baseB]
  ring

private theorem one_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ)))
      (ambientChart univ) :=
  contDiffOn_const.congr fun _ hv => normalizedExtension_ne _ hv.1

/-- The expectation under the smooth wall law is a quotient of the dominated integrals. -/
theorem integral_law (F : Facts D V e) (E : Frame d g.X) (hE : ∀ x, E x = e x)
    {u : g.Y → Amb (d+1)} (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) (hne : ∀ Y, u Y ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ z, normalizedExtension Ft
        (D.q (spinsA u hne) (D.localFrame V E (spinsA u hne)) z)
        ∂euclidLaw D.b (D.family V E (some m) (spinsA u hne)) =
      massA D V e Ft m u / massA D V e (fun _ => 1) m u := by
  set W := D.WM (spinsA u hne) (D.localFrame V E (spinsA u hne)) m with hW
  have hfam : D.family V E (some m) (spinsA u hne) = W := rfl
  have hw : (fun z => Real.exp (-D.b * W z)) = fun z => gA D V e (fun _ => 1) m u z := by
    funext z
    have h := weight_eq (Ft := fun _ => 1) F E hE hg hne m z
    have h1 : normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ))
        (qA D V e u (cutA D z)) = 1 :=
      normalizedExtension_ne _ fun x => (hg _ (cutA_mem F.tau_pos z)).chart.1 x
    rw [h1, mul_one] at h
    exact h
  have hmeas : Measurable fun z => ENNReal.ofReal (Real.exp (-D.b * W z)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [hw]
    exact (continuous_gA F one_smooth hg hm).measurable
  have hZ : euclidPartition D.b W = massA D V e (fun _ => 1) m u := by
    rw [euclidPartition, hw]
    rfl
  have hnum : ∫ z, (ENNReal.ofReal (Real.exp (-D.b * W z))).toReal •
      normalizedExtension Ft (D.q (spinsA u hne) (D.localFrame V E (spinsA u hne)) z) =
      massA D V e Ft m u := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, q_spinsA hne E hE, smul_eq_mul]
    exact weight_eq F E hE hg hne m z
  have h0 : 0 ≤ euclidPartition D.b W := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [hfam, euclidLaw, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hnum,
    ENNReal.toReal_ofReal (inv_nonneg.2 h0), hZ, smul_eq_mul, div_eq_inv_mul]

/-! ## The hard wall -/

/-- The area of the unit sphere. -/
@[expose] def area (d : ℕ) : ℝ := (((volume : Measure (Amb (d+1))).toSphere univ)).toReal

theorem area_ne : area d ≠ 0 := by
  have h : (volume : Measure (Amb (d+1))).toSphere univ =
      (Module.finrank ℝ (Amb (d+1)) : ℝ≥0∞) * volume (ball (0 : Amb (d+1)) 1) :=
    Measure.toSphere_apply_univ _
  rw [area, h, ENNReal.toReal_mul, finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
  refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d) ?_
  exact (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne).ne'

private theorem exp_half_logs {ι : Type*} [Fintype ι] {a : ι → ℝ} (h : ∀ x, 0 < a x) :
    Real.exp (-((∑ x, Real.log (a x)) / 2)) = ∏ x, (Real.sqrt (a x))⁻¹ := by
  rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Real.exp_neg, ← Real.log_sqrt (h x).le, Real.exp_log (Real.sqrt_pos.2 (h x))]

/-- The penalty and the wall of the compact law are the limit site factors. -/
theorem prod_siteLimit (hD : D.tests.Valid) (q S : Config g.X (d+1)) :
    Real.exp (-(D.b * D.tests.Dres q S)) * ∏ x, D.tests.ξ (residualChord q S x) =
      ∏ x, siteLimit D.tests D.penCut D.b (residualChord q S x ^ 2 / 2) := by
  have h : ∀ x, siteLimit D.tests D.penCut D.b (residualChord q S x ^ 2 / 2) =
      Real.exp (-(D.b * (D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ)
        (residualChord q S x)))) * D.tests.ξ (residualChord q S x) := by
    intro x
    have hr : 0 ≤ residualChord q S x := norm_nonneg _
    by_cases hs : residualChord q S x ^ 2 / 2 < 2 * D.tests.σ ^ 2
    · rw [siteLimit_below hD D.penCut D.b (by positivity) hs, Tests.ξ, ite_eq_left hs,
        show 2 * (residualChord q S x ^ 2 / 2) = residualChord q S x ^ 2 by ring,
        Real.sqrt_sq hr]
    · rw [siteLimit_zero D.penCut D.b (not_lt.1 hs), Tests.ξ, ite_eq_right hs, mul_zero]
  rw [Finset.prod_congr rfl fun x _ => h x, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Tests.Dres, Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The compact integrand times the test. -/
private def hard (D : ConditionalData g d) (Ft : Config g.X (d+1) → ℝ)
    (W : Config g.Y (d+1)) (q : Config g.X (d+1)) : ℝ :=
  Ft q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q W

/-- The limit integrand is the compact integrand in tangent coordinates. -/
private theorem gL_eq (F : Facts D V e) {u : g.Y → Amb (d+1)}
    (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) (hne : ∀ Y, u Y ≠ 0)
    (e' : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (he' : ∀ x, ⇑(e' x) = ⇑(frameA D V e u x))
    (hΦ : ∀ q, (chart D.tests.τ).indicator (hard D Ft (spinsA u hne)) q ≠ 0 →
      ∀ x, ‖(q x : Amb (d+1)) - baseA D u x‖ < D.tests.τ/32)
    (z : EuclidCoords g.X d) :
    gL D V e Ft u z = (univ.pi fun _ : g.X => ball (0 : Amb d) 1).indicator
      (fun s => normalizedExtension
          ((chart D.tests.τ).indicator (hard D Ft (spinsA u hne)))
          (fun x => spinAt (baseA D u x) (e' x) (s x)) *
        ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) (fun x => euclidSite z x) := by
  have hτ := F.tau_pos
  have hτ1 := F.tau_lt
  have hgood := (hg _ (cutA_mem hτ z)).good
  set Φ := (chart D.tests.τ).indicator (hard D Ft (spinsA u hne)) with hΦd
  have hspin : ∀ s : g.X → Amb d, (fun x => spinAt (baseA D u x) (e' x) (s x)) =
      qA D V e u s := by
    intro s
    funext x
    rw [he']
    rfl
  by_cases hsmall : ∀ x, ‖euclidSite z x‖ < D.tests.τ/32
  · have hcut : cutA D z = fun x => euclidSite z x := by
      funext x
      have h1 : ‖euclidSite z x‖ / D.tests.τ ≤ 1/32 := by
        rw [div_le_iff₀ hτ]
        linarith [hsmall x]
      rw [cutA, cutCoord, D.trunc.one _ h1, one_smul]
    have hp := hg _ (cutA_mem hτ z)
    have h1 : ∀ x, ‖euclidSite z x‖ < 1 := fun x => by linarith [hsmall x]
    have hmem : (fun x => euclidSite z x) ∈ univ.pi fun _ : g.X => ball (0 : Amb d) 1 :=
      fun x _ => mem_ball_zero_iff.2 (h1 x)
    rw [indicator_of_mem hmem]
    change _ = normalizedExtension Φ
      (fun x => spinAt (baseA D u x) (e' x) (euclidSite z x)) * _
    rw [hspin, show euclidSite z = cutA D z from hcut.symm]
    set q := qA D V e u (cutA D z) with hqd
    have hq : ∀ x, ‖q x‖ = 1 := fun x => norm_qA F.frame F.tangent hgood (hp.small x).le
    have hq0 : ∀ x, q x ≠ 0 := fun x => hp.chart.1 x
    set p : Config g.X (d+1) := fun x => unitSpin (q x) (hq0 x) with hpd
    have hpq : ∀ x, (p x : Amb (d+1)) = q x := fun x => coe_unitSpin_of_norm (hq0 x) (hq x)
    have hpm : p ∈ chart D.tests.τ := hp.chart.2
    have hr : ∀ x, sA D V e u z x = residualChord p (D.centres (spinsA u hne)) x ^ 2 / 2 := by
      intro x
      have h4 : ‖euclidSite z x‖ ≤ 1/4 := by linarith [hsmall x]
      rw [sA, (cap F hgood x).2.1 _ h4, residualChord, hpq, centres_spinsA, hqd, hcut]
      rfl
    have hall : ∀ i, Sum.elim q u i ≠ 0 := by
      rintro (x | Y)
      · exact hq0 x
      · exact hne Y
    have hZ : nZ D u q = D.Z (p, spinsA u hne) := by
      rw [nZ, normalizedExtension_ne _ hall]
      rfl
    have hU : normalizedExtension D.incoming.U q = D.incoming.U p :=
      normalizedExtension_ne _ hq0
    have hFt : normalizedExtension Ft q = Ft p := normalizedExtension_ne _ hq0
    have hΦq : normalizedExtension Φ q = hard D Ft (spinsA u hne) p := by
      rw [normalizedExtension_ne _ hq0, ← hpd, hΦd, indicator_of_mem hpm]
    have hwz : wzA D u q = g.Wzero D.φ p (spinsA u hne) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hm : g.mean D.φ p Y = meanA D q Y :=
        Finset.sum_congr rfl fun x _ => by rw [hpq]
      rw [Grid.noiseChord, hm]
      rfl
    have hlogs : Real.exp (-((∑ x, Real.log (1 - ‖cutA D z x‖^2)) / 2)) =
        ∏ x, (Real.sqrt (1 - ‖cutA D z x‖^2))⁻¹ := by
      refine exp_half_logs fun x => ?_
      have := pow_lt_one₀ (norm_nonneg (cutA D z x)) (hp.small x) two_ne_zero
      linarith
    have hsite := prod_siteLimit (D := D) F.valid p (D.centres (spinsA u hne))
    have hquad : quadA D V e u (cutA D z) = quadA D V e u (euclidSite z) := by rw [hcut]
    rw [hΦq, hard, Grid.regularIntegrand, gL, ampA, baseB, ← hqd, hFt, hU, hZ, hwz, hquad,
      ← hlogs, Finset.prod_congr rfl fun x _ => congrArg _ (hr x), ← hsite]
    have hexp : Real.exp (-D.b * (D.incoming.U p + g.Wzero D.φ p (spinsA u hne)) +
          D.b * quadA D V e u (euclidSite z) -
          (∑ x, Real.log (1 - ‖cutA D z x‖^2)) / 2) *
          Real.exp (-(D.b * quadA D V e u (euclidSite z))) *
          Real.exp (-(D.b * D.tests.Dres p (D.centres (spinsA u hne)))) =
        Real.exp (-D.b * (D.incoming.U p + g.Wzero D.φ p (spinsA u hne) +
          D.tests.Dres p (D.centres (spinsA u hne)))) *
          Real.exp (-((∑ x, Real.log (1 - ‖cutA D z x‖^2)) / 2)) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    linear_combination (Ft p * D.Z (p, spinsA u hne) *
      ∏ x, D.tests.ξ (residualChord p (D.centres (spinsA u hne)) x)) * hexp
  · push Not at hsmall
    obtain ⟨x, hx⟩ := hsmall
    have hzero : gL D V e Ft u z = 0 := by
      have h := (cap F hgood x).2.2.2 _ hx
      rw [gL, Finset.prod_eq_zero (Finset.mem_univ x)
        (siteLimit_zero D.penCut D.b (s := sA D V e u z x) h), mul_zero]
    rw [hzero, eq_comm, indicator_apply_eq_zero]
    intro hmem
    have h1 : ∀ x, ‖euclidSite z x‖ < 1 := fun x => mem_ball_zero_iff.1 (hmem x (mem_univ _))
    rw [mul_eq_zero]
    left
    rw [hspin]
    set q := qA D V e u (fun x => euclidSite z x) with hqd
    have hq : ∀ x, ‖q x‖ = 1 := fun x => norm_qA F.frame F.tangent hgood (h1 x).le
    have hq0 : ∀ x, q x ≠ 0 := fun x h => by
      have := hq x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    rw [normalizedExtension_ne _ hq0]
    by_contra hΦ0
    have h2 := hΦ _ hΦ0 x
    rw [coe_unitSpin_of_norm (hq0 x) (hq x)] at h2
    have h3 : ‖euclidSite z x‖ ≤ ‖q x - baseA D u x‖ :=
      norm_le_spinAt_sub_base (frameA_inner F.frame F.tangent hgood x)
        (frameA_tangent hgood x) (euclidSite z x)
    linarith

/-- The hard wall integral is the compact integral. -/
theorem massL_eq (F : Facts D V e) {u : g.Y → Amb (d+1)}
    (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) (hne : ∀ Y, u Y ≠ 0) :
    massL D V e Ft u = area d ^ Fintype.card g.X *
      ∫ q in chart D.tests.τ,
        Ft q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q (spinsA u hne)
        ∂productUnif g.X (d+1) := by
  have : NeZero g.fine := g.fine_pos
  have hgood := (hg _ (cutA_mem F.tau_pos (0 : EuclidCoords g.X d))).good
  set e' : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1) := fun x =>
    { toLinearMap := (frameA D V e u x).toLinearMap
      norm_map' := norm_frameA F.frame F.tangent hgood x } with he'
  set Φ := (chart D.tests.τ).indicator (hard D Ft (spinsA u hne)) with hΦd
  have hΦ : ∀ q, Φ q ≠ 0 → ∀ x, ‖(q x : Amb (d+1)) - baseA D u x‖ < D.tests.τ/32 := by
    intro q hq x
    have h1 : hard D Ft (spinsA u hne) q ≠ 0 := fun h => by
      refine hq ?_
      rw [hΦd, indicator_apply_eq_zero]
      exact fun _ => h
    have h2 : D.tests.ξ (residualChord q (D.centres (spinsA u hne)) x) ≠ 0 := fun h => by
      refine h1 ?_
      rw [hard, Grid.regularIntegrand, Finset.prod_eq_zero (Finset.mem_univ x) h, mul_zero,
        mul_zero]
    have h3 : residualChord q (D.centres (spinsA u hne)) x < 2 * D.tests.σ := by
      by_contra h
      refine h2 (ite_eq_right (not_lt.2 ?_))
      have := pow_le_pow_left₀ (by linarith [F.sigma_pos]) (not_lt.1 h) 2
      nlinarith
    rw [residualChord, centres_spinsA] at h3
    have h4 := hgood.close x
    have h5 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1)) (centA D u x) (baseA D u x)
    linarith
  have hcap := integral_cap_coords (baseA D u) e' (norm_baseA hgood)
    (fun x a => frameA_tangent hgood x a) Φ (fun q hq x => by
      have h1 := hΦ q hq x
      have h2 : ‖(q x : Amb (d+1)) - baseA D u x‖ < 1 := by linarith [F.tau_lt]
      have h3 := pow_lt_one₀ (norm_nonneg _) h2 two_ne_zero
      rw [norm_sub_sq_real, norm_baseA hgood, norm_eq_of_mem_sphere, real_inner_comm] at h3
      linarith)
  have hgl : massL D V e Ft u = ∫ z : EuclidCoords g.X d,
      (univ.pi fun _ : g.X => ball (0 : Amb d) 1).indicator
        (fun s => normalizedExtension Φ (fun x => spinAt (baseA D u x) (e' x) (s x)) *
          ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) (fun x => euclidSite z x) :=
    integral_congr_ae (Eventually.of_forall fun z =>
      gL_eq F hg hne e' (fun _ => rfl) hΦ z)
  rw [hgl, hcap, hΦd, integral_indicator (CompactLocalCentres.isOpen_chart _).measurableSet]
  rfl

/-- The expectation in the compact residual law. -/
theorem integral_residual (F : Facts D V e) (W : Config g.Y (d+1))
    (hW : W ∈ chart (4 * D.tests.τ))
    (hZ : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z W) :
    ∫ q, Ft q ∂compactResidual D W =
      (∫ q in chart D.tests.τ,
        Ft q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q W
        ∂productUnif g.X (d+1)) /
      g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z W := by
  have : NeZero g.fine := g.fine_pos
  set I := fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q W with hI
  set Zr := g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z W with hZr
  set μ := (productUnif g.X (d+1)).restrict (chart D.tests.τ) with hμ
  have hchart : MeasurableSet (chart D.tests.τ : Set (Config g.X (d+1))) :=
    (CompactLocalCentres.isOpen_chart _).measurableSet
  have hcoe : Continuous fun q : Config g.X (d+1) => fun x => (q x : Amb (d+1)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hsm : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hU : ContinuousOn D.incoming.U (chart D.tests.τ) := by
    have h := F.smoothU.continuousOn.comp hcoe.continuousOn
      (t := ambientChart (chart D.tests.τ)) (s := chart D.tests.τ) fun q hq =>
        CompactLocalCentres.ambientChart_coe _ q hq
    refine h.congr fun q _ => ?_
    exact (CompactLocalCentres.normalizedExtension_coe D.incoming.U q).symm
  have hIeq : ∀ q, I q = Real.exp (-D.b * (D.incoming.U q + g.Wzero D.φ q W)) * D.Z (q, W) *
      ∏ x, siteLimit D.tests D.penCut D.b (residualChord q (D.centres W) x ^ 2 / 2) := by
    intro q
    have h : Real.exp (-D.b * (D.incoming.U q + g.Wzero D.φ q W +
          D.tests.Dres q (D.centres W))) =
        Real.exp (-D.b * (D.incoming.U q + g.Wzero D.φ q W)) *
          Real.exp (-(D.b * D.tests.Dres q (D.centres W))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← prod_siteLimit F.valid]
    simp only [hI, Grid.regularIntegrand]
    rw [h]
    ring
  have hWz : Measurable fun q : Config g.X (d+1) => g.Wzero D.φ q W := by
    refine Finset.measurable_sum _ fun Y _ => ?_
    have hm : Measurable fun q : Config g.X (d+1) => g.mean D.φ q Y := by
      refine (continuous_finsetSum _ fun x _ => ?_).measurable
      exact (continuous_subtype_val.comp (continuous_apply x)).const_smul (g.Q D.φ Y x)
    have hh : Measurable fun q : Config g.X (d+1) => hat (g.mean D.φ q Y) :=
      hm.norm.inv.smul hm
    exact ((measurable_const.sub hh).norm.pow_const 2).div_const 2
  have hIm : AEMeasurable I μ := by
    rw [funext hIeq]
    have hUm : AEMeasurable D.incoming.U μ := hU.aemeasurable hchart
    have hZm : Measurable fun q => D.Z (q, W) := F.measZ.comp measurable_prodMk_right
    have hsite : Continuous fun q : Config g.X (d+1) =>
        ∏ x, siteLimit D.tests D.penCut D.b (residualChord q (D.centres W) x ^ 2 / 2) := by
      refine continuous_finsetProd _ fun x _ =>
        (siteLimit_contDiff F.valid D.penCut D.b).continuous.comp ?_
      exact ((((continuous_subtype_val.comp (continuous_apply x)).sub
        continuous_const).norm).pow 2).div_const 2
    exact (((hUm.add hWz.aemeasurable).const_mul (-D.b)).exp.mul hZm.aemeasurable).mul
      hsite.measurable.aemeasurable
  have hI0 : ∀ᵐ q ∂μ, 0 ≤ I q := by
    refine (ae_restrict_iff' hchart).2 (Eventually.of_forall fun q hq => ?_)
    have h1 : 0 < D.Z (q, W) := F.posZ _ ⟨hq, hW⟩
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le h1.le)
      (Finset.prod_nonneg fun x _ => ?_)
    unfold Tests.ξ
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hdens : AEMeasurable (fun q => ENNReal.ofReal (I q / Zr)) μ :=
    (hIm.div_const Zr).ennreal_ofReal
  change ∫ q, Ft q ∂(μ.withDensity fun q => ENNReal.ofReal (I q / Zr)) =
    (∫ q, Ft q * I q ∂μ) / Zr
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hI0] with q hq
  rw [ENNReal.toReal_ofReal (div_nonneg hq hZ.le), smul_eq_mul]
  ring

end

end SigmaModel.GradNormalizedWallLimit

namespace SigmaModel

open GradNormalizedWallLimit in
theorem GradNormalizedWallLimit.proof : GradNormalizedWallLimit.Stmt := by
  intro d hd g D c B a csp M' p Cc ac Ch ch vh M Ader j hI V hV E hE hclose hq hconv hZ
    Ft hFt k hk I v
  obtain ⟨-, -, hvalid, -, -, hstep, hbτ, ⟨Sstar, hcentres⟩, hhist⟩ := hI
  choose hT he htan using hE
  choose e hEe using he
  have htan' : ∀ x a, inner ℝ (D.pred V x) (e x a) = 0 := fun x a => by
    rw [← hEe]
    exact htan x a
  have hτ : 0 < D.tests.τ := hvalid.2.2.2.2.1
  have F : Facts D V e := ⟨hT, htan', hvalid, lt_of_lt_of_le (by positivity) hbτ, hstep.1,
    hhist.2.1, hhist.2.2.1, hhist.1, ⟨j, hcentres.2.1⟩⟩
  set u₀ := coarseA V with hu₀
  have hgood : Good D V u₀ := good_coarseA F hV hclose
  have hne₀ : ∀ Y, u₀ Y ≠ 0 := fun Y => hgood.chart.1 Y
  have hV₀ : spinsA u₀ hne₀ = V := spinsA_coarseA hne₀
  have hchartq : ∀ z : EuclidCoords g.X d,
      qA D V e u₀ (cutA D z) ∈ ambientChart (chart D.tests.τ) := by
    intro z
    rw [hu₀, qA_coarseA F E hEe]
    obtain ⟨h0, h1⟩ := (hq z).2
    exact ⟨h0, fun b => (h1 b).trans (by linarith)⟩
  have hn₀ : ∀ z : EuclidCoords g.X d, ∀ x, ‖qA D V e u₀ (cutA D z) x‖ = 1 := by
    intro z x
    rw [hu₀, qA_coarseA F E hEe]
    exact (hq z).1 x
  have hcut1 : ∀ (z : EuclidCoords g.X d) x, ‖cutA D z x‖ < 1 := by
    intro z x
    have := norm_cutRange hτ (cutA_mem hτ z) x
    linarith [F.tau_lt]
  -- the block means do not vanish, by the smoothness of one smooth wall potential
  have hwz : Continuous fun z : EuclidCoords g.X d =>
      wzA D u₀ (qA D V e u₀ (cutA D z)) := by
    obtain ⟨γ, N₀, -, hpot⟩ := hconv
    set m := max N₀ 1 with hm
    have hW : Continuous (D.WM V E m) := (hpot m (le_max_left _ _)).2.1.1.continuous
    have hfr : D.localFrame V E V = E := by
      funext x a
      exact ConditionalFrameTransport.transport_self (by rw [hEe]; exact htan' x a)
    have hqc : Continuous fun z : EuclidCoords g.X d => qA D V e u₀ (cutA D z) := by
      refine continuous_pi fun x => ?_
      have hc : Continuous fun z : EuclidCoords g.X d => cutA D z x :=
        (continuous_apply x).comp continuous_cutA
      exact (((continuous_const.sub (hc.norm.pow 2)).sqrt).smul continuous_const).add
        ((frameA D V e u₀ x).continuous.comp hc)
    have hq0 : ∀ z : EuclidCoords g.X d, ∀ x, qA D V e u₀ (cutA D z) x ≠ 0 :=
      fun z x => (hchartq z).1 x
    have hUc : Continuous fun z : EuclidCoords g.X d =>
        normalizedExtension D.incoming.U (qA D V e u₀ (cutA D z)) :=
      F.smoothU.continuousOn.comp_continuous hqc hchartq
    have hquad1 : Continuous fun z : EuclidCoords g.X d => quadA D V e u₀ (euclidSite z) :=
      continuous_quadA u₀
    have hquad2 : Continuous fun z : EuclidCoords g.X d => quadA D V e u₀ (cutA D z) := by
      have hc : ∀ x, Continuous fun z : EuclidCoords g.X d => frameA D V e u₀ x (cutA D z x) :=
        fun x => (frameA D V e u₀ x).continuous.comp ((continuous_apply x).comp continuous_cutA)
      exact Continuous.div_const (continuous_finsetSum _ fun x _ =>
        continuous_finsetSum _ fun y _ => continuous_const.mul ((hc x).inner (hc y))) 2
    have hlog : Continuous fun z : EuclidCoords g.X d =>
        ∑ x, Real.log (1 - ‖cutA D z x‖^2) := by
      refine continuous_finsetSum _ fun x _ => Continuous.log
        (continuous_const.sub (((continuous_apply x).comp continuous_cutA).norm.pow 2))
        fun z => ?_
      have := pow_lt_one₀ (norm_nonneg _) (hcut1 z x) two_ne_zero
      linarith
    have hallZ : ∀ z : EuclidCoords g.X d, ∀ i,
        Sum.elim (qA D V e u₀ (cutA D z)) u₀ i ≠ 0 := by
      rintro z (x | Y)
      · exact hq0 z x
      · exact hne₀ Y
    have hmemZ : ∀ z : EuclidCoords g.X d, Sum.elim (qA D V e u₀ (cutA D z)) u₀ ∈
        ambientChart (splitState ⁻¹' D.HistoryDomain) := by
      intro z
      refine ⟨hallZ z, (hchartq z).2, ?_⟩
      have h4 : (fun Y => unitSpin (u₀ Y) (hne₀ Y)) ∈ chart (4 * D.tests.τ) := fun b =>
        (hgood.chart.2 b).trans_le (by linarith)
      exact h4
    have hjoin : Continuous fun z : EuclidCoords g.X d =>
        Sum.elim (qA D V e u₀ (cutA D z)) u₀ := by
      refine continuous_pi fun i => ?_
      cases i with
      | inl x => exact (continuous_apply x).comp hqc
      | inr Y => exact continuous_const
    have hZc : Continuous fun z : EuclidCoords g.X d => nZ D u₀ (qA D V e u₀ (cutA D z)) :=
      F.smoothZ.continuousOn.comp_continuous hjoin hmemZ
    have hZ0 : ∀ z : EuclidCoords g.X d, nZ D u₀ (qA D V e u₀ (cutA D z)) ≠ 0 := by
      intro z
      rw [nZ, normalizedExtension_ne _ (hallZ z)]
      exact (F.posZ _ (hmemZ z).2).ne'
    have hsite : Continuous fun z : EuclidCoords g.X d =>
        ∑ x, (penExtension D.tests D.penCut (sA D V e u₀ z x) +
          wallApprox D.tests D.wallCut m (sA D V e u₀ z x) / D.b) := by
      refine continuous_finsetSum _ fun x _ => ?_
      have hf : Continuous fun z : EuclidCoords g.X d =>
          siteFactor D.tests D.penCut D.wallCut D.b m (sA D V e u₀ z x) :=
        (siteFactor_contDiff F.valid D.penCut D.wallCut D.b
          (le_max_right _ _)).continuous.comp (continuous_sA u₀ x)
      have heq : (fun z : EuclidCoords g.X d =>
          penExtension D.tests D.penCut (sA D V e u₀ z x) +
            wallApprox D.tests D.wallCut m (sA D V e u₀ z x) / D.b) = fun z =>
          -Real.log (siteFactor D.tests D.penCut D.wallCut D.b m (sA D V e u₀ z x)) / D.b := by
        funext z
        have hb := F.b_pos.ne'
        rw [siteFactor, Real.log_exp]
        field_simp
        ring
      rw [heq]
      exact ((hf.log fun z => (Real.exp_pos _).ne').neg).div_const _
    have htot := hW.sub ((((hUc.add hquad1).sub hquad2).add (hlog.div_const (2 * D.b))).add
      (((hZc.log hZ0).neg.div_const D.b).add hsite))
    refine htot.congr fun z => ?_
    have h := WM_expand (D := D) (V := V) (e := e) hne₀ E hEe m z (hn₀ z)
    rw [hV₀, hfr] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    rw [h]
    ring
  have h0 : ∀ ζ ∈ cutRange D, GoodPair D V e u₀ ζ := by
    intro ζ hζ
    obtain ⟨z, hz⟩ := exists_cutA hζ
    refine ⟨hgood, fun x => ?_, ?_, fun Y hY => ?_⟩
    · have := norm_cutRange hτ hζ x
      linarith [F.tau_lt]
    · rw [← hz]
      exact hchartq z
    · refine meanA_ne_zero hd hτ F.tau_lt F.frame F.tangent hgood (fun Y => ?_) hwz hζ Y hY
      rw [hu₀, hat_coarseA, norm_eq_of_mem_sphere]
  -- the limits of the integrals, with the test and with one
  have hFt1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ))) (ambientChart univ) :=
    contDiffOn_const.congr fun _ hv => normalizedExtension_ne _ hv.1
  have hFt' : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ) := hFt
  obtain ⟨hF0, mF, LF, LlF, hdF, hdlF, hLF⟩ := tendsto_mass F hFt' h0
  obtain ⟨h10, m1, L1, Ll1, hd1, hdl1, hL1⟩ := tendsto_mass F hFt1 h0
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ ζ ∈ cutRange D, GoodPair D V e u ζ :=
    isCompact_cutRange.eventually_forall_of_forall_eventually
      (P := fun u ζ => GoodPair D V e u ζ) fun ζ hζ => eventually_goodPair F (h0 ζ hζ)
  have hne : ∀ᶠ u in 𝓝 u₀, ∀ Y, u Y ≠ 0 := eventually_all.2 fun Y =>
    (continuous_apply Y).continuousAt.eventually_ne (hne₀ Y)
  -- the hard wall integrals
  have hWchart : ∀ u (hu : ∀ Y, u Y ≠ 0), (∀ ζ ∈ cutRange D, GoodPair D V e u ζ) →
      spinsA u hu ∈ chart (4 * D.tests.τ) := by
    intro u hu hg
    have hg' := (hg _ (cutA_mem hτ (0 : EuclidCoords g.X d))).good
    exact fun b => (hg'.chart.2 b).trans_le (by linarith)
  have harea : area d ^ Fintype.card g.X ≠ 0 := pow_ne_zero _ area_ne
  have h1V : massL D V e (fun _ => 1) u₀ = area d ^ Fintype.card g.X *
      g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V := by
    rw [massL_eq F h0 hne₀, hV₀]
    simp only [one_mul]
    rfl
  have h1pos : 0 < massL D V e (fun _ => 1) u₀ := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [h1V]
      have : 0 ≤ area d := ENNReal.toReal_nonneg
      exact mul_nonneg (pow_nonneg this _) hZ.le
    · rw [h1V]
      exact (mul_ne_zero harea hZ.ne').symm
  have hpos : ∀ᶠ u in 𝓝 u₀, 0 < massL D V e (fun _ => 1) u :=
    hdl1.continuousAt.eventually_const_lt h1pos
  have hR : normalizedExtension (fun V' => ∫ q, Ft q ∂compactResidual D V')
      =ᶠ[𝓝 u₀] fun u => massL D V e Ft u * (massL D V e (fun _ => 1) u)⁻¹ := by
    filter_upwards [hev, hne, hpos] with u hg hu hp
    rw [normalizedExtension_ne _ hu]
    change ∫ q, Ft q ∂compactResidual D (spinsA u hu) = _
    have h1 : massL D V e (fun _ => 1) u = area d ^ Fintype.card g.X *
        g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z (spinsA u hu) := by
      rw [massL_eq F hg hu]
      simp only [one_mul]
      rfl
    have hZu : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z (spinsA u hu) := by
      have ha : 0 ≤ area d ^ Fintype.card g.X := pow_nonneg ENNReal.toReal_nonneg _
      exact pos_of_mul_pos_right (h1 ▸ hp) ha
    rw [integral_residual F _ (hWchart u hu hg) hZu, massL_eq F hg hu, h1, ← div_eq_mul_inv,
      mul_div_mul_left _ _ harea]
  have hP : ∀ᶠ m : ℕ in atTop, normalizedExtension (fun V' =>
        ∫ z, normalizedExtension Ft (D.q V' (D.localFrame V E V') z)
          ∂euclidLaw D.b (D.family V E (some m) V'))
      =ᶠ[𝓝 u₀] fun u => massA D V e Ft m u * (massA D V e (fun _ => 1) m u)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    filter_upwards [hev, hne] with u hg hu
    rw [normalizedExtension_ne _ hu, ← div_eq_mul_inv]
    exact integral_law F E hEe hg hu hm
  have h1ne : ∀ᶠ m : ℕ in atTop, massA D V e (fun _ => 1) m u₀ ≠ 0 :=
    h10.eventually_ne h1pos.ne'
  have hval : Tendsto (fun m => massA D V e Ft m u₀ * (massA D V e (fun _ => 1) m u₀)⁻¹) atTop
      (𝓝 (massL D V e Ft u₀ * (massL D V e (fun _ => 1) u₀)⁻¹)) :=
    hF0.mul (h10.inv₀ h1pos.ne')
  have hpt : (fun x => (V x : Amb (d+1))) = u₀ := rfl
  unfold jet
  rw [hpt, (hR.iteratedFDeriv ℝ k).eq_of_nhds]
  refine Tendsto.congr' (f₁ := fun m => iteratedFDeriv ℝ k
    (fun u => massA D V e Ft m u * (massA D V e (fun _ => 1) m u)⁻¹) u₀
    (fun j => Pi.single (I j) (v j))) ?_ ?_
  · filter_upwards [hP] with m hm
    rw [(hm.iteratedFDeriv ℝ k).eq_of_nhds]
  interval_cases k
  · simp only [iteratedFDeriv_zero_apply]
    exact hval
  · simp only [iteratedFDeriv_one_apply]
    set w : g.Y → Amb (d+1) := Pi.single (I 0) (v 0) with hw
    have hquot : ∀ (f h : (g.Y → Amb (d+1)) → ℝ) (f' h' : (g.Y → Amb (d+1)) →L[ℝ] ℝ),
        HasFDerivAt f f' u₀ → HasFDerivAt h h' u₀ → h u₀ ≠ 0 →
        fderiv ℝ (fun u => f u * (h u)⁻¹) u₀ w =
          f u₀ * (-(h u₀ ^ 2)⁻¹ * h' w) + (h u₀)⁻¹ * f' w := by
      intro f h f' h' hf hh h0'
      have hm := hf.mul ((hasDerivAt_inv h0').comp_hasFDerivAt u₀ hh)
      change fderiv ℝ (f * (Inv.inv ∘ h)) u₀ w = _
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    rw [hquot _ _ _ _ hdlF hdl1 h1pos.ne']
    have hev2 : ∀ᶠ m : ℕ in atTop,
        massA D V e Ft m u₀ *
            (-(massA D V e (fun _ => 1) m u₀ ^ 2)⁻¹ * L1 m w) +
          (massA D V e (fun _ => 1) m u₀)⁻¹ * LF m w =
        fderiv ℝ (fun u => massA D V e Ft m u * (massA D V e (fun _ => 1) m u)⁻¹) u₀ w := by
      filter_upwards [h1ne, eventually_ge_atTop mF, eventually_ge_atTop m1] with m h hmF hm1
      exact (hquot _ _ _ _ (hdF m hmF) (hd1 m hm1) h).symm
    refine Tendsto.congr' hev2 ?_
    have hLFw := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto LlF).comp hLF
    have hL1w := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto Ll1).comp hL1
    exact (hF0.mul (((h10.pow 2).inv₀ (pow_ne_zero 2 h1pos.ne')).neg.mul hL1w)).add
      ((h10.inv₀ h1pos.ne').mul hLFw)

end SigmaModel
