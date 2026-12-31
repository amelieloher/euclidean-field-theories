module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.MeanStep.Step
public import SigmaModel.Proofs.Cal.MeanStep.Assemble
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Proofs.Stiff.Inverse.Proof
public import SigmaModel.Proofs.Grad.CoordinateMoments.Closed.GradCoordinateMoments
public import SigmaModel.Proofs.Grad.FrameRule.NormalizedWallLimit

/-!
# CalMeanStep, P2:L5000–5009
The conditional mean of a fine spin after one reverse step is the signed prediction up to
`b⁻¹` in Lp at one coarse site, for every controlled restart. The bond bounds of the run are
the only open input (`CalBonds.Stmt`, l.cal.bonds, P2:L4828–4865).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Grad Cal

/-- The noise of the strengths loses at most a factor two in one step, so the factors one half
of the bond recursion absorb it. -/
theorem CalMeanStep.half_pow_noise_le {b : ℤ → ℝ} {J : ℕ}
    (hpos : ∀ i : ℕ, i ≤ J → 0 < b i)
    (hrat : ∀ i : ℕ, i < J → 1 / 2 ≤ b (i + 1) / b i ∧ b (i + 1) / b i ≤ 2)
    (n m : ℕ) (h : n + m ≤ J) :
    (1/2 : ℝ)^m * spinNoise (b (n + m : ℕ)) ≤ spinNoise (b n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_trans ?_ (ih (by omega))
    have hk : n + m < J := by omega
    have h0 : 0 < b (n + m : ℕ) := hpos _ hk.le
    have h1 : 0 < b (n + (m+1) : ℕ) := hpos _ h
    have h2 : b (n + m : ℕ) ≤ 4 * b (n + (m+1) : ℕ) := by
      have h3 := (hrat (n+m) hk).1
      have h4 : (((n+m : ℕ) : ℤ) + 1) = ((n + (m+1) : ℕ) : ℤ) := by push_cast; ring
      rw [h4, le_div_iff₀ h0] at h3
      linarith only [h3, h1]
    have h5 : Real.sqrt (b (n + m : ℕ)) ≤ 2 * Real.sqrt (b (n + (m+1) : ℕ)) := by
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq two_pos.le]
    have h6 : spinNoise (b (n + (m+1) : ℕ)) ≤ 2 * spinNoise (b (n + m : ℕ)) := by
      unfold spinNoise
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h0), one_mul]
      exact h5
    calc (1/2 : ℝ)^(m+1) * spinNoise (b (n + (m+1) : ℕ))
        ≤ (1/2 : ℝ)^(m+1) * (2 * spinNoise (b (n + m : ℕ))) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- CalMeanStep from the bond bounds of a reverse run. -/
theorem CalMeanStep.proof_of (h : CalBonds.Stmt) : CalMeanStep.Stmt := by
  unfold CalMeanStep.Stmt
  unfold CalBonds.Stmt at h
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and h
    (CalMeanStep.forLargeRules_stepBound ChainConditional.proof ConditionalInverse.proof
      GradCoordinateMoments.proof GradNormalizedWallLimit.proof))
  rintro r hr ⟨⟨H₁, hH₁, hbonds⟩, α, b₀, K, Be, ce, hα, hb₀, hK, hBe, hce, hstep⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -, -, -, -, -, -, -, -, hB, haPred, -⟩ :=
    hr
  refine ⟨max H₁ (r.CL * b₀), hH₁.trans (le_max_left _ _), fun Cp hCp p hp => ?_⟩
  have h2p : 1 ≤ 2*p := le_trans hp (le_mul_of_one_le_left' one_le_two)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨Cb, hCb, hbonds⟩ := hbonds (2*p) h2p
  obtain ⟨Ce, hCe, hedge⟩ := CalMeanStep.exists_lp_edgeAverage hα
  obtain ⟨Cr, hCr, hrow⟩ := CalMeanStep.exists_lp_row haPred hB
  have hCp2 : 0 < Cp (2*p) := hCp _ h2p
  have hCbar : 0 < Cb + Cp (2*p) := add_pos hCb hCp2
  refine ⟨2*Be/ce + 4*K + (2*K*Ce^2 + Cr) * (Cb + Cp (2*p))^2, by positivity,
    fun s hs D hH E hEv w ν hstart i hiw => ?_⟩
  obtain ⟨⟨hν, hνA⟩, hctrl⟩ := hstart
  have hH1 : H₁ ≤ s.H := (le_max_left _ _).trans hH
  have hbonds := (hbonds s hs D hH1 E hEv w ν ⟨hν, hνA⟩).1
  have hEv' := hEv
  obtain ⟨hchain, -, -, hmarkov, -, hlaw, -⟩ := hEv'
  obtain ⟨-, -, -, hstepsM, -, -, hgivenM, -⟩ := hmarkov
  have := hstepsM i
  have := hgivenM w
  have hμ : IsProbabilityMeasure (E.restart w ν) := by
    unfold Reference.restart
    infer_instance
  obtain ⟨-, -, -, -, -, -, -, -, -, hclock, -⟩ := hchain
  obtain ⟨⟨-, -, hpos, hrat⟩, -, -, -, hlin, -⟩ := hclock
  have hiJ : i.val < s.J := i.isLt
  have hb0 : 0 < D.b (i.val : ℕ) := hpos _ hiJ.le
  have hb1 : 0 < D.b (i.val+1 : ℕ) := hpos _ hiJ
  have hbig : b₀ ≤ D.b (i.val : ℕ) := by
    refine le_trans ?_ (hlin i.val hiJ.le).2.1
    rw [le_div_iff₀ hCL, mul_comm]
    have h2 : r.CL * b₀ ≤ s.H := (le_max_right _ _).trans hH
    have h3 : (0:ℝ) ≤ (s.J - i.val : ℕ) := Nat.cast_nonneg _
    linarith only [h2, h3]
  have hb2 : D.b (i.val+1 : ℕ) ≤ 2 * D.b (i.val : ℕ) := by
    have h1 := (hrat i.val hiJ).2
    rw [Nat.cast_add_one]
    exact (div_le_iff₀ hb0).mp h1
  have := s.levelNeZero hs true i.succ
  have := s.levelNeZero hs true i.castSucc
  intro g x
  have hmr : Measurable fun v : Run s true => v.v i.succ :=
    (measurable_pi_apply i.succ).comp (measurable_snd.comp measurable_fst)
  have hsupp : ∀ᵐ v ∂E.restart w ν, v.v i.succ ∈ levelSupport D r.t true i.succ := by
    unfold Reference.restart
    refine Measure.ae_comp_of_ae_ae ?_ ?_
    · have hc : IsClosed (levelSupport D r.t true i.succ) := by
        unfold levelSupport
        exact isClosed_closure
      exact hmr hc.measurableSet
    · have h0 : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w := ae_iff.mpr hνA
      filter_upwards [h0] with V hV
      filter_upwards [hlaw.2.2.2.1 w V hV] with v hv
      exact hv.2 _ hiw
  -- the bond bound at twice the order
  have hbond (e : Bond (s.sideAt true i.succ)) :
      euclidLp (E.restart w ν) (2*p) (fun v => chord (v.v i.succ) e) ≤
        (Cb + Cp (2*p)) * spinNoise (D.b (i.val+1 : ℕ)) := by
    have h1 : euclidLp (E.restart w ν) (2*p) (fun v => chord (v.v i.succ) e) ≤
        bondLp true i.succ hs (E.restart w ν) (2*p) :=
      le_ciSup (f := fun e : Bond (s.sideAt true i.succ) =>
        euclidLp (E.restart w ν) (2*p) (fun v => chord (v.v i.succ) e))
        (Set.finite_range _).bddAbove e
    have h2 := hbonds i.succ hiw
    simp only [Fin.val_succ] at h2
    have h3 := hctrl (2*p) h2p
    have hwi : i.val+1 ≤ w.val := by
      have := Fin.le_def.mp hiw
      simpa only [Fin.val_succ] using this
    have hwJ : w.val ≤ s.J := Nat.lt_succ_iff.mp w.isLt
    have h4 := CalMeanStep.half_pow_noise_le hpos hrat (i.val+1) (w.val - (i.val+1))
      (by omega)
    rw [Nat.add_sub_cancel' hwi] at h4
    have h5 : (1/2 : ℝ)^(w.val - (i.val+1)) * bondLp true w hs (E.restart w ν) (2*p) ≤
        Cp (2*p) * spinNoise (D.b (i.val+1 : ℕ)) := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4 hCp2.le
    refine h1.trans (h2.trans ?_)
    rw [add_mul]
    exact add_le_add le_rfl h5
  -- the coarse spins in ambient coordinates
  let V (v : Run s true) : Site (s.sideAt true i.succ) (s.sideAt true i.succ) → Amb s.n :=
    Bg.ambientConfig (v.v i.succ)
  have hVm (y) : Measurable fun v => V v y :=
    ((measurable_pi_apply y).comp hmr).subtype_val
  set δ : ℝ := (Cb + Cp (2*p)) * spinNoise (D.b (i.val+1 : ℕ)) with hδdef
  have hδ : 0 ≤ δ := mul_nonneg hCbar.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hdm (y z) : MemLp (fun v => V v z - V v y) ((2*p : ℝ≥0) : ℝ≥0∞) (E.restart w ν) := by
    refine MemLp.of_bound ((hVm z).sub (hVm y)).aestronglyMeasurable 2 (ae_of_all _ fun v => ?_)
    refine (norm_sub_le _ _).trans ?_
    have h1 (a) : ‖V v a‖ = 1 := by simp [V, Bg.ambientConfig]
    rw [h1, h1]
    norm_num
  have hdiff := fun y z => CalMeanStep.lp_sub_le (μ := E.restart w ν) h2p V (B := δ)
    (fun y j => hdm (y + step _ _ j) y)
    (fun y j => by
      have h1 := hbond (y, j)
      have h2 : (fun v : Run s true => chord (v.v i.succ) (y, j)) =
          fun v => ‖V v y - V v (y + step _ _ j)‖ := rfl
      have h3 : AEStronglyMeasurable (fun v => V v y - V v (y + step _ _ j)) (E.restart w ν) :=
        (hdm (y + step _ _ j) y).aestronglyMeasurable
      rwa [h2, CalMeanStep.lp_norm h3] at h1) y z
  -- the three terms
  obtain ⟨v₀, hv₀⟩ := hsupp.exists
  obtain ⟨hPb, hP1, -⟩ := hstep s hs D E hEv i hbig _ hv₀
  have hT := hedge (E.restart w ν) (2*p) h2p _ V δ hδ hdiff (g.index x)
  have hS := CalMeanStep.lp_scale_sq hp (D.b i.val ^ (-(1/2 : ℝ))) hT.1 hT.2
  have hR := hrow (E.restart w ν) p hp _ (fun Y => g.P r.φ (D.incoming true i).K x Y)
    (g.index x) (hPb x) (hP1 x) V δ hδ hdiff
  have hfm : Measurable fun v : Run s true =>
      (∫ q, (q x : Amb s.n) ∂E.reverse.steps i (v.v i.succ)) -
        g.predict r.φ (D.incoming true i).K (v.v i.succ) x := by
    refine Measurable.sub ?_ ?_
    · have h1 : StronglyMeasurable fun q : Config g.X s.n => (q x : Amb s.n) :=
        (continuous_subtype_val.comp (continuous_apply x)).stronglyMeasurable
      exact ((h1.integral_kernel (κ := E.reverse.steps i)).comp_measurable hmr).measurable
    · refine Finset.measurable_sum _ fun Y _ => ?_
      exact (continuous_const_smul (g.P r.φ (D.incoming true i).K x Y)).measurable.comp (hVm Y)
  have hle : ∀ᵐ v ∂E.restart w ν,
      ‖(∫ q, (q x : Amb s.n) ∂E.reverse.steps i (v.v i.succ)) -
        g.predict r.φ (D.incoming true i).K (v.v i.succ) x‖ ≤
      (Be * Real.exp (-ce * D.b i.val) +
        K * (D.b i.val ^ (-(1/2 : ℝ)) + edgeAverage α (V v) (g.index x))^2) +
      ∑ Y, |g.P r.φ (D.incoming true i).K x Y| *
        ‖V v Y - ∑ Z, g.P r.φ (D.incoming true i).K x Z • V v Z‖^2 := by
    filter_upwards [hsupp] with v hv
    exact (hstep s hs D E hEv i hbig _ hv).2.2 x
  have hc : MemLp (fun _ : Run s true => Be * Real.exp (-ce * D.b i.val)) (p : ℝ≥0∞)
      (E.restart w ν) := memLp_const _
  have hS' := hS.1.const_mul K
  have hG := (hc.add hS').add hR.1
  have hmain := CalMeanStep.lp_mono hfm.aestronglyMeasurable hG hle
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  refine (CalMeanStep.lp_add hp (hc.add hS')).trans ?_
  refine (add_le_add (CalMeanStep.lp_add hp hc) le_rfl).trans ?_
  rw [CalMeanStep.lp_const hp0, abs_of_nonneg (by positivity),
    CalMeanStep.lp_const_mul _ hK.le]
  -- the sizes in the strength of the next level
  set u : ℝ := (D.b (i.val+1 : ℕ))⁻¹ with hu
  have hnoise : spinNoise (D.b (i.val+1 : ℕ))^2 = u := by
    rw [spinNoise, inv_pow, Real.sq_sqrt hb1.le]
  have hbi : (D.b i.val)⁻¹ ≤ 2*u := by
    rw [hu, inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hb0 hb1, one_mul]
    exact hb2
  have hs2 : (D.b i.val ^ (-(1/2 : ℝ)))^2 = (D.b i.val)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num [Real.rpow_neg_one]
  have hexp : Real.exp (-ce * D.b i.val) ≤ 2*u/ce := by
    have h1 : 0 < ce * D.b i.val := mul_pos hce hb0
    have h2 : Real.exp (-ce * D.b i.val) ≤ (ce * D.b i.val)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      refine inv_anti₀ h1 ?_
      exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    refine h2.trans ?_
    rw [mul_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr hce.le)
  have hδ2 : δ^2 = (Cb + Cp (2*p))^2 * u := by
    rw [hδdef, mul_pow, hnoise]
  rw [hnoise]
  have h1 := mul_le_mul_of_nonneg_left hexp hBe.le
  have h2 : euclidLp (E.restart w ν) p
      (fun v => (D.b i.val ^ (-(1/2 : ℝ)) + edgeAverage α (V v) (g.index x))^2) ≤
      4*u + 2*Ce^2*((Cb + Cp (2*p))^2 * u) := by
    refine hS.2.trans ?_
    rw [hs2, mul_pow, hδ2]
    linarith only [hbi]
  have h3 := hR.2
  rw [hδ2] at h3
  refine (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hK.le)) h3).trans
    (le_of_eq ?_)
  ring

end SigmaModel
