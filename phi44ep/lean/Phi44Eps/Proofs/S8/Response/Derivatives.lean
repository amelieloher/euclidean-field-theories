module

public import Phi44Eps.Statements.S8.Insertion
public import Phi44Eps.Proofs.S8.Response.Attach
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Length.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Primes

/-!
# The derivatives of an insertion

Paper `paper/phi44eps.tex`, lines 2300 and 2339: the primed objects exist, `V_n' ≥ 0`, `χ_R' > 0`, and at `R = r` the prime is `r ∂_r`, so `θ_{r,r} = α y_r - ρ_r`.

`χ_R' > 0`: every term of the sum `V_1'(0,x) = ½ ∑_{a,b} Q(a-b) (G(a)G(x-b) + G(x-a)G(b) - V₂(0,x,a,b))` is nonnegative by the inequality of Lebowitz. The term with `a = 0`, `b = x` is at least
`Q(x) (G(0)² - G(x)²)/2`, and `G(x) < G(0)` for some `x`, since `G` has a finite sum.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ} {Q : Site → ℝ}

/-! ### The susceptibility -/

private theorem rSum_one_eq {μ : Measure Field} (hμ : IsGood μ) : rSum μ 1 (wOne 1) = ∑' x : Site, twoPoint μ x := by
  rw [rSum, ← pinnedEquiv.tsum_eq]
  refine tsum_congr fun x => (one_mul _).trans ?_
  exact hμ.pair _

private theorem twoPoint_nonneg' {μ : Measure Field} (hμ : IsGood μ) (x : Site) : 0 ≤ twoPoint μ x := by
  have h := hμ.nonneg (Fin 2) (by simp) (by simp) ![0, x]
  rwa [hμ.pair] at h

private theorem summable_twoPoint {μ : Measure Field} (hμ : IsGood μ) (h : Summable fun x : PinnedFamily Site (2 * 1) => wOne 1 x.1 * signedCumulant μ x.1) :
    Summable (twoPoint μ) := by
  refine (pinnedEquiv.summable_iff.2 h).congr fun x => (one_mul (signedCumulant μ ![0, x])).trans ?_
  exact hμ.pair _

/-- `χ_R` for the law with the insertion. -/
theorem perturbedChi_eq (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    perturbedChi ε g lam R Q s = rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) := by
  have hμ := isGood_inserted hp hQ hR hs
  rw [rSum_one_eq hμ, perturbedChi, susceptibility, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun x => ENNReal.toReal_ofReal (twoPoint_nonneg' hμ x)

theorem cutChi_eq (hp : IsFlowParam ε g lam) (hR : 0 < R) : cutChi ε g lam R = rSum (cutLaw ε g lam R 0) 1 (wOne 1) := by
  rw [← FlowRunning.cumulantSum_one hp hR, FlowRunning.cumulantSum, rSum]
  exact tsum_congr fun x => (one_mul _).symm

section Insertion

variable (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hQ hd hR hχ

private theorem hasDeriv_chi : HasDerivWithinAt (perturbedChi ε g lam R Q) (dSum ε g lam R Q 1 (wOne 1)) (Ici 0) 0 :=
  (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2.congr (fun _ hs => perturbedChi_eq hp hQ hR hs) (perturbedChi_eq hp hQ hR le_rfl)

theorem insertedChi_eq : insertedChi ε g lam R Q = dSum ε g lam R Q 1 (wOne 1) := (hasDeriv_chi hp hQ hd hR hχ).derivWithin (uniqueDiffWithinAt_Ici 0)

omit hd hχ in
theorem insertedCumulant_nonneg {κ : Type} [Fintype κ] [DecidableEq κ] (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (x : κ → Site) :
    0 ≤ insertedCumulant ε g lam R Q x :=
  MonotoneOn.derivWithin_nonneg fun _ hs _ _ h => inserted_mono hp hQ hR hs h h2 h0 x

omit hp hQ hd hR hχ in
/-- A family with an even number of points is one with the index type `Fin (2n)`. -/
private theorem exists_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (x : κ → Site) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ e : Fin (2 * n) ≃ κ, ∀ μ : Measure Field, signedCumulant μ (x ∘ e) = signedCumulant μ x := by
  obtain ⟨n, hn⟩ := h2
  refine ⟨n, by omega, (Fintype.equivFinOfCardEq (by omega)).symm, fun μ => FlowEquations.signedCumulant_comp_equiv μ _ x⟩

theorem insertionSeriesConverge : InsertionSeriesConverge ε g lam R Q := by
  have hs1 := hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)
  refine ⟨?_, (hasDeriv_chi hp hQ hd hR hχ).differentiableWithinAt, (shapeSeries ε g lam R hp hR hχ).chi_pos, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, eventually_summable hp hQ hd hR hχ le_rfl (isSlow_one 1)] with s hs h1
    refine ⟨lawExists_inserted hp hQ hR hs, ?_⟩
    have hμ := isGood_inserted hp hQ hR hs
    rw [susceptibility]
    exact (summable_twoPoint hμ h1).tsum_ofReal_lt_top
  · intro κ _ _ x h2 h0
    obtain ⟨n, hn, e, he⟩ := exists_reindex h2 h0 x
    refine ⟨?_, insertedCumulant_nonneg hp hQ hR h2 h0 x⟩
    have h := ((hasDerivWithinAt_cumulant hp hQ hd hR hχ hn).1 (x ∘ e)).differentiableWithinAt
    simpa only [he] using h
  · exact fun n hn => (hasDerivWithinAt_cumulant hp hQ hd hR hχ hn).2
  · rw [insertedChi_eq hp hQ hd hR hχ, dSum, ← pinnedEquiv.tsum_eq]
    exact tsum_congr fun x => one_mul _
  · intro n hn
    have h := (hasDerivWithinAt_rSum hp hQ hd hR hχ (hn.trans n.le_succ) (isSlow_one (n + 1))).1
    have h1 : Summable fun t : PinnedFamily Site (2 * n) × Site × Site => insertedCumulant ε g lam R Q (attachSite (attachSite t.1.1 t.2.1) t.2.2) := by
      refine ((attachEquiv hn).summable_iff.2 h).congr fun t => (one_mul (insertedCumulant ε g lam R Q (attachEquiv hn t).1)).trans ?_
      exact insertedCumulant_comp_equiv (lastTwo n) (attachSite (attachSite t.1.1 t.2.1) t.2.2)
    have h2 (t : PinnedFamily Site (2 * n) × Site × Site) : 0 ≤ insertedCumulant ε g lam R Q (attachSite (attachSite t.1.1 t.2.1) t.2.2) :=
      insertedCumulant_nonneg hp hQ hR (by simp [Nat.even_add_one]) (by simp) _
    exact .of_nonneg_of_le (fun t => mul_nonneg (FlowRunning.smoothingKernel_nonneg R _) (h2 t))
      (fun t => mul_le_of_le_one_left (h2 t) (Kernels.heatKernel_le_one (sq_nonneg R) _)) h1

end Insertion

/-! ### Positivity -/

section Positive

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hR hχ

omit hχ in
private theorem inequalities : CorrelationInequalitiesHold (cutLaw ε g lam R 0) :=
  (freeStateInequalities g (-lam) _ hp.2.2 (FlowSeries.isInteractionKernel_cutKernel ⟨hp.1, hp.2.1.trans (by norm_num)⟩ lam hR)).2

omit hχ in
private theorem twoPoint_le_zero (x : Site) : twoPoint (cutLaw ε g lam R 0) x ≤ twoPoint (cutLaw ε g lam R 0) 0 := by
  have hi (y : Site) : Integrable (fun φ : Field => φ y * φ y) (cutLaw ε g lam R 0) := by
    simpa only [Fin.prod_univ_two] using FreeInequalities.integrable_prod (inequalities hp hR).expMoments (Finset.univ : Finset (Fin 2)) (fun _ => y)
  have hx : ∫ φ : Field, φ x * φ x ∂cutLaw ε g lam R 0 = twoPoint (cutLaw ε g lam R 0) 0 := by
    have h := FlowRunning.pairMoment_cut hp hR x x
    rwa [sub_self] at h
  have hm : Integrable (fun φ : Field => φ 0 * φ x) (cutLaw ε g lam R 0) := by
    simpa [Fin.prod_univ_two] using FreeInequalities.integrable_prod (inequalities hp hR).expMoments (Finset.univ : Finset (Fin 2)) ![0, x]
  have h1 : twoPoint (cutLaw ε g lam R 0) x ≤ ∫ φ : Field, (1 / 2 * (φ 0 * φ 0) + 1 / 2 * (φ x * φ x)) ∂cutLaw ε g lam R 0 :=
    integral_mono hm (((hi 0).const_mul _).add ((hi x).const_mul _)) fun φ => by
      change φ 0 * φ x ≤ 1 / 2 * (φ 0 * φ 0) + 1 / 2 * (φ x * φ x)
      linarith [mul_self_nonneg (φ 0 - φ x)]
  rw [integral_add ((hi 0).const_mul _) ((hi x).const_mul _), integral_const_mul, integral_const_mul, hx] at h1
  change _ ≤ 1 / 2 * twoPoint (cutLaw ε g lam R 0) 0 + _ at h1
  linarith

/-- `G(x) < G(0)` for some `x`. -/
private theorem exists_lt : ∃ x : Site, twoPoint (cutLaw ε g lam R 0) x < twoPoint (cutLaw ε g lam R 0) 0 := by
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  have hs := summable_twoPoint hμ hc.one
  have h0 : 0 < twoPoint (cutLaw ε g lam R 0) 0 := by
    by_contra h
    have h1 (x : Site) : twoPoint (cutLaw ε g lam R 0) x = 0 := le_antisymm ((twoPoint_le_zero hp hR x).trans (not_lt.1 h)) (twoPoint_nonneg' hμ x)
    have h2 := (shapeSeries ε g lam R hp hR hχ).chi_pos
    rw [cutChi_eq hp hR, rSum_one_eq hμ] at h2
    simp [h1] at h2
  exact (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds h0)).exists

omit hχ in
/-- `V₂(0,x,0,x) ≤ 2 G(x)²`. -/
private theorem cumulant_diag (x : Site) :
    signedCumulant (cutLaw ε g lam R 0) (![0, x, 0, x] : Fin 4 → Site) ≤ 2 * twoPoint (cutLaw ε g lam R 0) x ^ 2 := by
  have h := ((inequalities hp hR).lebowitz ![0, 0, x, x]).2
  have h1 := FlowEquations.signedCumulant_comp_equiv (cutLaw ε g lam R 0) (Equiv.swap (1 : Fin 4) 2) ![0, 0, x, x]
  have h2 : (![0, 0, x, x] : Fin 4 → Site) ∘ Equiv.swap (1 : Fin 4) 2 = ![0, x, 0, x] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [h2] at h1
  rw [h1]
  refine h.trans_eq ?_
  change pairMoment _ 0 x * pairMoment _ 0 x + pairMoment _ 0 x * pairMoment _ 0 x = _
  rw [FlowRunning.pairMoment_cut hp hR, sub_zero]
  ring

theorem insertedChi_pos (hr : 0 < r) : 0 < insertedChi ε g lam R (flowKernel ε r) := by
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  rw [insertedChi_eq hp hQ hd hR hχ]
  obtain ⟨x, hx⟩ := exists_lt hp hR hχ
  have h0 (y : PinnedFamily Site (2 * 1)) : 0 ≤ wOne 1 y.1 * insertedCumulant ε g lam R (flowKernel ε r) y.1 :=
    mul_nonneg zero_le_one (insertedCumulant_nonneg hp hQ hR (by simp) (by simp) _)
  refine (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).1.tsum_pos h0 (pinnedEquiv x) (mul_pos one_pos ?_)
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  obtain ⟨h1, h2, -⟩ := hasSum_insertionDeriv hw hd hR hR₂.le ⟨le_rfl, hs₁.le⟩ le_rfl (isSlow_one 1) (Or.inl rfl)
  rw [insertedLaw_zero] at h1 h2
  have h3 := (h1.sub h2).prod_factor (pinnedEquiv x)
  have hF (z : Site) : 0 < flowKernel ε r z :=
    mul_pos (FlowSeries.flowFactor_pos ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hr) (Kernels.heatKernel_pos (pow_pos hr 2) z)
  have h4 : Summable fun p : Site × Site => flowKernel ε r (p.1 - p.2) * (insertionPairs (cutLaw ε g lam R 0) (pinnedEquiv x).1 p.1 p.2 -
      signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite (pinnedEquiv x).1 p.1) p.2)) :=
    h3.congr fun p => by
      simp only [wOne]
      ring
  rw [(dSum_eq (W := wOne 1) hp hQ hd hR hχ le_rfl).1, insertionDeriv]
  refine mul_pos (by norm_num) (h4.tsum_pos (fun p => mul_nonneg (hF _).le (sub_nonneg.2 (FlowRunning.cumulant_four_le hp hR _ p.1 p.2))) (0, x) (mul_pos (hF _) (sub_pos.2 ?_)))
  refine (FlowRunning.cumulant_four _ _ 0 x).trans_lt ((cumulant_diag hp hR x).trans_lt ?_)
  rw [FlowRunning.insertionPairs_two hp hR]
  change _ < pairMoment _ 0 0 * pairMoment _ x x + pairMoment _ x 0 * pairMoment _ 0 x
  simp only [FlowRunning.pairMoment_cut hp hR, sub_self, sub_zero]
  have h5 : twoPoint (cutLaw ε g lam R 0) (0 - x) = twoPoint (cutLaw ε g lam R 0) x := by
    rw [← FlowRunning.pairMoment_cut hp hR, pairMoment, ← sub_zero x, ← FlowRunning.pairMoment_cut hp hR, pairMoment, sub_zero]
    exact integral_congr_ae (.of_forall fun φ => mul_comm _ _)
  rw [h5]
  nlinarith [twoPoint_nonneg' (converge_cut hp hR hχ).1 x]

/-- `θ_{r,r} = α y_r - ρ_r`. -/
theorem response_self : response ε g lam R R = alphaExp ε * runningMass ε g lam R - massLoop ε g lam R := by
  have hX := (shapeSeries ε g lam R hp hR hχ).chi_pos
  have hl : loopSum ε g lam R 1 = rSum (cutLaw ε g lam R 0) 2 (wKer R) := by
    rw [loopSum, rSum, ← (attachEquiv le_rfl).tsum_eq]
    exact tsum_congr fun t => by rw [wKer_attach, signedCumulant_attach]
  rw [response, insertedChi_eq hp (isInsertion_flowKernel hp hR) (decays_flowKernel hp hR) hR hχ, start_chi hp hR hχ, ← cutChi_eq hp hR, massLoop, runningMass, hl]
  field_simp

end Positive

end InsertionResponse

open InsertionResponse

/-- **The derivatives of an insertion** (lines 2300 and 2339). -/
theorem insertionDerivatives : Phi44Eps.InsertionDerivatives.Stmt := by
  intro ε hε g lam hgb r R hr hR hχ
  have hp : IsFlowParam ε g lam := ⟨hε.1, hε.2, hgb⟩
  refine ⟨insertionSeriesConverge hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hR hχ, insertedChi_pos hp hR hχ hr, ?_⟩
  rintro rfl
  refine ⟨response_self hp hR hχ, fun κ _ _ x h2 h0 => ?_⟩
  obtain ⟨n, hn, e, he⟩ := exists_reindex h2 h0 x
  have h := flowEquationLength ε g lam r hp hR hχ n hn (x ∘ e)
  rw [← (dSum_eq (W := wOne n) hp (isInsertion_flowKernel hp hR) (decays_flowKernel hp hR) hR hχ hn).1] at h
  simpa only [he, insertedCumulant] using h

end Phi44Eps.Proofs
