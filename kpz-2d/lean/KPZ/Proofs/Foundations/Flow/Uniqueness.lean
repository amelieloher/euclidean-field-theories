module

public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Foundations.Flow.Tools
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness for the integrated KPZ equation

The common noise cancels on rational time intervals. Continuity extends the resulting
equation and the maximum principle applies to the difference, as in
Step 3 of the proof of Proposition 5.1.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval Laplacian Topology

namespace KPZ.Foundations

private noncomputable def drift (c : ℝ) (u : ℝ → Height) (x : Plane) (t : ℝ) : ℝ :=
  (Δ (u t : Plane → ℝ) x + ‖fderiv ℝ (u t) x‖ ^ 2 - c) / 2

private theorem continuousOn_drift (s c : ℝ) (u : ℝ → Height) (x : Plane)
    (hu : ∀ j : ℕ, j ≤ 2 → ContinuousOn
      (fun p : ℝ × Plane => iteratedFDeriv ℝ j (u p.1) p.2) (Ioi s ×ˢ univ)) :
    ContinuousOn (drift c u x) (Ioi s) := by
  have hj (j : ℕ) (h : j ≤ 2) :
      ContinuousOn (fun t => iteratedFDeriv ℝ j (u t) x) (Ioi s) :=
    (hu j h).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ x⟩)
  have hl : ContinuousOn (fun t => Δ (u t : Plane → ℝ) x) (Ioi s) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuousOn_finsetSum _ (fun i _ =>
      ((continuous_eval_const _).comp_continuousOn (hj 2 le_rfl)))
  have hn : ContinuousOn (fun t => ‖fderiv ℝ (u t) x‖) (Ioi s) := by
    simpa only [norm_iteratedFDeriv_one] using (hj 1 (by decide)).norm
  exact ((hl.add (hn.pow 2)).sub continuousOn_const).div_const 2

private theorem difference_deriv {s : ℝ} {D F : ℝ → ℝ}
    (hD : ContinuousOn D (Ici s)) (hF : ContinuousOn F (Ioi s))
    (he : ∀ a q : ℚ, s < (a : ℝ) → (a : ℝ) ≤ q →
      D q = D a + ∫ r in (a : ℝ)..(q : ℝ), F r)
    {t : ℝ} (ht : s < t) : HasDerivAt D (F t) t := by
  obtain ⟨a, hsa, hat⟩ := exists_rat_btwn ht
  let G := fun b : ℝ => D a + ∫ r in (a : ℝ)..b, F r
  have hg (b : ℝ) (hb : (a : ℝ) < b) : HasDerivAt G (F b) b := by
    have hc := hF.continuousAt (isOpen_Ioi.mem_nhds (hsa.trans hb))
    have hI : Icc (a : ℝ) b ⊆ Ioi s := fun _ hx => hsa.trans_le hx.1
    have hi : IntervalIntegrable F volume (a : ℝ) b :=
      (hF.mono hI).intervalIntegrable_of_Icc hb.le
    exact (intervalIntegral.integral_hasDerivAt_right hi
      (hF.stronglyMeasurableAtFilter isOpen_Ioi b (hsa.trans hb)) hc).const_add _
  have hdg (b : ℝ) (hb : (a : ℝ) < b) : D b = G b := by
    let S := Ioi (a : ℝ) ∩ range ((↑) : ℚ → ℝ)
    have hcl : b ∈ closure S :=
      isOpen_Ioi.inter_closure ⟨hb, Rat.denseRange_cast b⟩
    have : NeBot (𝓝[S] b) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hd := hD.continuousAt (Ici_mem_nhds (hsa.trans hb))
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[S] b)
      (hd.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg b hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ∈ S at hz
    obtain ⟨hz, q, rfl⟩ := hz
    exact he a q hsa hz.le
  exact (hg t hat).congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioi.mem_nhds hat] with b hb
    exact hdg b hb)

private noncomputable def transport (u w : Plane → ℝ) (x : Plane) : Plane :=
  (2 : ℝ)⁻¹ • ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ u x) +
    (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ w x))

private theorem drift_sub (c : ℝ) (u w : ℝ → Height) (x : Plane) (t : ℝ)
    (hu : ContDiff ℝ 2 (u t)) (hw : ContDiff ℝ 2 (w t)) :
    drift c u x t - drift c w x t =
      Δ (fun y => u t y - w t y) x / 2 +
        fderiv ℝ (fun y => u t y - w t y) x (transport (u t) (w t) x) := by
  let U := (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (u t) x)
  let W := (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (w t) x)
  have hU : InnerProductSpace.toDual ℝ Plane U = fderiv ℝ (u t) x :=
    (InnerProductSpace.toDual ℝ Plane).apply_symm_apply _
  have hW : InnerProductSpace.toDual ℝ Plane W = fderiv ℝ (w t) x :=
    (InnerProductSpace.toDual ℝ Plane).apply_symm_apply _
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  rw [show (fun y => u t y - w t y) = (u t : Plane → ℝ) - (w t : Plane → ℝ) from rfl,
    hu.contDiffAt.laplacian_sub hw.contDiffAt,
    fderiv_sub (hu.differentiable h2 x) (hw.differentiable h2 x)]
  unfold drift transport
  change _ = _ + (fderiv ℝ (u t) x - fderiv ℝ (w t) x) ((2 : ℝ)⁻¹ • (U + W))
  rw [← hU, ← hW]
  simp only [LinearIsometryEquiv.norm_map, sub_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm W U]
  ring

public theorem flowSolves_partUniqueness : FlowSolves.partUniqueness.Stmt := by
  intro η d v l hd _ hdl hlt Ω _ P _ ξ s h H H' hH hH'
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have he (a q : ℚ) : ∀ᵐ ω ∂P, s < (a : ℝ) → (a : ℝ) ≤ q → ∀ x,
      H q ω x - H' q ω x = H a ω x - H' a ω x +
        (∫ r in (a : ℝ)..(q : ℝ), drift (pairPotential η d v 0) (fun t => H t ω) x r) -
        (∫ r in (a : ℝ)..(q : ℝ), drift (pairPotential η d v 0) (fun t => H' t ω) x r) := by
    by_cases ha : s < (a : ℝ)
    · by_cases haq : (a : ℝ) ≤ q
      · filter_upwards [hH.equation a q ha haq, hH'.equation a q ha haq] with ω e e'
        intro _ _ x
        unfold drift
        rw [e x, e' x]
        ring
      · exact Eventually.of_forall fun _ _ h => (haq h).elim
    · exact Eventually.of_forall fun _ h => (ha h).elim
  have he' := ae_all_iff.mpr (fun a : ℚ => ae_all_iff.mpr (he a))
  filter_upwards [he', hH.periodic, hH'.periodic, hH.initial, hH'.initial,
    hH.continuousOn, hH'.continuousOn, hH.contDiff, hH'.contDiff,
    hH.continuousOn_deriv, hH'.continuousOn_deriv] with ω e p p' i i' hc hc' h2 h2' hj hj'
  let u := fun t => H t ω
  let w := fun t => H' t ω
  let δ := fun t (x : Plane) => u t x - w t x
  have hi : ∀ x, δ s x = 0 := by
    intro x
    change H s ω x - H' s ω x = 0
    rw [i, i', sub_self]
  have hjoint : ContinuousOn (fun z : ℝ × Plane => δ z.1 z.2) (Ici s ×ˢ univ) :=
    (continuous_eval.comp_continuousOn ((hc.comp continuous_fst.continuousOn
      (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn)).sub
    (continuous_eval.comp_continuousOn ((hc'.comp continuous_fst.continuousOn
      (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn))
  intro b hb
  apply ContinuousMap.ext
  intro x
  have hm := maximumPrinciple l hl hlt s b hb δ (fun t => transport (u t) (w t))
    (hjoint.mono (fun _ hz => ⟨hz.1.1, hz.2⟩))
    (fun t ht a ha y => by
      change H t ω (y + a) - H' t ω (y + a) = H t ω y - H' t ω y
      rw [p t ht.1 a ha y, p' t ht.1 a ha y])
    (fun t ht => (h2 t ht.1).sub (h2' t ht.1)) ?_ 0
    (fun y => by rw [hi, abs_zero]) b ⟨hb, le_rfl⟩ x
  · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hm (abs_nonneg _)))
  · intro t ht y
    let A := drift (pairPotential η d v 0) u y
    let B := drift (pairPotential η d v 0) w y
    have hA := continuousOn_drift s (pairPotential η d v 0) u y hj
    have hB := continuousOn_drift s (pairPotential η d v 0) w y hj'
    rw [← drift_sub _ u w y t (h2 t ht.1) (h2' t ht.1)]
    refine difference_deriv
      (((continuous_eval_const y).comp_continuousOn hc).sub
        ((continuous_eval_const y).comp_continuousOn hc'))
      (hA.sub hB) ?_ ht.1
    intro a q ha haq
    have hI : Icc (a : ℝ) (q : ℝ) ⊆ Ioi s := fun _ hz => ha.trans_le hz.1
    change δ q y = δ a y + ∫ r in (a : ℝ)..(q : ℝ), A r - B r
    rw [intervalIntegral.integral_sub
      (hA.mono hI |>.intervalIntegrable_of_Icc haq)
      (hB.mono hI |>.intervalIntegrable_of_Icc haq)]
    calc
      δ q y = δ a y + (∫ r in (a : ℝ)..(q : ℝ), A r) -
          (∫ r in (a : ℝ)..(q : ℝ), B r) := e a q ha haq y
      _ = _ := by ring

end KPZ.Foundations
