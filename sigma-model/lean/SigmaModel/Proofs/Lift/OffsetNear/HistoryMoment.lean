module

public import SigmaModel.Proofs.Lift.OffsetNear.HistoryPair
public import SigmaModel.Proofs.Lift.OffsetNear.Iteration

/-! Recovery of the differentiated lift defects under the regular history law, L4100–L4104. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftOffsetNear

open Bg Classical

/-- The near estimate uses the derivative of the joint density. Its negative divergence is
the reverse defect plus the score of the output marginal. -/
theorem history_word_moment {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : Fin J)
    (hc : X.IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (hU : LiftSmoothKernel U)
    (h : ℕ) (E q a : ℝ) (hb : 2 ≤ b i) (hE : 0 ≤ E) (hq : 1 ≤ q)
    (hbound : ∀ (α : LiftLabel (X.Grp (i.val + 1)) n) (w : List (LiftLabel (X.Grp (i.val + 1)) n)),
      w.length ≤ h + 1 → ∀ x V, |liftAlongWord U w
        (X.liftError g b β i U (Pi.single α 1)) x V| ≤ (b i) ^ E)
    (hdiv : ∀ (α : LiftLabel (X.Grp (i.val + 1)) n) x V,
      |X.liftError g b β i U (Pi.single α 1) x V| +
        |liftBasisDeriv α (X.locAction g b β (i.val + 1)) V| ≤ (b i) ^ E)
    (α : LiftLabel (X.Grp (i.val + 1)) n)
    (hsmall : eLpNorm (fun z : X.LocHistory J n =>
        X.liftError g b β i U (Pi.single α 1) (z i.castSucc) (z i.succ))
        (ENNReal.ofReal q) (X.locHistoryLaw g b β J) ≤
          ENNReal.ofReal ((b i) ^ (-lossExponent E (q * a + E * (q - 1)) h))) :
    ∀ (w : List (LiftLabel (X.Grp (i.val + 1)) n)), w.length = h →
      eLpNorm (fun z : X.LocHistory J n => liftAlongWord U w
        (X.liftError g b β i U (Pi.single α 1)) (z i.castSucc) (z i.succ))
        (ENNReal.ofReal q) (X.locHistoryLaw g b β J) ≤ ENNReal.ofReal ((b i) ^ (-a)) := by
  obtain ⟨M⟩ := ambientLift_exists hU
  obtain ⟨D, hD, heD⟩ := jointAction_smooth (by omega : 2 ≤ n) X g A b β i
    (fun k hk => hr k (hk.trans_lt i.isLt))
  obtain ⟨G, hG, heG⟩ := action_smooth (by omega : 2 ≤ n) X g A b β (i.val + 1)
    (fun k hk => hr k (by omega))
  let R (v : Joint (X.Grp i) (X.Grp (i.val + 1)) n) := D v - G (v ∘ Sum.inl)
  have hR : ContDiff ℝ (⊤ : ENat) R := hD.sub (hG.comp (contDiff_pi.mpr fun _ => by fun_prop))
  have heR (x V) : R (ambientConfig (Sum.elim V x)) = X.liftReverseAction g b β i x V := by
    change D (ambientConfig (Sum.elim V x)) - G (ambientConfig V) = _
    rw [heD, heG]
    rfl
  let f := M.div α R
  have hf := M.div_smooth α hR
  have hef (x V) : f (ambientConfig (Sum.elim V x)) =
      X.liftError g b β i U (Pi.single α 1) x V :=
    M.div_trace α hR heR x V
  let I := X.Grp (i.val + 1) ⊕ X.Grp i
  let μ := (productUnif I n).withDensity (fun v => ENNReal.ofReal (Real.exp (-D (ambientConfig v))))
  let ν := X.locHistoryLaw (n := n) g b β J
  let read (z : X.LocHistory J n) : Config I n := Sum.elim (z i.succ) (z i.castSucc)
  have hpres : MeasurePreserving read ν μ :=
    history_pair_measurePreserving hn X g A b β hc hr i D hD.continuous heD
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  let : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [← hpres.map_eq, Measure.map_apply hpres.measurable MeasurableSet.univ]
    simp
  have htr (w : List (LiftLabel (X.Grp (i.val + 1)) n)) (x V) :
      M.alongWord w f (ambientConfig (Sum.elim V x)) =
        liftAlongWord U w (X.liftError g b β i U (Pi.single α 1)) x V :=
    M.alongWord_trace w hf hef x V
  have hpoint (w : List (LiftLabel (X.Grp (i.val + 1)) n)) (hw : w.length ≤ h + 1)
      (v : Config I n) : |M.alongWord w f (ambientConfig v)| ≤ b i ^ E := by
    have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext j; cases j <;> rfl
    rw [← hv, htr]
    exact hbound α w hw _ _
  have hd (a : LiftLabel (X.Grp (i.val + 1)) n) (v : Config I n) :
      |M.div a D (ambientConfig v)| ≤ b i ^ E := by
    have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext j; cases j <;> rfl
    rw [← hv, M.div_sub_output a D hD G hG, M.div_trace a hR heR]
    simp_rw [heG]
    exact (abs_add_le _ _).trans (hdiv a _ _)
  have htransport (w : List (LiftLabel (X.Grp (i.val + 1)) n)) (p : ℝ≥0∞) :
      eLpNorm (fun v : Config I n => M.alongWord w f (ambientConfig v)) p μ =
        eLpNorm (fun z : X.LocHistory J n => liftAlongWord U w
          (X.liftError g b β i U (Pi.single α 1)) (z i.castSucc) (z i.succ)) p ν := by
    have hm : Measurable (fun v : Config I n => M.alongWord w f (ambientConfig v)) :=
      ((M.alongWord_smooth w hf).continuous.comp
        LocDerivative.ambientConfig_continuous).measurable
    rw [← hpres.map_eq, eLpNorm_map_measure hm.aestronglyMeasurable hpres.measurable.aemeasurable]
    simp only [Function.comp_def, read, htr]
  have hm : Measurable (fun v : Config I n => f (ambientConfig v)) :=
    (hf.continuous.comp LocDerivative.ambientConfig_continuous).measurable
  have hmem : MemLp (fun v : Config I n => f (ambientConfig v)) 1 μ :=
    MemLp.of_bound hm.aestronglyMeasurable (b i ^ E) (ae_of_all _ fun v => by
      simpa only [M.alongWord_nil, Real.norm_eq_abs] using hpoint [] (by simp) v)
  have hsmall' : eLpNorm (fun v : Config I n => f (ambientConfig v)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((b i) ^ (-lossExponent E (q * a + E * (q - 1)) h)) := by
    simpa only [M.alongWord_nil, liftAlongWord] using
      (htransport [] (ENNReal.ofReal q)).trans_le hsmall
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ)
    (f := fun v : Config I n => f (ambientConfig v))
    (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hq)).trans hsmall'
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) hmem] at h1
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, Real.norm_eq_abs] at h1
  have h1' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  intro w hw
  rw [← htransport]
  exact recover_word_eLpNorm M D f hD hf h (b i) E q a hb hE hq hpoint hd μ rfl h1' w hw

end SigmaModel.LiftOffsetNear
