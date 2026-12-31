module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Bg.Laws.Tower.Density

/-! Smooth weighted history law for integration by parts at L4691–L4694. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PinIdentity

variable {X : TorusChain} {J n : ℕ}

/-- The history/site reindexing preserves the independent area law. -/
theorem history_area_preserving (hn : 0 < n) :
    MeasurePreserving (X.pinHistory (J := J) (n := n))
      (productUnif (X.PinSite J) n)
      (Measure.pi fun i : Fin (J + 1) => productUnif (X.Grp i) n) := by
  classical
  let E := MeasurableEquiv.piCurry (fun (i : Fin (J + 1)) (_ : X.Grp i) => Sph n)
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : ∀ i : Fin (J + 1), IsProbabilityMeasure (productUnif (X.Grp i) n) :=
    fun _ => by unfold productUnif; infer_instance
  change MeasurePreserving E _ _
  refine ⟨E.measurable, ?_⟩
  apply Measure.ext
  · exact fun s hs => by
      have h := Measure.pi_eq (μ := fun a : X.PinSite J => sphUnif n)
        (μ' := (Measure.pi fun i : Fin (J + 1) => productUnif (X.Grp i) n).map E.symm)
        (fun t ht => ?_)
      have he := congrArg (Measure.map E) h
      rw [Measure.map_map E.measurable E.symm.measurable] at he
      simpa [productUnif] using congrArg (fun μ : Measure (X.LocHistory J n) => μ s) he
      rw [Measure.map_apply E.symm.measurable (MeasurableSet.pi Set.countable_univ
        (fun a _ => ht a))]
      have hset : E.symm ⁻¹' Set.univ.pi t = Set.univ.pi
          (fun i : Fin (J + 1) => Set.univ.pi (fun x : X.Grp i => t ⟨i, x⟩)) := by
        ext q
        simp [E, Set.mem_pi, Set.mem_preimage, Sigma.forall, Sigma.uncurry]
      rw [hset, Measure.pi_pi, Fintype.prod_sigma]
      simp only [productUnif, Measure.pi_pi]

/-- The action in the history divergence is a smooth scalar on the flattened history. -/
theorem historyAction_smooth (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)
    (h0 : PinSmooth (X.locAction (n := n) g b β 0)) :
    PinSmooth (X.pinHistoryAction (J := J) (n := n) g b β) := by
  classical
  obtain ⟨F, hF, he⟩ := h0
  let read (i : Fin (J + 1)) (u : X.PinSite J → Amb n) : X.Grp i → Amb n :=
    fun x => u ⟨i, x⟩
  let D (i : Fin J) (u : X.PinSite J → Amb n) :=
    LocDerivative.ambientTransition X (g i) (b i) i (read i.succ u, read i.castSucc u)
  have hd (i : Fin J) : ContDiff ℝ (↑(⊤ : ℕ∞)) (D i) := by
    apply (LocDerivative.ambientTransition_smooth X BlockKernel.proof hn
      (hr i i.isLt).1 (hr i i.isLt).2 i).comp
    apply ContDiff.prodMk <;> exact contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _
  have hp (i : Fin J) (u : X.PinSite J → Amb n) : 0 < D i u := by
    unfold D LocDerivative.ambientTransition
    exact Finset.prod_pos fun _ _ =>
      LocDerivative.blockKernel_pos (by omega) (hr i i.isLt).1 _ _ _
  refine ⟨fun u => F (read 0 u) - ∑ i : Fin J, Real.log (D i u), ?_, ?_⟩
  · exact (hF.comp (contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _)).sub
      (ContDiff.sum fun i _ => (hd i).log fun u => (hp i u).ne')
  · intro q
    let r : Config (X.Grp 0) n := X.pinHistory q 0
    exact congrArg (fun t => t - ∑ i : Fin J, Real.log (D i (Bg.ambientConfig q))) (he r)

private theorem history_density_eq (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)
    (q : Config (X.PinSite J) n) :
    Real.exp (-X.pinHistoryAction g b β q) =
      X.locDensity g b β 0 (X.pinHistory q 0) *
        ∏ i : Fin J, X.locTransition g b i (X.pinHistory q i.castSucc)
          (X.pinHistory q i.succ) := by
  obtain ⟨_, hp0, _⟩ := LocHistoryProof.density_zero (n := n) X g b β (by omega)
  simp only [TorusChain.pinHistoryAction, TorusChain.locAction, neg_sub, sub_neg_eq_add]
  let q0 : Config (X.Grp 0) n := X.pinHistory q 0
  let d0 := X.locDensity g b β 0 q0
  let d (i : Fin J) := X.locTransition g b i (X.pinHistory q i.castSucc)
    (X.pinHistory q i.succ)
  change Real.exp ((∑ i : Fin J, Real.log (d i)) + Real.log d0) =
    d0 * ∏ i : Fin J, d i
  rw [add_comm, Real.exp_add, Real.exp_log (hp0 q0), Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun i _ => Real.exp_log
    (LocHistoryProof.transition_pos X g b BlockKernel.proof K hn i
      (hr i i.isLt).1 (hr i i.isLt).2 _ _)

private theorem history_density_measurable (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)
    (h0 : PinSmooth (X.locAction (n := n) g b β 0)) :
    Measurable (fun q : X.LocHistory J n => ENNReal.ofReal
      (X.locDensity g b β 0 (q 0) *
        ∏ i : Fin J, X.locTransition g b i (q i.castSucc) (q i.succ))) := by
  obtain ⟨F, hF, he⟩ := historyAction_smooth g b β hn K hr h0
  have hC : Continuous (fun q : X.LocHistory J n => Bg.ambientConfig (X.pinConfig q)) := by
    unfold Bg.ambientConfig TorusChain.pinConfig
    fun_prop
  have hm : Measurable (fun q : X.LocHistory J n =>
      ENNReal.ofReal (Real.exp (-F (Bg.ambientConfig (X.pinConfig q))))) :=
    (Real.continuous_exp.comp (hF.continuous.comp hC).neg).measurable.ennreal_ofReal
  convert hm using 1
  funext q
  rw [he]
  exact (congrArg ENNReal.ofReal (history_density_eq g b β hn K hr (X.pinConfig q))).symm

/-- Flattened weighted area is carried by unflattening to the history law. -/
theorem history_law_preserving (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (hr : ∀ i < J, (g i).IsRegular K ∧ 0 < b i)
    (h0 : PinSmooth (X.locAction (n := n) g b β 0)) :
    MeasurePreserving (X.pinHistory (J := J) (n := n))
      ((productUnif (X.PinSite J) n).withDensity fun q =>
        ENNReal.ofReal (Real.exp (-X.pinHistoryAction g b β q)))
      (X.locHistoryLaw g b β J) := by
  have hp := history_area_preserving (X := X) (J := J) (n := n) (by omega)
  refine ⟨hp.measurable, ?_⟩
  have hm := history_density_measurable (X := X) (J := J) (n := n) g b β hn K hr h0
  have h := Bg.LawTower.map_withDensity_comp hp hm
  rw [show (fun q => ENNReal.ofReal (Real.exp (-X.pinHistoryAction g b β q))) =
    (fun q : X.LocHistory J n => ENNReal.ofReal
      (X.locDensity g b β 0 (q 0) *
        ∏ i : Fin J, X.locTransition g b i (q i.castSucc) (q i.succ))) ∘ X.pinHistory
    from funext fun q => congrArg ENNReal.ofReal (history_density_eq g b β hn K hr q)]
  exact h

end SigmaModel.PinIdentity
