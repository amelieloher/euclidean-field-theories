module

public import SigmaModel.Proofs.Loc.History.Restriction
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Lift.ResampleCoupled.Transport
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! The forward step of the coupled histories (L3826, L3830, L3844). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n : ℕ} [IsProbabilityMeasure (sphUnif n)]
  (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

/-- The forward transition of the history, as a measurable probability kernel. -/
@[expose] noncomputable def forwardStep (i : ℕ) :
    Kernel (Config (X.Grp i) n) (Config (X.Grp (i + 1)) n) := by
  let : IsProbabilityMeasure (productUnif (X.Grp (i + 1)) n) := by
    unfold productUnif
    infer_instance
  exact (Kernel.const _ (productUnif (X.Grp (i + 1)) n)).withDensity
    (fun q V => ENNReal.ofReal (X.locTransition g b i q V))

theorem forwardStep_apply (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hr : (g i).IsRegular A ∧ 0 < b i) (q : Config (X.Grp i) n) :
    forwardStep X g b i q =
      (productUnif (X.Grp (i + 1)) n).withDensity
        (fun V => ENNReal.ofReal (X.locTransition g b i q V)) := by
  let : IsProbabilityMeasure (productUnif (X.Grp (i + 1)) n) := by
    unfold productUnif
    infer_instance
  rw [forwardStep, Kernel.withDensity_apply _ (LocHistoryProof.transition_continuous
    (n := n) X g b BlockKernel.proof A hn i hr.1 hr.2).measurable.ennreal_ofReal,
    Kernel.const_apply]

theorem forwardStep_markov (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hr : (g i).IsRegular A ∧ 0 < b i) :
    IsMarkovKernel (forwardStep (n := n) X g b i) := by
  constructor
  intro q
  constructor
  rw [forwardStep_apply X g b A hn i hr, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, LocHistoryProof.transition_lintegral X g b BlockKernel.proof A hn
      i hr.1 hr.2]

/-- Map the coupled prefix and the new pair of configurations to the appended histories. -/
@[expose] def appendPair (j : ℕ) (p : (X.LocHistory j n × X.LocHistory j n) ×
    (Config (X.Grp (j + 1)) n × Config (X.Grp (j + 1)) n)) :
    X.LocHistory (j + 1) n × X.LocHistory (j + 1) n :=
  (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2)

omit [IsProbabilityMeasure (sphUnif n)] in
theorem measurable_appendPair (j : ℕ) : Measurable (appendPair (n := n) X j) :=
  ((LocHistoryProof.measurable_snoc X).comp (measurable_fst.fst.prodMk
    measurable_snd.fst)).prodMk
    ((LocHistoryProof.measurable_snoc X).comp (measurable_fst.snd.prodMk measurable_snd.snd))

/-- The last level of each of the two prefixes. -/
@[expose] def lastPair (j : ℕ) (p : X.LocHistory j n × X.LocHistory j n) :
    Config (X.Grp j) n × Config (X.Grp j) n :=
  (p.1 (Fin.last j), p.2 (Fin.last j))

omit [IsProbabilityMeasure (sphUnif n)] in
theorem measurable_lastPair (j : ℕ) : Measurable (lastPair (n := n) X j) :=
  ((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)

/-- Adjoin one coupled transition to a prefix law. -/
@[expose] noncomputable def appendLaw (j : ℕ)
    (ν : Measure (X.LocHistory j n × X.LocHistory j n))
    (κ : Kernel (Config (X.Grp j) n × Config (X.Grp j) n)
      (Config (X.Grp (j + 1)) n × Config (X.Grp (j + 1)) n)) :
    Measure (X.LocHistory (j + 1) n × X.LocHistory (j + 1) n) :=
  (ν ⊗ₘ κ.comap (lastPair X j) (measurable_lastPair X j)).map (appendPair X j)

theorem history_append (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ) (j : ℕ)
    (hr : ∀ k < j + 1, (g k).IsRegular A ∧ 0 < b k) :
    ((X.locHistoryLaw (n := n) g b β j) ⊗ₘ
      (forwardStep X g b j).comap (fun p : X.LocHistory j n => p (Fin.last j))
        (measurable_pi_apply _)).map (fun z => Fin.snoc z.1 z.2) =
      X.locHistoryLaw g b β (j + 1) := by
  let : IsFiniteMeasure (X.locHistoryLaw (n := n) g b β j) :=
    LocHistoryProof.history_finite X g b β BlockKernel.proof A hn (fun k hk => hr k (by omega))
  let : IsMarkovKernel (forwardStep (n := n) X g b j) :=
    forwardStep_markov X g b A hn j (hr j (by omega))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (LocHistoryProof.measurable_snoc X)]
  have hm : Measurable (fun z : X.LocHistory j n × Config (X.Grp (j + 1)) n =>
      F (Fin.snoc z.1 z.2)) := hF.comp (LocHistoryProof.measurable_snoc X)
  rw [Measure.lintegral_compProd hm, LocHistoryProof.lintegral_history_succ
    X g b β BlockKernel.proof A hn hr F hF]
  refine lintegral_congr fun p => ?_
  rw [Kernel.comap_apply, forwardStep_apply X g b A hn j (hr j (by omega)),
    lintegral_withDensity_eq_lintegral_mul]
  · rfl
  · exact ((LocHistoryProof.transition_continuous X g b BlockKernel.proof A hn j
      (hr j (by omega)).1 (hr j (by omega)).2).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  · exact hm.comp (measurable_const.prodMk measurable_id)

section Marginals

variable {j : ℕ}
  {ν : Measure (X.LocHistory j n × X.LocHistory j n)} [IsFiniteMeasure ν]
  {κ : Kernel (Config (X.Grp j) n × Config (X.Grp j) n)
    (Config (X.Grp (j + 1)) n × Config (X.Grp (j + 1)) n)}
  [IsMarkovKernel κ] [IsMarkovKernel (forwardStep (n := n) X g b j)]

theorem appendLaw_fst
    (h : ∀ q, (κ q).map Prod.fst = forwardStep X g b j q.1) :
    (appendLaw X j ν κ).map Prod.fst =
      ((ν.map Prod.fst) ⊗ₘ (forwardStep X g b j).comap
        (fun p : X.LocHistory j n => p (Fin.last j)) (measurable_pi_apply _)).map
          (fun z => Fin.snoc z.1 z.2) := by
  unfold appendLaw
  rw [Measure.map_map measurable_fst (measurable_appendPair X j)]
  have he := map_compProd_of_map ν (κ.comap (lastPair X j) (measurable_lastPair X j))
    ((forwardStep X g b j).comap (fun p : X.LocHistory j n => p (Fin.last j))
      (measurable_pi_apply _)) Prod.fst Prod.fst measurable_fst measurable_fst
      (fun v => by simp only [Kernel.comap_apply]; exact h (lastPair X j v))
  rw [← he, Measure.map_map (LocHistoryProof.measurable_snoc X)
    (measurable_fst.fst.prodMk measurable_snd.fst)]
  rfl

theorem appendLaw_snd
    (h : ∀ q, (κ q).map Prod.snd = forwardStep X g b j q.2) :
    (appendLaw X j ν κ).map Prod.snd =
      ((ν.map Prod.snd) ⊗ₘ (forwardStep X g b j).comap
        (fun p : X.LocHistory j n => p (Fin.last j)) (measurable_pi_apply _)).map
          (fun z => Fin.snoc z.1 z.2) := by
  unfold appendLaw
  rw [Measure.map_map measurable_snd (measurable_appendPair X j)]
  have he := map_compProd_of_map ν (κ.comap (lastPair X j) (measurable_lastPair X j))
    ((forwardStep X g b j).comap (fun p : X.LocHistory j n => p (Fin.last j))
      (measurable_pi_apply _)) Prod.snd Prod.snd measurable_snd measurable_snd
      (fun v => by simp only [Kernel.comap_apply]; exact h (lastPair X j v))
  rw [← he, Measure.map_map (LocHistoryProof.measurable_snoc X)
    (measurable_fst.snd.prodMk measurable_snd.snd)]
  rfl

/-- The joint law of the first microscopic configuration and the second history. -/
@[expose] def joint (j : ℕ) (v : X.LocHistory j n × X.LocHistory j n) :
    Config (X.Grp 0) n × X.LocHistory j n := (v.1 0, v.2)

omit [IsProbabilityMeasure (sphUnif n)] in
theorem measurable_joint (j : ℕ) : Measurable (joint (n := n) X j) :=
  ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd

/-- Append to the second history while retaining a measurable extra coordinate. -/
@[expose] noncomputable def jointAppend {U : Type*} [MeasurableSpace U] (j : ℕ)
    (μ : Measure (U × X.LocHistory j n)) :
    Measure (U × X.LocHistory (j + 1) n) :=
  (μ ⊗ₘ (forwardStep X g b j).comap (fun p : U × X.LocHistory j n => p.2 (Fin.last j))
      ((measurable_pi_apply _).comp measurable_snd)).map
    (fun z => (z.1.1, Fin.snoc z.1.2 z.2))

theorem appendLaw_joint
    (h : ∀ q, (κ q).map Prod.snd = forwardStep X g b j q.2) :
    (appendLaw X j ν κ).map (joint X (j + 1)) = jointAppend X g b j (ν.map (joint X j)) := by
  unfold appendLaw jointAppend
  rw [Measure.map_map (measurable_joint X _) (measurable_appendPair X _)]
  let η : Kernel (Config (X.Grp 0) n × X.LocHistory j n)
      (Config (X.Grp (j + 1)) n) := (forwardStep X g b j).comap
    (fun p : Config (X.Grp 0) n × X.LocHistory j n => p.2 (Fin.last j))
    ((measurable_pi_apply _).comp measurable_snd)
  have he := map_compProd_of_map ν (κ.comap (lastPair X j) (measurable_lastPair X j))
    η (joint X j) Prod.snd (measurable_joint X _) measurable_snd
      (fun v => by simp only [η, Kernel.comap_apply]; exact h (lastPair X j v))
  change _ = ((ν.map (joint X j)) ⊗ₘ η).map _
  rw [← he]
  have hm : Measurable (fun z : (Config (X.Grp 0) n × X.LocHistory j n) ×
      Config (X.Grp (j + 1)) n =>
        (z.1.1, Fin.snoc (α := fun k : Fin (j + 2) => Config (X.Grp k) n) z.1.2 z.2)) :=
    measurable_fst.fst.prodMk ((LocHistoryProof.measurable_snoc (n := n) X (J := j)).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have hp : Measurable (fun z : (X.LocHistory j n × X.LocHistory j n) ×
      (Config (X.Grp (j + 1)) n × Config (X.Grp (j + 1)) n) =>
      (joint X j z.1, z.2.2)) :=
    ((measurable_joint X j).comp measurable_fst).prodMk measurable_snd.snd
  rw [Measure.map_map hm hp]
  congr 1

end Marginals

end SigmaModel.ResampleCoupled
