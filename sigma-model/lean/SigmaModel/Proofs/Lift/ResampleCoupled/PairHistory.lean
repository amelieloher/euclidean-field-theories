module

public import SigmaModel.Proofs.Lift.ResampleCoupled.WeakPair
public import SigmaModel.Proofs.Lift.ResampleCoupled.StepBounds

/-! Marginal laws under the iteration of the resampling couplings, L3826–L3844. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)]

/-- Common history setup, with a reference law for the bottom pair. -/
structure HistorySetup (n J : ℕ) (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (A : ℕ → ℝ) where
  hn : 3 ≤ n
  compatible : X.IsCompatible g J
  regular : ∀ j < J, (g j).IsRegular A ∧ 0 < b j
  bottom : Measure (Config (X.Grp 0) n × Config (X.Grp 0) n)
  bottomFinite : IsFiniteMeasure bottom
  future : ∀ j, j ≤ J → Kernel (Config (X.Grp 0) n) (Future (n := n) X j)
  futureMarkov : ∀ j hj, IsMarkovKernel (future j hj)
  futureEq : ∀ j hj q, future j hj q = X.liftFutureLaw g b q

attribute [instance] HistorySetup.bottomFinite HistorySetup.futureMarkov

namespace HistorySetup

variable (H : HistorySetup n J X g b β A)

@[expose] noncomputable def ref (j : ℕ) (hj : j ≤ J) :
    Measure (Config (X.Grp 0) n × X.LocHistory j n) :=
  reference X j H.bottom (H.future j hj)

instance (j : ℕ) (hj : j ≤ J) : IsFiniteMeasure (H.ref j hj) := by
  unfold ref reference
  infer_instance

include H in
omit [IsProbabilityMeasure (sphUnif n)] in
theorem law_probability (j : ℕ) (hj : j ≤ J) :
    IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β j) :=
  (LocHistoryMarginals.proof n H.hn g A b β j X
    (fun k hk => H.compatible k (hk.trans_le hj))
    (fun k hk => H.regular k (hk.trans_le hj))).1

theorem ref_succ (j : ℕ) (hj : j < J) :
    jointAppend X g b j (H.ref j hj.le) = H.ref (j + 1) (by omega) :=
  reference_succ X g b A (by have := H.hn; omega) j
    (fun i hi => H.regular i (by omega)) H.bottom _ _
    (H.futureEq j hj.le) (H.futureEq (j+1) (by omega))

theorem ref_restrict {j k : ℕ} (hj : j ≤ k) (hk : k ≤ J) :
    (H.ref k hk).map (fun z => (z.1, restrictHistory X hj z.2)) =
      H.ref j (hj.trans hk) := by
  induction k, hj using Nat.le_induction with
  | base =>
    have hm : (fun z : Config (X.Grp 0) n × X.LocHistory j n =>
        (z.1, restrictHistory X (le_refl j) z.2)) = id := rfl
    rw [hm, Measure.map_id]
  | succ k hj ih =>
    have hk' : k ≤ J := by omega
    have he := reference_drop X g b A (by have := H.hn; omega) k
      (fun i hi => H.regular i (by omega)) H.bottom (H.future k hk')
      (H.future (k+1) hk) (H.futureEq k hk') (H.futureEq (k+1) hk)
    change (H.ref (k+1) hk).map (fun z => (z.1, restrictHistory X (Nat.le_succ k) z.2)) =
      H.ref k hk' at he
    have h1 : Measurable (fun z : Config (X.Grp 0) n × X.LocHistory k n =>
        (z.1, restrictHistory X hj z.2)) :=
      measurable_fst.prodMk ((measurable_prefix X hj).comp measurable_snd)
    have h2 : Measurable (fun z : Config (X.Grp 0) n × X.LocHistory (k+1) n =>
        (z.1, restrictHistory X (Nat.le_succ k) z.2)) :=
      measurable_fst.prodMk ((measurable_prefix X _).comp measurable_snd)
    rw [← ih hk', ← he, Measure.map_map h1 h2]
    rfl

end HistorySetup

/-- A pair of histories at an intermediate prefix with the required three projections. -/
structure PairData (H : HistorySetup n J X g b β A) (j : ℕ) (hj : j ≤ J) where
  law : Measure (X.LocHistory j n × X.LocHistory j n)
  fst_eq : law.map Prod.fst = X.locHistoryLaw g b β j
  snd_eq : law.map Prod.snd = X.locHistoryLaw g b β j
  joint_eq : law.map (joint X j) = H.ref j hj

namespace PairData

variable {H : HistorySetup n J X g b β A} {j : ℕ} {hj : j ≤ J}

instance (P : PairData H j hj) : IsProbabilityMeasure P.law := by
  let : IsProbabilityMeasure (P.law.map Prod.fst) :=
    P.fst_eq ▸ H.law_probability j hj
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

/-- Restrict a pair law to an earlier level. -/
@[expose] noncomputable def restrict (P : PairData H j hj) (l : ℕ) (hl : l ≤ j) :
    PairData H l (hl.trans hj) := by
  let f := restrictHistory (n := n) X hl
  let ν := P.law.map (fun z => (f z.1, f z.2))
  have hm : Measurable (fun z : X.LocHistory j n × X.LocHistory j n => (f z.1, f z.2)) :=
    ((measurable_prefix X hl).comp measurable_fst).prodMk
      ((measurable_prefix X hl).comp measurable_snd)
  have hres := LocHistoryRestriction.proof n H.hn g A b β j X
    (fun k hk => H.compatible k (hk.trans_le hj))
    (fun k hk => H.regular k (hk.trans_le hj)) l hl
  refine ⟨ν, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    change P.law.map (f ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_prefix X hl) measurable_fst, P.fst_eq]
    exact hres
  · rw [Measure.map_map measurable_snd hm]
    change P.law.map (f ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_prefix X hl) measurable_snd, P.snd_eq]
    exact hres
  · rw [Measure.map_map (measurable_joint X l) hm]
    have hJ : Measurable (fun z : Config (X.Grp 0) n × X.LocHistory j n =>
        (z.1, f z.2)) := measurable_fst.prodMk ((measurable_prefix X hl).comp measurable_snd)
    change P.law.map ((fun z => (z.1, f z.2)) ∘ joint X j) = _
    rw [← Measure.map_map hJ (measurable_joint X j), P.joint_eq]
    exact H.ref_restrict hl hj

theorem restrict_apply (P : PairData H j hj) (l : ℕ) (hl : l ≤ j) :
    (P.restrict l hl).law = P.law.map
      (fun z => (restrictHistory X hl z.1, restrictHistory X hl z.2)) := rfl

/-- Adjoin the chosen block coupling to a pair law. -/
@[expose] noncomputable def append (P : PairData H j hj) (h : j < J)
    (K : BlockCoupling n (g j) (b j)) : PairData H (j+1) (by omega) := by
  let : IsMarkovKernel (forwardStep (n := n) X g b j) :=
    forwardStep_markov X g b A (by have := H.hn; omega) j (H.regular j h)
  let κ := coupledTransition X (g j) j K.kernel
  let hr := H.regular j h
  have h1 (q : Config (X.Grp j) n × Config (X.Grp j) n) :
      (κ q).map Prod.fst = forwardStep X g b j q.1 := by
    dsimp only [κ]
    rw [coupledTransition_fst]
    simp_rw [K.fst_eq]
    rw [productBlockLaw X j g b A (by have := H.hn; omega) hr.1 hr.2,
      forwardStep_apply X g b A (by have := H.hn; omega) j hr]
  have h2 (q : Config (X.Grp j) n × Config (X.Grp j) n) :
      (κ q).map Prod.snd = forwardStep X g b j q.2 := by
    dsimp only [κ]
    rw [coupledTransition_snd]
    simp_rw [K.snd_eq]
    rw [productBlockLaw X j g b A (by have := H.hn; omega) hr.1 hr.2,
      forwardStep_apply X g b A (by have := H.hn; omega) j hr]
  refine ⟨appendLaw X j P.law κ, ?_, ?_, ?_⟩
  · rw [appendLaw_fst X g b h1, P.fst_eq]
    exact history_append X g b A (by have := H.hn; omega) β j
      (fun i hi => H.regular i (by omega))
  · rw [appendLaw_snd X g b h2, P.snd_eq]
    exact history_append X g b A (by have := H.hn; omega) β j
      (fun i hi => H.regular i (by omega))
  · rw [appendLaw_joint X g b h2, P.joint_eq]
    exact H.ref_succ j h

theorem append_apply (P : PairData H j hj) (h : j < J) (K : BlockCoupling n (g j) (b j)) :
    (P.append h K).law = appendLaw X j P.law (coupledTransition X (g j) j K.kernel) := rfl

end PairData

end SigmaModel.ResampleCoupled
