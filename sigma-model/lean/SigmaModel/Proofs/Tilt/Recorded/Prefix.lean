module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Tilt.Recorded.Chain
import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
import SigmaModel.Proofs.Tilt.Recorded.Forward

/-!
# The spins of the recorded chain have the law of the reference experiment (P2:L4546–4582)

If the records are drawn by kernels `K i` whose images under `u i` are the reverse kernels, then the
chain started at level `k` has the fine prefix law `givenV k` of the reference experiment.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {Z : Fin s.J → Type*} [∀ i, MeasurableSpace (Z i)] [∀ i, Nonempty (Z i)]
  [∀ k, Nonempty (Level s true k)]
  {K : ∀ i : Fin s.J, Kernel (Level s true i.succ) (Z i)} [∀ i, IsMarkovKernel (K i)]
  {u : ∀ i : Fin s.J, Z i → Level s true i.castSucc}

/-- The fine prefix at level `k` of a state of the chain with its draw at level `0`. -/
@[expose] def prefixOf (k : Fin (s.J+1))
    (p : ChainState (Level s true) Z × Level s true 0) : Prefix s true k :=
  (p.2, fun j => p.1.2 j.val)

omit [∀ i, Nonempty (Z i)] [∀ k, Nonempty (Level s true k)] in
theorem measurable_prefixOf (k : Fin (s.J+1)) :
    Measurable (prefixOf (s := s) (Z := Z) k) :=
  measurable_snd.prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.val).comp measurable_fst.snd)

omit [∀ k, Nonempty (Level s true k)] in
theorem measurable_prefix (k : Fin (s.J+1)) :
    Measurable (Run.prefix k : Run s true → Prefix s true k) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun j => CalForwardStage.measurable_v j.val)

theorem prefix_law (hE : E.Valid r) (hu : ∀ i, Measurable (u i))
    (hstep : ∀ i : Fin s.J, ∀ V : Level s true i.succ, V ∈ levelSupport D r.t true i.succ →
      E.reverse.steps i V = (K i V).map (u i))
    (hmarg : ∀ i : Fin s.J,
      E.reverse.steps i ∘ₘ E.P.map (Run.v i.succ) = E.P.map (Run.v i.castSucc))
    (k : Fin (s.J+1)) :
    ∀ᵐ v ∂E.P.map (Run.v k),
      (tailKernel K u E.reverse.initial k v).map (prefixOf k) =
        (E.givenV k v).map (Run.prefix k) := by
  have : ∀ i, MeasurableSingletonClass (Level s true i) := fun i => by
    have := s.levelNeZero hs true i
    infer_instance
  have he := hE
  obtain ⟨_, _, _, hM, _, hlaw, _, _, _, _⟩ := he
  have : IsMarkovKernel E.reverse.initial := hM.2.1
  obtain ⟨_, _, _, hfixed, hinit, hrec, _, _⟩ := hlaw
  have hG : ∀ k, IsMarkovKernel (E.givenV k) := hM.2.2.2.2.2.2.1
  induction k using Fin.induction with
  | zero =>
    filter_upwards [CalForwardStage.ae_levelSupport hE 0] with v hv
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hp : Measurable fun p => g (prefixOf (s := s) (Z := Z) 0 p) :=
      hg.comp (measurable_prefixOf 0)
    let f : Level s true 0 → Prefix s true 0 :=
      fun q => (q, fun j => (atLevel (X := Level s true) (Z := Z) 0 v).2 j.val)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    have hgf : Measurable fun q => g (f q) := hg.comp hf
    have hae : ∀ᵐ z ∂E.givenV 0 v, Run.prefix 0 z = f z.q := by
      filter_upwards [hfixed 0 v hv] with z hz
      refine Prod.ext rfl (funext fun j => ?_)
      obtain ⟨j, hj⟩ := j
      obtain rfl : j = 0 := Fin.le_zero_iff.mp hj
      exact hz.1.trans (atLevel_self (Z := Z) 0 v).symm
    rw [lintegral_map hg (measurable_prefixOf 0),
      lintegral_tailKernel E.reverse.initial hu 0 v hp, lintegral_map hg (measurable_prefix 0),
      lintegral_congr_ae (hae.mono fun z hz => by rw [hz])]
    have hq : Measurable (Run.q : Run s true → Level s true 0) := measurable_fst.fst
    have h0 : below K u (0 : Fin (s.J+1)).val = Kernel.id := rfl
    rw [← lintegral_map hgf hq, hinit v hv, h0, Kernel.id_apply,
      lintegral_dirac' _ (measurable_tail_integrand E.reverse.initial hp), atLevel_self]
    rfl
  | succ i ih =>
    have hsteps : IsMarkovKernel (E.reverse.steps i) := hM.2.2.2.1 i
    have hih : ∀ᵐ w ∂(E.reverse.steps i ∘ₘ E.P.map (Run.v i.succ)),
        (tailKernel K u E.reverse.initial i.castSucc w).map (prefixOf i.castSucc) =
          (E.givenV i.castSucc w).map (Run.prefix i.castSucc) := by
      rw [hmarg i]
      exact ih
    filter_upwards [CalForwardStage.ae_levelSupport hE i.succ, Measure.ae_ae_of_ae_comp hih]
      with V hV hV'
    let a := atLevel (X := Level s true) (Z := Z) i.succ V
    let app : Prefix s true i.castSucc → Prefix s true i.succ := fun p =>
      (p.1, fun j => if h : j.val ≤ i.castSucc then p.2 ⟨j.val,h⟩ else a.2 j.val)
    have happ : Measurable app := by
      refine measurable_fst.prodMk (Measurable.of_eval fun j => ?_)
      split_ifs with h
      · exact (measurable_pi_apply (⟨j.val,h⟩ : {k // k ≤ i.castSucc})).comp measurable_snd
      · exact measurable_const
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hga : Measurable fun p => g (app p) := hg.comp happ
    have hp : Measurable fun p => g (prefixOf (s := s) (Z := Z) i.succ p) :=
      hg.comp (measurable_prefixOf _)
    let Φ : Level s true i.castSucc → ℝ≥0∞ := fun w =>
      ∫⁻ p, g (app (prefixOf i.castSucc p)) ∂tailKernel K u E.reverse.initial i.castSucc w
    have hΦ : Measurable Φ := (hga.comp (measurable_prefixOf _)).lintegral_kernel
    -- the chain side
    have hchain : ∫⁻ p, g (prefixOf i.succ p) ∂tailKernel K u E.reverse.initial i.succ V =
        ∫⁻ w, Φ w ∂E.reverse.steps i V := by
      have hbelow : ∫⁻ x, ∫⁻ q, g (prefixOf i.succ (x,q)) ∂E.reverse.initial (x.2 0)
            ∂below K u i.succ.val a =
          ∫⁻ z, ∫⁻ x, ∫⁻ q, g (prefixOf i.succ (x,q)) ∂E.reverse.initial (x.2 0)
            ∂below K u i.val (setStep u i a z) ∂K i (a.2 i.succ) :=
        lintegral_below_succ (K := K) (u := u) hu i.isLt a
          (measurable_tail_integrand E.reverse.initial hp)
      have ha : a.2 i.succ = V := atLevel_self (Z := Z) i.succ V
      rw [lintegral_tailKernel E.reverse.initial hu i.succ V hp]
      change ∫⁻ x, _ ∂below K u i.succ.val a = _
      rw [hbelow, ha, hstep i V hV]
      refine Eq.trans ?_ (lintegral_map hΦ (hu i)).symm
      refine lintegral_congr fun z => ?_
      set b := atLevel (X := Level s true) (Z := Z) i.castSucc (u i z) with hbdef
      have hb : b.2 i.castSucc = u i z := atLevel_self (Z := Z) i.castSucc (u i z)
      have hset : (setStep u i a z).2 i.castSucc = u i z := by simp [setStep]
      have hm : below K u i.val (setStep u i a z) =
          (below K u i.val b).map (merge i.val (setStep u i a z)) :=
        below_merge hu i.val i.isLt.le _ b (hset.trans hb.symm)
      dsimp only [Φ]
      rw [hm, lintegral_map (measurable_tail_integrand E.reverse.initial hp)
        (measurable_merge _ _)]
      refine Eq.trans ?_ (lintegral_tailKernel E.reverse.initial hu i.castSucc (u i z)
        (f := fun p => g (app (prefixOf i.castSucc p))) (hga.comp (measurable_prefixOf _))).symm
      change _ = ∫⁻ x, ∫⁻ q, g (app (prefixOf i.castSucc (x,q))) ∂E.reverse.initial (x.2 0)
        ∂below K u i.val b
      have h := ae_below_level (K := K) hu i.castSucc b
      rw [hb] at h
      refine lintegral_congr_ae (h.mono fun x hx => ?_)
      have hx' : x.2 i.castSucc = (setStep u i a z).2 i.castSucc := hx.trans hset.symm
      have h0 : (merge i.val (setStep u i a z) x).2 0 = x.2 0 := merge_zero i.castSucc hx'
      dsimp only
      rw [h0]
      refine lintegral_congr fun q => congrArg g (Prod.ext rfl (funext fun j => ?_))
      change (merge i.val (setStep u i a z) x).2 j.val =
        if h : j.val ≤ i.castSucc then x.2 j.val else a.2 j.val
      split_ifs with hj
      · rcases lt_or_eq_of_le hj with hlt | heq
        · have hlt' : j.val.val < i.val := hlt
          simp [merge, hlt']
        · have hn : ¬j.val.val < i.val := by rw [heq]; simp
          simp only [merge, hn, ↓reduceIte]
          rw [heq]
          exact hx'.symm
      · have hj' : i.val < j.val.val := not_le.mp hj
        have hn : ¬j.val.val < i.val := by omega
        have hne : j.val ≠ i.castSucc := fun h => hj h.le
        simp only [merge, hn, ↓reduceIte, setStep]
        exact Function.update_of_ne hne _ _
    -- the reference side
    have href : ∫⁻ z, g (Run.prefix i.succ z) ∂E.givenV i.succ V =
        ∫⁻ w, Φ w ∂E.reverse.steps i V := by
      have hae : ∀ᵐ z ∂E.givenV i.succ V,
          Run.prefix i.succ z = app (Run.prefix i.castSucc z) := by
        filter_upwards [hfixed i.succ V hV] with z hz
        refine Prod.ext rfl (funext fun j => ?_)
        change z.v j.val = if h : j.val ≤ i.castSucc then z.v j.val else a.2 j.val
        split_ifs with hj
        · rfl
        · have e : j.val = i.succ :=
            le_antisymm j.2 (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hj))
          rw [e]
          exact hz.1.trans (atLevel_self (Z := Z) i.succ V).symm
      rw [lintegral_congr_ae (hae.mono fun z hz => by rw [hz]),
        ← lintegral_map hga (measurable_prefix _), hrec i V hV]
      refine (Measure.lintegral_bind (Kernel.aemeasurable _) hga.aemeasurable).trans ?_
      refine lintegral_congr_ae (hV'.mono fun w hw => ?_)
      have e := (Kernel.map_apply (E.givenV i.castSucc) (measurable_prefix _) w).trans hw.symm
      exact (congrArg (fun μ => ∫⁻ x, g (app x) ∂μ) e).trans
        (lintegral_map hga (measurable_prefixOf _))
    rw [lintegral_map hg (measurable_prefixOf _), lintegral_map hg (measurable_prefix _),
      hchain, href]

end SigmaModel.TiltRecordedReference
