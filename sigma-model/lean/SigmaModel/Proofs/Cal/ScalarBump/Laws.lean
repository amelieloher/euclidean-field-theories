module

public import SigmaModel.Proofs.Cal.ScalarBump.Kernels
public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Statements.Cal.Support

/-!
# The laws of the finer levels of the reverse experiment

For `CalScalarBump`; P2:L5016–5018 and P2:L5113–5124: the recursion through the reverse steps,
its symmetries, and the restart from the final level at an intermediate level.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- The reverse steps keep the closed supports. -/
@[expose] def StepSupport (E : Reference D true) (r : Rules) : Prop :=
  ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
    ∀ᵐ W ∂E.reverse.steps k V, W ∈ levelSupport D r.t true k.castSucc

theorem stepSupport_of (h : CalReverseStepSupport.Stmt) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      ∀ E : Reference D true, E.Valid r → StepSupport E r := by
  obtain ⟨H₀, h1, h⟩ := h r hr
  refine ⟨H₀, h1, fun s hs D hH E hE k V hV => ?_⟩
  let := (D.steps true k).order
  have h2 := (h s hs D hH hE.1 true k).1 V hV
  have h3 := hE.2.2.2.2.1.2.1 k V hV
  exact (congrArg (fun m : Measure (Level s true k.castSucc) =>
    m (levelSupport D r.t true k.castSucc)ᶜ) h3).trans h2.2

theorem measurable_field (jt : Target s) : Measurable (jt.field : Run s true → _) := by
  cases jt with
  | none => exact measurable_fst.fst
  | some i => exact (measurable_pi_apply i).comp measurable_fst.snd

theorem measurable_v (k : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := true) k) :=
  (measurable_pi_apply k).comp measurable_fst.snd

theorem measurable_prefix (k : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := true) k) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun j : {j : Fin (s.J+1) // j ≤ k} =>
    (measurable_pi_apply j.val).comp measurable_fst.snd)

theorem measurable_lawMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α (Run s true)) {F : Run s true → β} (hF : Measurable F) :
    Measurable (fun a => (κ a).map F) :=
  (Measure.measurable_map F hF).comp κ.measurable

theorem givenV_prob (hE : E.Valid r) (k : Fin (s.J+1)) (V : Level s true k) :
    IsProbabilityMeasure (E.givenV k V) := by
  have := hE.2.2.2.1.2.2.2.2.2.2.1 k
  infer_instance

theorem steps_prob (hE : E.Valid r) (k : Fin s.J) (V : Level s true k.succ) :
    IsProbabilityMeasure (E.reverse.steps k V) := by
  have := hE.2.2.2.1.2.2.2.1 k
  exact this.isProbabilityMeasure V

theorem givenV_ae (hE : E.Valid r) (k : Fin (s.J+1)) (V : Level s true k)
    (hV : V ∈ levelSupport D r.t true k) :
    ∀ᵐ z ∂E.givenV k V, z.v k = V ∧ ∀ j ≤ k, z.v j ∈ levelSupport D r.t true j :=
  hE.2.2.2.2.2.1.2.2.2.1 k V hV

theorem v_dirac (hE : E.Valid r) (k : Fin (s.J+1)) (V : Level s true k)
    (hV : V ∈ levelSupport D r.t true k) :
    (E.givenV k V).map (Run.v k) = Measure.dirac V := by
  have := givenV_prob hE k V
  have h : (E.givenV k V).map (Run.v k) = (E.givenV k V).map (fun _ => V) :=
    Measure.map_congr ((givenV_ae hE k V hV).mono fun z hz => hz.1)
  rw [h, Measure.map_const, measure_univ, one_smul]

/-- One step of the recursion for any map of the levels up to `k`. -/
theorem law_prefix (hE : E.Valid r) (k : Fin s.J) (V : Level s true k.succ)
    (hV : V ∈ levelSupport D r.t true k.succ) {β : Type*} [MeasurableSpace β]
    {F : Prefix s true k.castSucc → β} (hF : Measurable F) :
    (E.givenV k.succ V).map (fun z => F (Run.prefix k.castSucc z)) =
      (E.reverse.steps k V).bind
        (fun W => (E.givenV k.castSucc W).map (fun z => F (Run.prefix k.castSucc z))) := by
  have hp := measurable_prefix (s := s) k.castSucc
  have h : (E.givenV k.succ V).map (Run.prefix k.castSucc) =
      ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) ∘ₘ E.reverse.steps k V :=
    hE.2.2.2.2.2.1.2.2.2.2.2.1 k V hV
  have h' := congrArg (Measure.map F) h
  rw [Measure.map_map hF hp] at h'
  refine h'.trans ((map_bind_measure _ (Kernel.measurable _) hF).trans ?_)
  congr 1
  funext W
  exact (congrArg (Measure.map F) (Kernel.map_apply _ hp W)).trans (Measure.map_map hF hp)

theorem field_factor (jt : Target s) (k : Fin (s.J+1)) (h : jt.level ≤ k) :
    ∃ F : Prefix s true k → Level s true jt.level, Measurable F ∧
      (jt.field : Run s true → _) = fun z => F (Run.prefix k z) := by
  cases jt with
  | none => exact ⟨fun p => p.1, measurable_fst, rfl⟩
  | some i =>
    exact ⟨fun p => p.2 ⟨i, h⟩, (measurable_pi_apply _).comp measurable_snd, rfl⟩

theorem law_field (hE : E.Valid r) (k : Fin s.J) (V : Level s true k.succ)
    (hV : V ∈ levelSupport D r.t true k.succ) (jt : Target s) (h : jt.level ≤ k.castSucc) :
    (E.givenV k.succ V).map jt.field =
      (E.reverse.steps k V).bind (fun W => (E.givenV k.castSucc W).map jt.field) := by
  obtain ⟨F, hF, hf⟩ := field_factor jt k.castSucc h
  rw [hf]
  exact law_prefix hE k V hV hF

/-- A symmetry of the reverse steps carries the law of every finer field to itself. -/
theorem law_sym (hE : E.Valid r) (hsupp : StepSupport E r) {w : Fin (s.J+1)} (S : Sym E r w)
    (jt : Target s) (l : Fin (s.J+1)) (hl : l ≤ w) (hj : jt.level ≤ l)
    (V : Level s true l) (hV : V ∈ levelSupport D r.t true l) :
    (E.givenV l (S.T l V)).map jt.field =
      ((E.givenV l V).map jt.field).map (S.T jt.level) := by
  have self (m : Fin (s.J+1)) (hm : m ≤ w) (W : Level s true m)
      (hW : W ∈ levelSupport D r.t true m) :
      (E.givenV m (S.T m W)).map (Run.v m) = ((E.givenV m W).map (Run.v m)).map (S.T m) := by
    rw [v_dirac hE m _ (S.supp m hm W hW), v_dirac hE m W hW, Measure.map_dirac' (S.meas m)]
  induction l using Fin.induction with
  | zero =>
    cases jt with
    | none =>
      have h5 := hE.2.2.2.2.2.1.2.2.2.2.1
      exact (h5 _ (S.supp 0 hl V hV)).trans ((S.initial V hV).trans
        (congrArg (fun m => Measure.map (S.T 0) m) (h5 V hV).symm))
    | some i =>
      obtain rfl : i = 0 := Fin.le_zero_iff.1 hj
      exact self 0 hl V hV
  | succ k ih =>
    have hk : k.castSucc ≤ w := (Fin.castSucc_le_succ k).trans hl
    have low (ht : jt.level ≤ k.castSucc) :
        (E.givenV k.succ (S.T k.succ V)).map jt.field =
          ((E.givenV k.succ V).map jt.field).map (S.T jt.level) := by
      have hm := measurable_lawMap (E.givenV k.castSucc) (measurable_field jt)
      refine (law_field hE k _ (S.supp k.succ hl V hV) jt ht).trans ?_
      refine (congrArg (fun m : Measure (Level s true k.castSucc) =>
        m.bind (fun W => (E.givenV k.castSucc W).map jt.field)) (S.step k hl V hV)).trans ?_
      refine (bind_map_measure _ (S.meas _) hm).trans ?_
      refine Eq.trans ?_ (congrArg (Measure.map (S.T jt.level)) (law_field hE k V hV jt ht)).symm
      refine Eq.trans ?_ (map_bind_measure _ hm (S.meas _)).symm
      exact bind_congr_measure _ (hm.comp (S.meas _))
        ((Measure.measurable_map _ (S.meas _)).comp hm)
        ((hsupp k V hV).mono fun W hW => ih hk ht W hW)
    cases jt with
    | none => exact low (Fin.zero_le _)
    | some i =>
      by_cases hi : i = k.succ
      · subst hi
        exact self k.succ hl V hV
      · exact low (Fin.le_castSucc_iff.2 (lt_of_le_of_ne hj hi))

/-- Below `l` the run is the run restarted from its own level `k`. -/
theorem law_restart (hE : E.Valid r) (hsupp : StepSupport E r) (k l : Fin (s.J+1))
    (hkl : k ≤ l) (V : Level s true l) (hV : V ∈ levelSupport D r.t true l) :
    (E.givenV l V).map (Run.prefix k) =
      ((E.givenV l V).map (Run.v k)).bind (fun W => (E.givenV k W).map (Run.prefix k)) := by
  have hp := measurable_prefix (s := s) k
  have hκ := measurable_lawMap (E.givenV k) hp
  have base (W : Level s true k) (hW : W ∈ levelSupport D r.t true k) :
      (E.givenV k W).map (Run.prefix k) =
        ((E.givenV k W).map (Run.v k)).bind (fun W => (E.givenV k W).map (Run.prefix k)) := by
    rw [v_dirac hE k W hW, Measure.dirac_bind hκ]
  induction l using Fin.induction with
  | zero =>
    obtain rfl : k = 0 := Fin.le_zero_iff.1 hkl
    exact base V hV
  | succ m ih =>
    rcases eq_or_lt_of_le hkl with h | h
    · subst h
      exact base V hV
    have hkm : k ≤ m.castSucc := Fin.le_castSucc_iff.2 h
    have hv := measurable_v (s := s) k
    have h1 : (E.givenV m.succ V).map (Run.prefix k) =
        (E.reverse.steps m V).bind (fun W => (E.givenV m.castSucc W).map (Run.prefix k)) :=
      law_prefix hE m V hV (F := fun p => (p.1,
        fun j : {j : Fin (s.J+1) // j ≤ k} => p.2 ⟨j.val, j.2.trans hkm⟩))
        (measurable_fst.prodMk (Measurable.of_eval fun j : {j : Fin (s.J+1) // j ≤ k} =>
          (measurable_pi_apply (X := fun j : {j : Fin (s.J+1) // j ≤ m.castSucc} =>
            Level s true j.val) ⟨j.val, j.2.trans hkm⟩).comp measurable_snd))
    have h2 : (E.givenV m.succ V).map (Run.v k) =
        (E.reverse.steps m V).bind (fun W => (E.givenV m.castSucc W).map (Run.v k)) :=
      law_field hE m V hV (some k) hkm
    have hv' := measurable_lawMap (E.givenV m.castSucc) hv
    rw [h1, h2]
    have h3 : (E.reverse.steps m V).bind (fun W => (E.givenV m.castSucc W).map (Run.prefix k)) =
        (E.reverse.steps m V).bind (fun W => ((E.givenV m.castSucc W).map (Run.v k)).bind
          (fun U => (E.givenV k U).map (Run.prefix k))) :=
      bind_congr_measure _ (measurable_lawMap _ hp)
        ((Measure.measurable_bind' hκ).comp hv')
        ((hsupp m V hV).mono fun W hW => ih hkm W hW)
    rw [h3]
    exact (Measure.bind_bind hv'.aemeasurable hκ.aemeasurable).symm

theorem fromEnd_map (ν : Measure (Level s true (Fin.last s.J))) {β : Type*} [MeasurableSpace β]
    {F : Run s true → β} (hF : Measurable F) :
    (E.fromEnd ν).map F = ν.bind (fun V => (E.givenV (Fin.last s.J) V).map F) :=
  map_bind_measure ν (Kernel.measurable (E.givenV (Fin.last s.J))) hF

/-- A supported start at the final level stays supported at level `k`. -/
theorem end_supported (hE : E.Valid r) (ν : Measure (Level s true (Fin.last s.J)))
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J))) (k : Fin (s.J+1)) :
    Cal.Supported ((E.fromEnd ν).map (Run.v k)) (levelSupport D r.t true k) := by
  have := hν.1
  have hv := measurable_v (s := s) k
  have hc : MeasurableSet (levelSupport D r.t true k) := by
    let := s.levelNeZero hs true k
    exact isClosed_closure.measurableSet
  have h1 (V : Level s true (Fin.last s.J))
      (hV : V ∈ levelSupport D r.t true (Fin.last s.J)) :
      (E.givenV (Fin.last s.J) V).map (Run.v k) (levelSupport D r.t true k) = 1 := by
    have := givenV_prob hE _ V
    rw [Measure.map_apply hv hc]
    have h : ∀ᵐ z ∂E.givenV (Fin.last s.J) V, z ∈ Run.v k ⁻¹' levelSupport D r.t true k :=
      (givenV_ae hE _ V hV).mono fun z hz => hz.2 k (Fin.le_last k)
    exact (mem_ae_iff_prob_eq_one (hv hc)).1 h
  have h2 : (E.fromEnd ν).map (Run.v k) (levelSupport D r.t true k) = 1 := by
    have hm := measurable_lawMap (E.givenV (Fin.last s.J)) hv
    rw [fromEnd_map ν hv, Measure.bind_apply hc hm.aemeasurable]
    have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true (Fin.last s.J) := hν.2
    rw [lintegral_congr_ae (hae.mono h1), lintegral_one, measure_univ]
  have hp : IsProbabilityMeasure ((E.fromEnd ν).map (Run.v k)) := by
    constructor
    have hm := measurable_lawMap (E.givenV (Fin.last s.J)) hv
    have h3 (V : Level s true (Fin.last s.J)) :
        (E.givenV (Fin.last s.J) V).map (Run.v k) Set.univ = 1 := by
      have := givenV_prob hE _ V
      rw [Measure.map_apply hv MeasurableSet.univ, Set.preimage_univ, measure_univ]
    rw [fromEnd_map ν hv, Measure.bind_apply MeasurableSet.univ hm.aemeasurable,
      lintegral_congr h3, lintegral_one, measure_univ]
  exact ⟨hp, (prob_compl_eq_zero_iff hc).2 h2⟩

/-- A supported start at the final level and its restart from level `k` have the same law of the
levels up to `k`. -/
theorem end_restart (hE : E.Valid r) (hsupp : StepSupport E r)
    (ν : Measure (Level s true (Fin.last s.J)))
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J))) (k : Fin (s.J+1)) :
    (E.fromEnd ν).map (Run.prefix k) =
      (E.restart k ((E.fromEnd ν).map (Run.v k))).map (Run.prefix k) := by
  have hv := measurable_v (s := s) k
  have hp := measurable_prefix (s := s) k
  have hκ := measurable_lawMap (E.givenV k) hp
  have hv' := measurable_lawMap (E.givenV (Fin.last s.J)) hv
  have h1 : (E.restart k ((E.fromEnd ν).map (Run.v k))).map (Run.prefix k) =
      ((E.fromEnd ν).map (Run.v k)).bind (fun W => (E.givenV k W).map (Run.prefix k)) :=
    map_bind_measure ((E.fromEnd ν).map (Run.v k)) (Kernel.measurable (E.givenV k)) hp
  have h2 : ((E.fromEnd ν).map (Run.v k)).bind (fun W => (E.givenV k W).map (Run.prefix k)) =
      ν.bind (fun V => ((E.givenV (Fin.last s.J) V).map (Run.v k)).bind
        (fun W => (E.givenV k W).map (Run.prefix k))) := by
    rw [fromEnd_map ν hv]
    exact Measure.bind_bind hv'.aemeasurable hκ.aemeasurable
  refine (fromEnd_map ν hp).trans (Eq.trans ?_ (h1.trans h2).symm)
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true (Fin.last s.J) := hν.2
  exact bind_congr_measure ν (measurable_lawMap (E.givenV (Fin.last s.J)) hp)
    ((Measure.measurable_bind' hκ).comp hv')
    (hae.mono fun V hV => law_restart hE hsupp k _ (Fin.le_last k) V hV)

end SigmaModel.CalScalarBump
