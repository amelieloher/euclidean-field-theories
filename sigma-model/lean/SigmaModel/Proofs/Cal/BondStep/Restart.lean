module

public import SigmaModel.Statements.Cal.Bonds
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The two adjacent levels of a restarted reference run, P2:L4825–4834.
The pointwise prefix equations apply also to a singular starting measure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalBondStep

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
  {E : Reference D ref} {t : Tests}

/-- The observation reverse kernel, written on level types. -/
@[expose] def stepKernel (E : Reference D ref) (i : Fin s.J) :
    Kernel (Level s ref i.succ) (Level s ref i.castSucc) := E.reverse.steps i

theorem markov_step (hM : E.Markov) (i : Fin s.J) : IsMarkovKernel (stepKernel E i) :=
  hM.2.2.2.1 i

private theorem measurable_level (i : Fin (s.J+1)) :
    Measurable (Run.v (s := s) (ref := ref) i) :=
  (measurable_pi_apply i).comp measurable_fst.snd

theorem measurable_prefix (i : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := ref) i) :=
  measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun k => measurable_level k.val)

private theorem step_start (hM : E.Markov)
    (i : Fin s.J) (ν : Measure (Level s ref i.succ))
    (hν : Cal.Supported ν (levelSupport D t ref i.succ))
    (hK : ∀ V ∈ levelSupport D t ref i.succ,
      ∀ᵐ q ∂stepKernel E i V, q ∈ levelSupport D t ref i.castSucc) :
    Cal.Supported (stepKernel E i ∘ₘ ν) (levelSupport D t ref i.castSucc) := by
  have := hν.1
  have := markov_step hM i
  refine ⟨inferInstance, ae_iff.mp ?_⟩
  refine Measure.ae_comp_of_ae_ae isClosed_closure.measurableSet ?_
  exact (ae_iff.mpr hν.2).mono hK

private theorem descend_prefix (hL : E.LawEquations t) (i : Fin s.J)
    (ν : Measure (Level s ref i.succ)) (hν : Cal.Supported ν (levelSupport D t ref i.succ)) :
    (E.restart i.succ ν).map (Run.prefix i.castSucc) =
      (E.restart i.castSucc (stepKernel E i ∘ₘ ν)).map (Run.prefix i.castSucc) := by
  rw [Reference.restart, Reference.restart, Measure.map_comp _ _ (measurable_prefix i.castSucc),
    Measure.map_comp _ _ (measurable_prefix i.castSucc), Measure.comp_assoc]
  apply Measure.comp_congr
  filter_upwards [(ae_iff.mpr hν.2 :
    ∀ᵐ V ∂ν, V ∈ levelSupport D t ref i.succ)] with V hV
  rw [Kernel.map_apply _ (measurable_prefix i.castSucc), Kernel.comp_apply]
  exact hL.2.2.2.2.2.1 i V hV

private theorem given_fine (hM : E.Markov) (hL : E.LawEquations t) (i : Fin s.J)
    {V : Level s ref i.succ} (hV : V ∈ levelSupport D t ref i.succ)
    (hK : ∀ᵐ U ∂stepKernel E i V, U ∈ levelSupport D t ref i.castSucc) :
    (E.givenV i.succ V).map (Run.v i.castSucc) = stepKernel E i V := by
  let v : Prefix s ref i.castSucc → Level s ref i.castSucc :=
    fun z => z.2 ⟨i.castSucc, le_rfl⟩
  have hv : Measurable v := (measurable_pi_apply _).comp measurable_snd
  have hrec : (E.givenV i.succ V).map (Run.prefix i.castSucc) =
      ((E.givenV i.castSucc).map (Run.prefix i.castSucc)) ∘ₘ stepKernel E i V :=
    hL.2.2.2.2.2.1 i V hV
  have he : v ∘ Run.prefix i.castSucc = Run.v i.castSucc := rfl
  rw [← he, ← Measure.map_map hv (measurable_prefix _), hrec, Measure.map_comp _ _ hv]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  conv_rhs => rw [← lintegral_indicator_one hB]
  apply lintegral_congr_ae
  filter_upwards [hK] with U hU
  rw [Kernel.map_apply _ hv, Kernel.map_apply _ (measurable_prefix _),
    Measure.map_map hv (measurable_prefix _), he]
  have hfixed := (hL.2.2.2.1 _ _ hU).mono fun z hz => hz.1
  have : IsProbabilityMeasure (E.givenV i.castSucc U) := by
    have := hM.2.2.2.2.2.2.1 i.castSucc
    infer_instance
  rw [Measure.map_congr hfixed, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ hB]

private theorem given_pair (hM : E.Markov) (hL : E.LawEquations t) (i : Fin s.J)
    {V : Level s ref i.succ} (hV : V ∈ levelSupport D t ref i.succ)
    (hK : ∀ᵐ U ∂stepKernel E i V, U ∈ levelSupport D t ref i.castSucc) :
    (E.givenV i.succ V).map (fun z => (z.v i.succ,z.v i.castSucc)) =
      (stepKernel E i V).map (Prod.mk V) := by
  have hae : ∀ᵐ z ∂E.givenV i.succ V, (z.v i.succ,z.v i.castSucc) = (V,z.v i.castSucc) :=
    (hL.2.2.2.1 _ _ hV).mono fun z hz => Prod.ext hz.1 rfl
  rw [Measure.map_congr hae]
  exact (Measure.map_map measurable_prodMk_left (measurable_level _)).symm.trans
    (congrArg (Measure.map (Prod.mk V)) (given_fine hM hL i hV hK))

/-- For a supported restart, the adjacent pair is an actual reverse step from a supported
coarse marginal. -/
theorem restart_pair (hM : E.Markov) (hL : E.LawEquations t)
    (hK : ∀ (i : Fin s.J) V, V ∈ levelSupport D t ref i.succ →
      ∀ᵐ q ∂stepKernel E i V, q ∈ levelSupport D t ref i.castSucc)
    (i : Fin s.J) : ∀ (w : Fin (s.J+1)), i.succ ≤ w →
    ∀ (ν : Measure (Level s ref w)), Cal.Supported ν (levelSupport D t ref w) →
    ∃ ν' : Measure (Level s ref i.succ), Cal.Supported ν' (levelSupport D t ref i.succ) ∧
      (E.restart w ν).map (fun z => (z.v i.succ,z.v i.castSucc)) =
        ν' ⊗ₘ stepKernel E i := by
  have hpair : Measurable (fun z : Run s ref => (z.v i.succ,z.v i.castSucc)) :=
    (measurable_level _).prodMk (measurable_level _)
  suffices key : ∀ (m : ℕ) (w : Fin (s.J+1)), i.succ ≤ w →
      ∀ ν : Measure (Level s ref w), Cal.Supported ν (levelSupport D t ref w) →
      w.val - i.succ.val = m →
      ∃ ν' : Measure (Level s ref i.succ), Cal.Supported ν' (levelSupport D t ref i.succ) ∧
        (E.restart w ν).map (fun z => (z.v i.succ,z.v i.castSucc)) = ν' ⊗ₘ stepKernel E i by
    exact fun w hi ν hν => key _ w hi ν hν rfl
  intro m
  induction m with
  | zero =>
    intro w hi ν hν hm
    have hw : w = i.succ := Fin.ext (by have := Fin.le_def.mp hi; omega)
    subst w
    refine ⟨ν, hν, ?_⟩
    have := hν.1
    have := markov_step hM i
    rw [Reference.restart, Measure.map_comp _ _ hpair]
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.compProd_apply hB]
    apply lintegral_congr_ae
    filter_upwards [(ae_iff.mpr hν.2 :
      ∀ᵐ V ∂ν, V ∈ levelSupport D t ref i.succ)] with V hV
    rw [Kernel.map_apply _ hpair, given_pair hM hL i hV (hK i V hV),
      Measure.map_apply measurable_prodMk_left hB]
  | succ m ih =>
    intro w
    revert w
    refine Fin.cases ?_ (fun j => ?_)
    · intro hi
      have h := Fin.le_def.mp hi
      change i.val + 1 ≤ 0 at h
      omega
    intro hi ν hν hm
    have hj : i.succ ≤ j.castSucc := Fin.le_def.mpr (by
      change i.succ.val ≤ j.val
      change j.val+1 - i.succ.val = m+1 at hm
      omega)
    have hm' : j.castSucc.val - i.succ.val = m := by
      change j.val+1 - i.succ.val = m+1 at hm
      change j.val - i.succ.val = m
      omega
    obtain ⟨ν', hν', heq⟩ :=
      ih j.castSucc hj (stepKernel E j ∘ₘ ν) (step_start hM j ν hν (hK j)) hm'
    refine ⟨ν', hν', ?_⟩
    let pull : Prefix s ref j.castSucc → Level s ref i.succ × Level s ref i.castSucc :=
      fun z => (z.2 ⟨i.succ,hj⟩, z.2 ⟨i.castSucc, (Fin.castSucc_le_succ i).trans hj⟩)
    have hpull : Measurable pull :=
      ((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_snd)
    have he : pull ∘ Run.prefix j.castSucc = (fun z => (z.v i.succ,z.v i.castSucc)) := rfl
    rw [← he, ← Measure.map_map hpull (measurable_prefix _), descend_prefix hL j ν hν,
      Measure.map_map hpull (measurable_prefix _), he, heq]

end SigmaModel.CalBondStep

