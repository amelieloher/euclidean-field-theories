module

public import SigmaModel.Proofs.Cal.Simulator.Attempt
public import SigmaModel.Proofs.Hist.RunLaw.Mass
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-!
# Finite marginals of the simulator seeds, P2:L4633–4635

A prescribed sequence reads distinct coordinates of the seed array, with the
priorities independent of all the attempt streams.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel.CalSimulator

noncomputable section

section Products

variable {I K : Type*} [Fintype I] {A B : I → Type*}
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]

theorem map_pi_split_prod (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi fun i => (μ i).prod (ν i)).map
      (fun w => (fun i => (w i).1, fun i => (w i).2)) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  let join : ((∀ i, A i) × (∀ i, B i)) → ∀ i, A i × B i := fun z i => (z.1 i, z.2 i)
  let separate : (∀ i, A i × B i) → ((∀ i, A i) × (∀ i, B i)) :=
    fun w => (fun i => (w i).1, fun i => (w i).2)
  have hj : Measurable join := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hs : Measurable separate := (Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)).prodMk (Measurable.of_eval fun i =>
    measurable_snd.comp (measurable_pi_apply i))
  have hp : Measure.pi (fun i => (μ i).prod (ν i)) =
      ((Measure.pi μ).prod (Measure.pi ν)).map join := by
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply hj (MeasurableSet.univ_pi hS), Measure.prod_apply
      (hj (MeasurableSet.univ_pi hS))]
    have he (a : ∀ i, A i) : Prod.mk a ⁻¹' (join ⁻¹' univ.pi S) =
        univ.pi (fun i => Prod.mk (a i) ⁻¹' S i) := by
      ext b
      simp [join]
    simp_rw [he, Measure.pi_pi, Measure.prod_apply (hS _)]
    let F (i : I) (a : A i) := ν i (Prod.mk a ⁻¹' S i)
    have hF (i : I) : Measurable (F i) := measurable_measure_prodMk_left (hS i)
    have hi := (iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)).comp
      F hF
    refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
      (fun i => (hF i).comp (measurable_pi_apply i))).trans ?_
    exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hF i)
  change (Measure.pi fun i => (μ i).prod (ν i)).map separate = _
  rw [hp, Measure.map_map hs hj]
  exact Measure.map_id

omit [Fintype I] in
theorem map_infinitePi_injective [Fintype K] (μ : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)] (e : K → I) (he : Function.Injective e) :
    (Measure.infinitePi μ).map (fun w k => w (e k)) = Measure.pi (fun k => μ (e k)) := by
  classical
  let U := Finset.univ.image e
  have heU : ∀ k, e k ∈ U := fun k => Finset.mem_image_of_mem e (Finset.mem_univ k)
  let f : K ≃ U := Equiv.ofBijective (fun k => ⟨e k, heU k⟩) ⟨
    fun _ _ h => he (congrArg Subtype.val h),
    fun ⟨_, hi⟩ => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨k, rfl⟩⟩
  have hf := (measurePreserving_piCongrLeft (fun i : U => μ i) f).symm
  have hm : Measurable fun w : (∀ i, A i) => U.restrict w :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hcomp : (fun w k => w (e k)) =
      (MeasurableEquiv.piCongrLeft (fun i : U => A i) f).symm ∘ U.restrict := by
    funext w k
    rfl
  rw [hcomp]
  exact ((Measure.map_map hf.measurable hm).symm.trans
    (congrArg _ (Measure.infinitePi_map_restrict μ))).trans hf.map_eq

end Products

section Seeds

open Compact Hist

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

instance attemptSeedLaw_probability {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (attemptSeedLaw ν) := by
  unfold attemptSeedLaw probProposalLaw
  infer_instance

def streamMeasure (d : StepData X Y (Site R R) J n) (j : J) :
    Measure (AttemptSeed (d.rules j).Mark) := attemptSeedLaw (d.rules j).reference

def readCoordinates (d : StepData X Y (Site R R) J n) (S : Finset J) {m : ℕ}
    (e : Fin m → J × ℕ) (u : Cal.Seeds d) :
    (S → ℝ) × ((i : Fin m) → AttemptSeed (d.rules (e i).1).Mark) :=
  (fun j => (u j).1.val, fun i => (u (e i).1).2 (e i).2)

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurable_readCoordinates (S : Finset J) {m : ℕ} (e : Fin m → J × ℕ) :
    Measurable (readCoordinates d S e) :=
  (Measurable.of_eval fun j => measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_pi_apply j.val))).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (e i).2).comp
      (measurable_snd.comp (measurable_pi_apply (e i).1)))

omit [LinearOrder J] [NeZero R] in
theorem seedLaw_probability (hn : ∀ j, (d.rules j).Normalized) :
    IsProbabilityMeasure (Cal.seedLaw d) := by
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hn j).1
  unfold Cal.seedLaw
  change IsProbabilityMeasure (Measure.pi fun j => volume.prod
    (Measure.infinitePi fun _ : ℕ => streamMeasure d j))
  unfold streamMeasure
  infer_instance

omit [LinearOrder J] [NeZero R] in
theorem readCoordinates_law (hn : ∀ j, (d.rules j).Normalized)
    (S : Finset J) {m : ℕ} (e : Fin m → J × ℕ) (he : Function.Injective e) :
    MeasurePreserving (readCoordinates d S e) (Cal.seedLaw d)
      ((Measure.pi fun _ : S => priorityReference).prod
        (Measure.pi fun i => streamMeasure d (e i).1)) := by
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hn j).1
  let ν : ∀ j : J, Measure (ℕ → AttemptSeed (d.rules j).Mark) :=
    fun j => Measure.infinitePi fun _ : ℕ => streamMeasure d j
  have : ∀ j, IsProbabilityMeasure (streamMeasure d j) :=
    fun j => attemptSeedLaw_probability (d.rules j).reference
  have : ∀ j, IsProbabilityMeasure (ν j) := fun _ => inferInstance
  let splitSeeds : Cal.Seeds d → (J → unitInterval) ×
      ((j : J) → ℕ → AttemptSeed (d.rules j).Mark) :=
    fun u => (fun j => (u j).1, fun j => (u j).2)
  have hs : MeasurePreserving splitSeeds (Cal.seedLaw d)
      ((Measure.pi fun _ : J => volume).prod (Measure.pi ν)) :=
    ⟨(Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)).prodMk
      (Measurable.of_eval fun j => measurable_snd.comp (measurable_pi_apply j)),
      map_pi_split_prod (fun _ => volume) ν⟩
  have hp : MeasurePreserving (fun u : J → unitInterval => fun j : S => (u j).val)
      (Measure.pi fun _ : J => volume) (Measure.pi fun _ : S => priorityReference) := by
    have hpr : MeasurePreserving (fun u : J → unitInterval => fun j : S => u j)
        (Measure.pi fun _ : J => volume) (Measure.pi fun _ : S => volume) :=
      ⟨Measurable.of_eval fun j => measurable_pi_apply j.val,
        HistoryRestrictedRun.map_pi_reindex (fun _ : J => volume) Subtype.val Subtype.val_injective⟩
    exact (measurePreserving_pi _ _ fun _ : S => unitInterval.measurePreserving_coe).comp hpr
  let W (i : (j : J) × ℕ) := AttemptSeed (d.rules i.1).Mark
  let f (i : Fin m) : (j : J) × ℕ := ⟨(e i).1, (e i).2⟩
  have hf : Function.Injective f := fun i k h => he (congrArg (fun z => (z.1, z.2)) h)
  let uncurry := (MeasurableEquiv.piCurry (fun (j : J) (k : ℕ) => W ⟨j,k⟩)).symm
  have hu : MeasurePreserving uncurry (Measure.pi ν)
      (Measure.infinitePi fun i => streamMeasure d i.1) := by
    refine ⟨uncurry.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_piCurry_symm (fun (j : J) (_ : ℕ) => streamMeasure d j)
  have ht : MeasurePreserving (fun w : ∀ i, W i => fun k => w (f k))
      (Measure.infinitePi fun i => streamMeasure d i.1)
      (Measure.pi fun i => streamMeasure d (e i).1) :=
    ⟨Measurable.of_eval fun k => measurable_pi_apply (f k), map_infinitePi_injective _ f hf⟩
  exact (hp.prod (ht.comp hu)).comp hs

end Seeds

end
end SigmaModel.CalSimulator
