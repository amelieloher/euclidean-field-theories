module

import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Common.Growth
public import KPZ.Statements.Sec11.LimitSteps
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.LimitExistence.Extraction
import KPZ.Proofs.Sec11.LimitExistence.Temporal
import KPZ.Proofs.Sec11.LimitExistence.Versions
import KPZ.Proofs.Sec11.Disjoint.Scales

/-! Step 2 of the proof of Theorem 11.1. Extract the joint laws
of the spatial slices and take continuous versions on the two time domains. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations

open LimitExistenceProof

private theorem pair_of_list {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace F] {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → (Fin 2 → E) × F} {Y : A → (Fin 2 → E) × F}
    (h : TendstoInDistribution X atTop Y P ν) :
    TendstoInDistribution (fun n ω => ((X n ω).1 0, (X n ω).1 1)) atTop
      (fun ω => ((Y ω).1 0, (Y ω).1 1)) P ν := by
  let f (z : (Fin 2 → E) × F) := (z.1 0, z.1 1)
  have hc : Continuous f :=
    ((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)
  exact h.continuous_comp hc

private theorem pair_of_list_snd {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [OpensMeasurableSpace E] {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → E × (Fin 2 → F)} {Y : A → E × (Fin 2 → F)}
    (h : TendstoInDistribution X atTop Y P ν) :
    TendstoInDistribution (fun n ω => ((X n ω).2 0, (X n ω).2 1)) atTop
      (fun ω => ((Y ω).2 0, (Y ω).2 1)) P ν := by
  let f (z : E × (Fin 2 → F)) := (z.2 0, z.2 1)
  have hc : Continuous f :=
    ((continuous_apply 0).comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_snd)
  exact h.continuous_comp hc

/-- Step 2 of Theorem 11.1, from the two prelimit estimate statements. -/
public theorem strong_limit_exists_holds_of (h1 : KPZ.scaled_kernel_estimates.Stmt)
    (h2 : KPZ.Foundations.scaled_height_estimates.Stmt) : KPZ.Foundations.strong_limit_exists.Stmt := by
  intro η Cw hCw S hS
  obtain ⟨δ, cs, G, hG⟩ := KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  obtain ⟨φ, hφ, ν, hν, h⟩ := extract_slices h1 h2 hCw hG hS
  let B := S ∘ φ
  have hB : IsJointScaling η (fun n => (B n).toKernelScale) :=
    ⟨hS.1.comp hφ.tendsto_atTop, hS.2.comp hφ.tendsto_atTop⟩
  let p := 1 + 12 / δ
  have hδ : 0 < δ := hG.1
  have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  have hexp : δ * p = δ + 12 := by
    dsimp [p]
    field_simp
  have hk : 2 < δ / 4 * p := by linarith
  have hh : 1 < δ / 2 * p := by linarith
  let U (s : OrderedTimes) (ω : SliceSample) := (ω (.inl s)).1
  let V (t : ℝ) (ω : SliceSample) := (ω (.inr t)).2
  have hmU s : Measurable (U s) := measurable_fst.comp (measurable_pi_apply (Sum.inl s))
  have hmV t : Measurable (V t) := measurable_snd.comp (measurable_pi_apply (Sum.inr t))
  have hU (s t : OrderedTimes) : TendstoInDistribution
      (fun n ω => ((B n).continuousSlice η s ω, (B n).continuousSlice η t ω)) atTop
      (fun ω => (U s ω, U t ω)) (fun n => (B n).P) ν := by
    let i : Fin 2 → OrderedTimes := Fin.cases s fun _ => t
    exact pair_of_list (h 2 0 i Fin.elim0)
  have hV (s t : ℝ) : TendstoInDistribution
      (fun n ω => ((B n).heightSlice s ω, (B n).heightSlice t ω)) atTop
      (fun ω => (V s ω, V t ω)) (fun n => (B n).P) ν := by
    let i : Fin 2 → ℝ := Fin.cases s fun _ => t
    exact pair_of_list_snd (h 0 2 Fin.elim0 i)
  obtain ⟨L, hmL, hL⟩ := kernel_version hmU hU hp hk (by
    intro a
    obtain ⟨e, ρ, he, he1, hρ, hw⟩ := kernel_time_window a
    obtain ⟨C, hC, hC'⟩ := kernel_temporal h1 hCw hG hB hp he he1
    refine ⟨ρ, hρ, C, hC, fun s t hs ht => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hw s t hs ht
    exact hC' s t h₁ h₂ h₃)
  obtain ⟨H, hmH, hH⟩ := height_version hmV hV hp hh (by
    obtain ⟨C, hC, hC'⟩ := height_temporal h2 hCw hG hB hp
    intro a
    refine ⟨1/2, by norm_num, C, hC, fun s t hs ht => hC' s t ?_⟩
    have hg := dist_triangle s a t
    rw [dist_comm a t] at hg
    linarith)
  let Z : SliceSample → Landscape × LimitHeight := fun ω => ((L ω).uncurry, (H ω).uncurry)
  let : LocallyCompactSpace OrderedTimes :=
    IsOpen.locallyCompactSpace (s := {st : ℝ × ℝ | st.1 < st.2})
      (isOpen_lt continuous_fst continuous_snd)
  have hmZ : Measurable Z :=
    (ContinuousMap.continuous_uncurry.measurable.comp hmL).prodMk
      (ContinuousMap.continuous_uncurry.measurable.comp hmH)
  refine ⟨φ, hφ, SliceSample, inferInstance, ν, hν, Z, hB, hmZ, ?_⟩
  intro k m t s
  apply (h k m t s).congr (fun _ => EventuallyEq.rfl)
  filter_upwards [ae_all_iff.2 (fun i => hL (t i)), ae_all_iff.2 (fun j => hH (s j))]
    with ω hωL hωH
  exact Prod.ext (funext fun i => (hωL i).symm) (funext fun j => (hωH j).symm)

end KPZ.Foundations
