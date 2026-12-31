module

public import KPZ.Proofs.Sec11.Disjoint.Chains
import KPZ.Statements.Sec11.LimitInstances
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The open and closed finite-slice events in the portmanteau argument. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.DisjointPaths

def twoHigh (N m n : ℕ) (M ε z : ℝ) : Set (Fin (n + 1) → KernelSlice) :=
  {v | ∃ p q : Chain N m n M ε, separated p q ∧
    z < chainValue v (positions p) ∧ z < chainValue v (positions q)}

def oneHigh (N m n : ℕ) (M ε z : ℝ) : Set (Fin (n + 1) → KernelSlice) :=
  {v | ∃ p : Chain N m n M ε, z ≤ chainValue v (positions p)}

theorem isOpen_twoHigh (N m n : ℕ) (M ε z : ℝ) : IsOpen (twoHigh N m n M ε z) := by
  let I := {p : Chain N m n M ε × Chain N m n M ε // separated p.1 p.2}
  have he : twoHigh N m n M ε z = ⋃ p : I,
      {v | z < chainValue v (positions p.1.1)} ∩ {v | z < chainValue v (positions p.1.2)} := by
    ext v
    exact ⟨fun ⟨p, q, hs, hp, hq⟩ => mem_iUnion.2 ⟨⟨(p, q), hs⟩, hp, hq⟩,
      fun h => let ⟨p, hp, hq⟩ := mem_iUnion.1 h; ⟨p.1.1, p.1.2, p.2, hp, hq⟩⟩
  rw [he]
  exact isOpen_iUnion fun p => (isOpen_lt continuous_const (continuous_chainValue _)).inter
    (isOpen_lt continuous_const (continuous_chainValue _))

theorem isClosed_oneHigh (N m n : ℕ) (M ε z : ℝ) : IsClosed (oneHigh N m n M ε z) := by
  have he : oneHigh N m n M ε z = ⋃ p : Chain N m n M ε, {v | z ≤ chainValue v (positions p)} := by
    ext v
    simp only [oneHigh, mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact isClosed_iUnion_of_finite fun p => isClosed_le continuous_const (continuous_chainValue _)

theorem portmanteau_bound {α : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [HasOuterApproxClosed α]
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {P : (j : ℕ) → Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)]
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {F : (j : ℕ) → Ω j → α} {f : Ω' → α}
    (h : TendstoInDistribution F atTop f P P')
    {A B : Set α} (hA : IsOpen A) (hB : IsClosed B) (err : ℝ≥0∞)
    (hpre : ∀ᶠ j in atTop, P j (F j ⁻¹' A) ≤ err + (P j (F j ⁻¹' B)) ^ (2 : ℕ)) :
    P' (f ⁻¹' A) ≤ err + (P' (f ⁻¹' B)) ^ (2 : ℕ) := by
  have hlow := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hA
  have hupp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hB
  have hloMap (j : ℕ) :
      ((⟨(P j).map (F j), inferInstance⟩ : ProbabilityMeasure α) : Measure α) A = P j (F j ⁻¹' A) :=
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable j) hA.measurableSet
  have hupMap (j : ℕ) :
      ((⟨(P j).map (F j), inferInstance⟩ : ProbabilityMeasure α) : Measure α) B = P j (F j ⁻¹' B) :=
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable j) hB.measurableSet
  simp only [hloMap, ProbabilityMeasure.coe_mk,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hA.measurableSet] at hlow
  simp only [hupMap, ProbabilityMeasure.coe_mk,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hB.measurableSet] at hupp
  let a := fun j => P j (F j ⁻¹' A)
  let b := fun j => P j (F j ⁻¹' B)
  let c := P' (f ⁻¹' B)
  have hc : c ≠ ⊤ := measure_ne_top _ _
  apply hlow.trans
  have hbound : ∀ x : ℝ≥0∞, c < x → atTop.liminf a ≤ err + x ^ (2 : ℕ) := by
    intro x hx
    refine liminf_le_of_frequently_le ?_ ⟨0, .of_forall fun _ => bot_le⟩
    exact (hpre.and (eventually_lt_of_limsup_lt (hupp.trans_lt hx))).frequently.mono
      fun _ hh => hh.1.trans (by gcongr; exact hh.2.le)
  let : (𝓝[>] c).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, lt_top_iff_ne_top.2 hc⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((continuous_const.add (ENNReal.continuous_pow 2)).continuousWithinAt :
      Tendsto (fun x : ℝ≥0∞ => err + x ^ (2 : ℕ)) (𝓝[>] c) (𝓝 (err + c ^ (2 : ℕ))))
    (by filter_upwards [self_mem_nhdsWithin] with x hx using hbound x hx)

end KPZ.DisjointPaths
