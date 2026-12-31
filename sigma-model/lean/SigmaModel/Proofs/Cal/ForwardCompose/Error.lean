module

public import SigmaModel.Statements.Cal.ForwardLocalSteps
public import SigmaModel.Proofs.Cal.ForwardCompose.Chain
public import SigmaModel.Proofs.Cal.ForwardCompose.Regions

/-!
# The first discrepancy between two runs of the chain

For `CalForwardCompose` (P2:L4644–4648). Two runs whose inputs agree on the microscopic region and
whose seeds agree on every region can differ on the request only if, at some first stage, the two
runs of this stage differ although their inputs and seeds agree nearby. Each stage bounds this
for any coupling of the two runs.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalForwardCompose

open Compact Stiff Cal

/-- The last clause of `Cal.LocalStage` for a given functional and base law. -/
@[expose] def Coupled {R : ℕ} [NeZero R] {I O α β Θ : Type} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Θ] (pI : I → Site R R) (pO : O → Finset (Site R R))
    (F : (I → α) × (Site R R → Θ) → (O → β)) (base : Measure ((I → α) × (Site R R → Θ)))
    (C c : ℝ) (r₀ : ℕ) : Prop :=
  ∀ π : Measure (((I → α) × (Site R R → Θ)) × ((I → α) × (Site R R → Θ))),
    IsProbabilityMeasure π → π.map Prod.fst = base → π.map Prod.snd = base →
    ∀ (A : Finset (Site R R)) (radius : ℕ), r₀ ≤ radius →
      π.real {z | (∀ x, pI x ∈ Compact.neighbourhood A radius → z.1.1 x = z.2.1 x) ∧
        (∀ y ∈ Compact.neighbourhood A radius, z.1.2 y = z.2.2 y) ∧
        ∃ x, pO x ⊆ A ∧ F z.1 x ≠ F z.2 x} ≤ C*A.card*Real.exp (-c*radius)

/-- A local stage with any richer space of seeds. -/
theorem localStage_transport {R : ℕ} [NeZero R] {I O α β Θ Θ' : Type} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Θ] [MeasurableSpace Θ'] {pI : I → Site R R}
    {pO : O → Finset (Site R R)} {law : Measure ((I → α) × (O → β))} [IsProbabilityMeasure law]
    {C c : ℝ} {r₀ : ℕ} {ν : Measure Θ} [IsProbabilityMeasure ν] {ν' : Measure Θ'}
    [IsProbabilityMeasure ν'] {φ : Θ' → Θ} (hφ : MeasurePreserving φ ν' ν)
    {F : (I → α) × (Site R R → Θ) → (O → β)} (hF : Measurable F)
    (hlaw : ((law.map Prod.fst).prod (Measure.pi fun _ : Site R R => ν)).map
      (fun z => (z.1, F z)) = law)
    (hco : Coupled pI pO F ((law.map Prod.fst).prod (Measure.pi fun _ => ν)) C c r₀) :
    ∃ F' : (I → α) × (Site R R → Θ') → (O → β), Measurable F' ∧
      ((law.map Prod.fst).prod (Measure.pi fun _ : Site R R => ν')).map
        (fun z => (z.1, F' z)) = law ∧
      Coupled pI pO F' ((law.map Prod.fst).prod (Measure.pi fun _ => ν')) C c r₀ := by
  have : IsProbabilityMeasure (law.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hpi : MeasurePreserving (fun σ : Site R R → Θ' => fun y => φ (σ y))
      (Measure.pi fun _ => ν') (Measure.pi fun _ => ν) :=
    measurePreserving_pi _ _ fun _ => hφ
  set g : (I → α) × (Site R R → Θ') → (I → α) × (Site R R → Θ) :=
    Prod.map id fun σ y => φ (σ y) with hg
  have hgp : MeasurePreserving g ((law.map Prod.fst).prod (Measure.pi fun _ => ν'))
      ((law.map Prod.fst).prod (Measure.pi fun _ => ν)) :=
    (MeasurePreserving.id _).prod hpi
  refine ⟨F ∘ g, hF.comp hgp.measurable, ?_, ?_⟩
  · have h1 : Measurable fun z : (I → α) × (Site R R → Θ) => (z.1, F z) :=
      measurable_fst.prodMk hF
    conv_rhs => rw [← hlaw, ← hgp.map_eq, Measure.map_map h1 hgp.measurable]
    rfl
  · intro π hπ h1 h2 A radius hr
    have hG : Measurable (Prod.map g g) := hgp.measurable.prodMap hgp.measurable
    have : IsProbabilityMeasure (π.map (Prod.map g g)) :=
      (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr hπ
    have m1 : (π.map (Prod.map g g)).map Prod.fst
        = (law.map Prod.fst).prod (Measure.pi fun _ => ν) := by
      rw [Measure.map_map measurable_fst hG, ← hgp.map_eq, ← h1,
        Measure.map_map hgp.measurable measurable_fst]
      rfl
    have m2 : (π.map (Prod.map g g)).map Prod.snd
        = (law.map Prod.fst).prod (Measure.pi fun _ => ν) := by
      rw [Measure.map_map measurable_snd hG, ← hgp.map_eq, ← h2,
        Measure.map_map hgp.measurable measurable_snd]
      rfl
    refine le_trans ?_ (hco (π.map (Prod.map g g)) this m1 m2 A radius hr)
    unfold Measure.real
    refine ENNReal.toReal_mono (measure_ne_top _ _)
      (le_trans (measure_mono ?_) (Measure.le_map_apply hG.aemeasurable _))
    intro z ⟨hin, hseed, hne⟩
    exact ⟨hin, fun y hy => congrArg φ (hseed y hy), hne⟩

/-- The bound of a stage for two runs on one probability space. -/
theorem Coupled.real_le {R : ℕ} [NeZero R] {Ξ : Type*} {I' O' α' β' Θ' : Type}
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace Θ'] [MeasurableSpace Ξ]
    {pI : I' → Site R R} {pO : O' → Finset (Site R R)}
    {F : (I' → α') × (Site R R → Θ') → (O' → β')}
    {base : Measure ((I' → α') × (Site R R → Θ'))} {C c : ℝ} {r₀ : ℕ}
    (h : Coupled pI pO F base C c r₀) (M : Measure Ξ) [IsProbabilityMeasure M]
    (T T' : Ξ → (I' → α') × (Site R R → Θ')) (hT : Measurable T) (hT' : Measurable T')
    (h1 : M.map T = base) (h2 : M.map T' = base) (A : Finset (Site R R)) (radius : ℕ)
    (hr : r₀ ≤ radius) :
    M.real {ξ | (∀ x, pI x ∈ Compact.neighbourhood A radius → (T ξ).1 x = (T' ξ).1 x) ∧
      (∀ y ∈ Compact.neighbourhood A radius, (T ξ).2 y = (T' ξ).2 y) ∧
      ∃ x, pO x ⊆ A ∧ F (T ξ) x ≠ F (T' ξ) x} ≤ C*A.card*Real.exp (-c*radius) := by
  have hm : Measurable fun ξ => (T ξ, T' ξ) := hT.prodMk hT'
  have : IsProbabilityMeasure (M.map fun ξ => (T ξ, T' ξ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine le_trans ?_ (h (M.map fun ξ => (T ξ, T' ξ)) this
    (by rw [Measure.map_map measurable_fst hm]; exact h1)
    (by rw [Measure.map_map measurable_snd hm]; exact h2) A radius hr)
  unfold Measure.real
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (measure_mono ?_) (Measure.le_map_apply hm.aemeasurable _))
  exact fun ξ hξ => hξ

variable {s : Schedule} {hs : s.Valid} {ref : Bool}
  [∀ i : Fin (s.J+1), NeZero (s.sideAt ref i)]
  {Θ : Type} [MeasurableSpace Θ]

/-- The sum of the errors at the first discrepancy. -/
theorem mismatch_le
    (S : Stages s.J (Level s ref 0) (Level s ref) (s.LevelSite ref)
      (VArray s ref (Fin.last s.J)) Θ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (μ : Measure (Level s ref 0))
    [IsProbabilityMeasure μ] (C c : ℝ) (r₀ : Fin (s.J+1) → ℕ) (ρ : ℕ → ℕ)
    (law : ∀ i, Measure (Level s ref i))
    (hmarg : ∀ i, (μ.prod (Stages.seeds (s.LevelSite ref) ν)).map
      (fun p => S.chain p.1 p.2 i) = law i)
    (h0 : Coupled (R := s.sideAt ref (0 : Fin (s.J+1))) (fun x : s.LevelSite ref 0 => x)
      (fun x : s.LevelSite ref 0 => {x}) S.init (μ.prod (Measure.pi fun _ => ν)) C c (r₀ 0))
    (hstep : ∀ i : Fin s.J, Coupled (R := s.sideAt ref i.succ)
      (fun x : s.LevelSite ref i.castSucc => par s hs ref i x)
      (fun x : s.LevelSite ref i.succ => {x}) (S.step i)
      ((law i.castSucc).prod (Measure.pi fun _ => ν)) C c (r₀ i.castSucc))
    (hterm : Coupled (R := s.sideAt ref (Fin.last s.J))
      (fun x : s.LevelSite ref (Fin.last s.J) => x)
      (fun y : Site (s.sideAt ref (Fin.last s.J)/s.mesh) (s.sideAt ref (Fin.last s.J)/s.mesh) =>
        incident (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) y)
      S.term ((law (Fin.last s.J)).prod (Measure.pi fun _ => ν)) C c (r₀ (Fin.last s.J)))
    (hr0 : r₀ 0 ≤ ρ s.J) (hrs : ∀ i : Fin s.J, r₀ i.castSucc ≤ ρ (s.J - (i.val+1)))
    (hrT : r₀ (Fin.last s.J) ≤ ρ 0)
    (D : Finset (Site (s.sideAt ref (Fin.last s.J)/s.mesh)
      (s.sideAt ref (Fin.last s.J)/s.mesh)))
    {Ξ : Type*} [MeasurableSpace Ξ] (M : Measure Ξ) [IsProbabilityMeasure M]
    (x x' : Ξ → Level s ref 0) (w w' : Ξ → Coord (s.LevelSite ref) → Θ)
    (hxw : Measurable fun ξ => (x ξ, w ξ)) (hxw' : Measurable fun ξ => (x' ξ, w' ξ))
    (hlaw : M.map (fun ξ => (x ξ, w ξ)) = μ.prod (Stages.seeds (s.LevelSite ref) ν))
    (hlaw' : M.map (fun ξ => (x' ξ, w' ξ)) = μ.prod (Stages.seeds (s.LevelSite ref) ν))
    (hin : ∀ᵐ ξ ∂M, ∀ z ∈ region s hs ref (incidentSet (R := s.sideAt ref (Fin.last s.J))
      (K := s.mesh) D) ρ 0, x ξ z = x' ξ z)
    (hseed : ∀ ξ i, ∀ z ∈ region s hs ref (incidentSet (R := s.sideAt ref (Fin.last s.J))
      (K := s.mesh) D) ρ i, w ξ (.inl ⟨i, z⟩) = w' ξ (.inl ⟨i, z⟩))
    (hseedT : ∀ ξ, ∀ z ∈ Compact.neighbourhood (incidentSet (R := s.sideAt ref (Fin.last s.J))
      (K := s.mesh) D) (ρ 0), w ξ (.inr z) = w' ξ (.inr z)) :
    M.real {ξ | ∃ y ∈ D, S.out (x ξ) (w ξ) y ≠ S.out (x' ξ) (w' ξ) y} ≤
      (∑ i : Fin (s.J+1), C * (need s hs ref (incidentSet (R := s.sideAt ref (Fin.last s.J))
        (K := s.mesh) D) ρ i).card * Real.exp (-c*ρ (s.J - i.val))) +
      C * (incidentSet (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) D).card
        * Real.exp (-c*ρ 0) := by
  set I := incidentSet (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) D with hI
  set N := need s hs ref I ρ with hN
  have hreg : ∀ i, Compact.neighbourhood (N i) (ρ (s.J - i.val)) = region s hs ref I ρ i :=
    fun i => (region_eq s hs ref I ρ i).symm
  have hrs' : ∀ i : Fin s.J, r₀ i.castSucc ≤ ρ (s.J - i.succ.val) := fun i => by
    rw [Fin.val_succ]
    exact hrs i
  have eJ : s.J - (Fin.last s.J).val = 0 := by simp
  have e0 : s.J - (0 : Fin (s.J+1)).val = s.J := by simp
  -- the event of each stage
  let F0 : Set Ξ := {ξ | (∀ z, z ∈ Compact.neighbourhood (N 0) (ρ (s.J - (0 : Fin (s.J+1)).val)) →
      x ξ z = x' ξ z) ∧
    (∀ y ∈ Compact.neighbourhood (N 0) (ρ (s.J - (0 : Fin (s.J+1)).val)),
      Stages.block 0 (w ξ) y = Stages.block 0 (w' ξ) y) ∧
    ∃ z, ({z} : Finset _) ⊆ N 0 ∧ S.init (x ξ, Stages.block 0 (w ξ)) z
      ≠ S.init (x' ξ, Stages.block 0 (w' ξ)) z}
  let F : Fin s.J → Set Ξ := fun i => {ξ |
    (∀ z, par s hs ref i z ∈ Compact.neighbourhood (N i.succ) (ρ (s.J - i.succ.val)) →
      S.chain (x ξ) (w ξ) i.castSucc z = S.chain (x' ξ) (w' ξ) i.castSucc z) ∧
    (∀ y ∈ Compact.neighbourhood (N i.succ) (ρ (s.J - i.succ.val)),
      Stages.block i.succ (w ξ) y = Stages.block i.succ (w' ξ) y) ∧
    ∃ z, ({z} : Finset _) ⊆ N i.succ ∧
      S.step i (S.chain (x ξ) (w ξ) i.castSucc, Stages.block i.succ (w ξ)) z
        ≠ S.step i (S.chain (x' ξ) (w' ξ) i.castSucc, Stages.block i.succ (w' ξ)) z}
  let FT : Set Ξ := {ξ | (∀ z, z ∈ Compact.neighbourhood I (ρ 0) →
      S.chain (x ξ) (w ξ) (Fin.last s.J) z = S.chain (x' ξ) (w' ξ) (Fin.last s.J) z) ∧
    (∀ y ∈ Compact.neighbourhood I (ρ 0), Stages.blockT (w ξ) y = Stages.blockT (w' ξ) y) ∧
    ∃ y, incident (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) y ⊆ I ∧
      S.term (S.chain (x ξ) (w ξ) (Fin.last s.J), Stages.blockT (w ξ)) y
        ≠ S.term (S.chain (x' ξ) (w' ξ) (Fin.last s.J), Stages.blockT (w' ξ)) y}
  have hsub : ({ξ | ∃ y ∈ D, S.out (x ξ) (w ξ) y ≠ S.out (x' ξ) (w' ξ) y} : Set Ξ)
      ≤ᵐ[M] (F0 ∪ (⋃ i, F i) ∪ FT : Set Ξ) := by
    filter_upwards [hin] with ξ hξ
    rintro ⟨y, hy, hne⟩
    by_contra hcon
    have hcon' : ξ ∉ F0 ∪ (⋃ i, F i) ∪ FT := hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon'
    obtain ⟨⟨hF0, hF⟩, hFT⟩ := hcon'
    have hagree : ∀ i, ∀ z ∈ N i, S.chain (x ξ) (w ξ) i z = S.chain (x' ξ) (w' ξ) i z := by
      intro i
      induction i using Fin.induction with
      | zero =>
        intro z hz
        by_contra h
        refine hF0 ⟨fun z' hz' => hξ z' (hreg 0 ▸ hz'), fun y' hy' => hseed ξ 0 y' (hreg 0 ▸ hy'),
          z, Finset.singleton_subset_iff.mpr hz, h⟩
      | succ i ih =>
        intro z hz
        by_contra h
        rw [Stages.chain_succ, Stages.chain_succ] at h
        refine hF i ⟨fun z' hz' => ih z' ?_, fun y' hy' => hseed ξ i.succ y' (hreg i.succ ▸ hy'),
          z, Finset.singleton_subset_iff.mpr hz, h⟩
        rw [hreg] at hz'
        rw [hN, need_castSucc]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩
    refine hFT ⟨fun z hz => hagree (Fin.last s.J) z ?_, fun y' hy' => hseedT ξ y' hy',
      y, ?_, hne⟩
    · rw [hN, need_last]
      exact hz
    · exact Finset.subset_biUnion_of_mem
        (incident (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh)) hy
  have hmb (i : Fin (s.J+1)) : Measurable (Stages.block (Z := s.LevelSite ref) (Θ := Θ) i) :=
    Stages.measurable_block i
  -- the initial stage
  have hinit : M.real F0 ≤ C * (N 0).card * Real.exp (-c*ρ (s.J - (0 : Fin (s.J+1)).val)) := by
    have hT : Measurable fun p : Level s ref 0 × (Coord (s.LevelSite ref) → Θ) =>
        (p.1, Stages.block 0 p.2) := measurable_fst.prodMk ((hmb 0).comp measurable_snd)
    have hm : (μ.prod (Stages.seeds (s.LevelSite ref) ν)).map (fun p => (p.1, Stages.block 0 p.2))
        = μ.prod (Measure.pi fun _ => ν) :=
      ((MeasurePreserving.id μ).prod (Stages.measurePreserving_block ν 0)).map_eq
    refine h0.real_le M (fun ξ => (x ξ, Stages.block 0 (w ξ)))
      (fun ξ => (x' ξ, Stages.block 0 (w' ξ))) (hT.comp hxw) (hT.comp hxw') ?_ ?_ (N 0) _
      (by rw [e0]; exact hr0)
    · rw [← hm, ← hlaw, Measure.map_map hT hxw]
      rfl
    · rw [← hm, ← hlaw', Measure.map_map hT hxw']
      rfl
  -- the observation stages
  have hstage (i : Fin s.J) : M.real (F i) ≤
      C * (N i.succ).card * Real.exp (-c*ρ (s.J - i.succ.val)) := by
    have hT : Measurable fun p : Level s ref 0 × (Coord (s.LevelSite ref) → Θ) =>
        (S.chain p.1 p.2 i.castSucc, Stages.block i.succ p.2) :=
      (S.measurable_chain _).prodMk ((hmb _).comp measurable_snd)
    have hm := S.map_chain_block ν μ i
    rw [hmarg] at hm
    refine (hstep i).real_le M
      (fun ξ => (S.chain (x ξ) (w ξ) i.castSucc, Stages.block i.succ (w ξ)))
      (fun ξ => (S.chain (x' ξ) (w' ξ) i.castSucc, Stages.block i.succ (w' ξ)))
      (hT.comp hxw) (hT.comp hxw') ?_ ?_ (N i.succ) _ (hrs' i)
    · rw [← hm, ← hlaw, Measure.map_map hT hxw]
      rfl
    · rw [← hm, ← hlaw', Measure.map_map hT hxw']
      rfl
  -- the terminal draws
  have hlast : M.real FT ≤ C * I.card * Real.exp (-c*ρ 0) := by
    have hT : Measurable fun p : Level s ref 0 × (Coord (s.LevelSite ref) → Θ) =>
        (S.chain p.1 p.2 (Fin.last s.J), Stages.blockT p.2) :=
      (S.measurable_chain _).prodMk (Stages.measurable_blockT.comp measurable_snd)
    have hm := S.map_chain_blockT ν μ
    rw [hmarg] at hm
    refine hterm.real_le M
      (fun ξ => (S.chain (x ξ) (w ξ) (Fin.last s.J), Stages.blockT (w ξ)))
      (fun ξ => (S.chain (x' ξ) (w' ξ) (Fin.last s.J), Stages.blockT (w' ξ)))
      (hT.comp hxw) (hT.comp hxw') ?_ ?_ I _ hrT
    · rw [← hm, ← hlaw, Measure.map_map hT hxw]
      rfl
    · rw [← hm, ← hlaw', Measure.map_map hT hxw']
      rfl
  have hmono : M.real {ξ | ∃ y ∈ D, S.out (x ξ) (w ξ) y ≠ S.out (x' ξ) (w' ξ) y}
      ≤ M.real (F0 ∪ (⋃ i, F i) ∪ FT) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine hmono.trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ((measureReal_union_le _ _).trans ?_) hlast
  rw [Fin.sum_univ_succ]
  exact add_le_add hinit ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ => hstage i))

end SigmaModel.CalForwardCompose
