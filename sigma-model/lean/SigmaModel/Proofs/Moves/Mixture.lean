module

public import SigmaModel.Defs.Moves.Candidates
public import SigmaModel.Statements.Moves.Normalization
public import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# u.cpt.marked-candidates (P2:L1708–1712, L1750–1754, L1769)
The selector clauses pass from finitely many candidates to their mixture.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.Compact

noncomputable section

variable {X Y B : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}

theorem measurable_mk {ι : Type*} {M : ι → Type*} [∀ i, MeasurableSpace (M i)] (i : ι) :
    Measurable (Sigma.mk i : M i → Σ i, M i) := by
  intro t ht
  exact (MeasurableSpace.measurableSet_iInf.mp ht) i

theorem measurable_sigma_iff {ι α : Type*} {M : ι → Type*} [∀ i, MeasurableSpace (M i)]
    [MeasurableSpace α] {f : (Σ i, M i) → α} (h : ∀ i, Measurable fun m : M i => f ⟨i, m⟩) :
    Measurable f := by
  intro t ht
  exact MeasurableSpace.measurableSet_iInf.mpr fun i => h i ht

theorem measurableSet_range {ι : Type*} {M : ι → Type*} [∀ i, MeasurableSpace (M i)] (i : ι)
    {t : Set (M i)} (ht : MeasurableSet t) : MeasurableSet (Sigma.mk i '' t : Set (Σ i, M i)) := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun k => ?_
  change MeasurableSet (Sigma.mk k ⁻¹' (Sigma.mk i '' t))
  by_cases h : k = i
  · subst h
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · convert MeasurableSet.empty
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro y ⟨_, hy⟩
    exact h (congrArg Sigma.fst hy).symm

theorem measurableEmbedding_mk {ι : Type*} {M : ι → Type*} [∀ i, MeasurableSpace (M i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : M i → Σ i, M i) :=
  ⟨sigma_mk_injective, measurable_mk i, fun {_} ht => measurableSet_range i ht⟩

theorem borel_sigma {ι : Type*} [Countable ι] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] : BorelSpace (Σ i, M i) := by
  constructor
  apply le_antisymm
  · intro t ht
    have h1 : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' t : Set (M i)) := fun i => measurable_mk i ht
    have h2 : t = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' t) := by
      ext ⟨i, x⟩
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hx
        exact ⟨i, x, hx, rfl⟩
      · rintro ⟨k, y, hy, he⟩
        exact he ▸ hy
    rw [h2]
    let _ : MeasurableSpace (Σ i, M i) := borel _
    have : BorelSpace (Σ i, M i) := ⟨rfl⟩
    refine MeasurableSet.iUnion fun i => ?_
    exact (Topology.IsOpenEmbedding.sigmaMk.measurableEmbedding).measurableSet_image.mpr (h1 i)
  · refine MeasurableSpace.generateFrom_le fun t ht => ?_
    refine MeasurableSpace.measurableSet_iInf.mpr fun i => ?_
    exact ((isOpen_sigma_iff.mp ht) i).measurableSet

theorem measurable_prod_sigma {ι α β : Type*} [Countable ι] {M : ι → Type*}
    [∀ i, MeasurableSpace (M i)] [MeasurableSpace α] [MeasurableSpace β]
    {f : (Σ i, M i) × α → β} (h : ∀ i, Measurable fun z : M i × α => f (⟨i, z.1⟩, z.2)) :
    Measurable f := by
  intro t ht
  have h2 : f ⁻¹' t = ⋃ i, (Prod.map (Sigma.mk i) id) '' ((fun z : M i × α => f (⟨i, z.1⟩, z.2))
      ⁻¹' t) := by
    ext ⟨⟨i, x⟩, a⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Prod.exists, Prod.map_apply, id_eq,
      Prod.mk.injEq]
    constructor
    · intro hx
      exact ⟨i, x, a, hx, rfl, rfl⟩
    · rintro ⟨k, y, b, hy, he, rfl⟩
      exact he ▸ hy
  rw [h2]
  exact MeasurableSet.iUnion fun i =>
    ((measurableEmbedding_mk i).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (h i ht)

theorem integral_mixture {I : Type} [Fintype I] {c : B} {pt : Finset B}
    {s : I → MoveRule X Y B block obs n} (F : (Σ i, (s i).Mark) → ℝ)
    (hF : ∀ i, Integrable (fun m => F ⟨i, m⟩) (s i).reference) :
    ∫ m, F m ∂(MoveRule.mixture c pt s).reference =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ∫ m, F ⟨i, m⟩ ∂(s i).reference := by
  change ∫ m, F m ∂((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, (s i).reference.map (Sigma.mk i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [(measurableEmbedding_mk _).integral_map, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
  · intro i _
    exact (measurableEmbedding_mk i).integrable_map_iff.mpr (hF i)

theorem continuous_prod_sigma {ι α β : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [TopologicalSpace α] [TopologicalSpace β] {f : (Σ i, M i) × α → β}
    (h : ∀ i, Continuous fun z : M i × α => f (⟨i, z.1⟩, z.2)) : Continuous f := by
  have : f = (fun z : Σ i, M i × α => f (⟨z.1, z.2.1⟩, z.2.2)) ∘
      (Homeomorph.sigmaProdDistrib : (Σ i, M i) × α ≃ₜ Σ i, M i × α) := by
    funext ⟨⟨i, x⟩, a⟩
    rfl
  rw [this]
  exact (continuous_sigma fun i => h i).comp (Homeomorph.continuous _)

/-- Homeomorphism of sums of mark spaces over a bijection of the candidates. -/
def sigmaHomeo {ι κ : Type*} {M : ι → Type*} {N : κ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, TopologicalSpace (N i)] (π : ι ≃ κ) (e : ∀ i, M i ≃ₜ N (π i)) :
    (Σ i, M i) ≃ₜ Σ k, N k where
  toEquiv := (Equiv.sigmaCongrRight fun i => (e i).toEquiv).trans
    (Equiv.sigmaCongrLeft (β := N) π)
  continuous_toFun := by
    refine continuous_sigma fun i => ?_
    exact (continuous_sigmaMk (σ := N) (i := π i)).comp (e i).continuous
  continuous_invFun := by
    refine continuous_sigma fun k => ?_
    obtain ⟨i, rfl⟩ := π.surjective k
    have : (fun x : N (π i) => ((Equiv.sigmaCongrRight fun i => (e i).toEquiv).trans
        (Equiv.sigmaCongrLeft (β := N) π)).invFun ⟨π i, x⟩) =
        fun x => (⟨i, (e i).symm x⟩ : Σ i, M i) := by
      funext x
      change ((Equiv.sigmaCongrRight fun i => (e i).toEquiv).trans
        (Equiv.sigmaCongrLeft (β := N) π)).symm ⟨π i, x⟩ = _
      rw [Equiv.symm_apply_eq]
      change (⟨π i, x⟩ : Σ k, N k) = ⟨π i, e i ((e i).symm x)⟩
      rw [Homeomorph.apply_symm_apply]
    rw [this]
    exact continuous_sigmaMk.comp (e i).symm.continuous

variable {I : Type} [Fintype I]

theorem sigmaHomeo_preserving {X' Y' B' : Type*} [DecidableEq B'] {block' : X' → B'}
    {obs' : Y' → B'} {I' : Type} [Fintype I'] {c : B} {pt : Finset B} {c' : B'} {pt' : Finset B'}
    {s : I → MoveRule X Y B block obs n} {s' : I' → MoveRule X' Y' B' block' obs' n}
    (π : I ≃ I') (e : ∀ i, (s i).Mark ≃ₜ (s' (π i)).Mark)
    (he : ∀ i, MeasurePreserving (e i) (s i).reference (s' (π i)).reference) :
    MeasurePreserving (sigmaHomeo π e) (MoveRule.mixture c pt s).reference
      (MoveRule.mixture c' pt' s').reference := by
  have hm : Measurable (sigmaHomeo π e : (Σ i, (s i).Mark) → Σ k, (s' k).Mark) :=
    measurable_sigma_iff fun i => (measurable_mk (π i)).comp (he i).measurable
  refine ⟨hm, ?_⟩
  change Measure.map _ ((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, (s i).reference.map (Sigma.mk i)) =
    (Fintype.card I' : ℝ≥0∞)⁻¹ • ∑ i, (s' i).reference.map (Sigma.mk i)
  rw [Measure.map_smul, Fintype.card_congr π]
  congr 1
  rw [← Measure.mapₗ_apply_of_measurable hm, map_sum, ← π.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_map hm (measurable_mk i),
    ← (he i).map_eq, Measure.map_map (measurable_mk (M := fun k => (s' k).Mark) (π i))
      (he i).measurable]
  · rfl
  · exact hm.aemeasurable

theorem support_mixture {c : B} {pt : Finset B} {s : I → MoveRule X Y B block obs n}
    {r : Config X n × Config Y n} {i : I} {m : (s i).Mark} :
    (r, (⟨i, m⟩ : Σ i, (s i).Mark)) ∈ (MoveRule.mixture c pt s).support ↔
      (r, m) ∈ (s i).support := by
  have h0 : IsOpenMap (fun m : (s i).Mark => (⟨i, m⟩ : Σ i, (s i).Mark)) :=
    @isOpenMap_sigmaMk I (fun i => (s i).Mark) _ i
  have h1 : Continuous (fun m : (s i).Mark => (⟨i, m⟩ : Σ i, (s i).Mark)) :=
    @continuous_sigmaMk I (fun i => (s i).Mark) _ i
  have h := (IsOpenMap.id.prodMap h0).preimage_closure_eq_closure_preimage
    (continuous_id.prodMap h1) {z : (Config X n × Config Y n) × Σ i, (s i).Mark |
      0 < (s z.2.1).fail (z.1, z.2.2)}
  exact Set.ext_iff.mp h (r, m)

theorem mixture_isSelector [Nonempty I] {c : B} {pt : Finset B}
    {s : I → MoveRule X Y B block obs n} (h : ∀ i, (s i).IsSelector) :
    (MoveRule.mixture c pt s).IsSelector := by
  have hc := fun i => (h i).2.2.2.1
  have hb := fun i => (h i).2.2.1
  have hp := fun i => (h i).2.1
  have hcomp := fun i => (hc i).1
  refine ⟨fun _ => rfl, ⟨?_⟩, borel_sigma, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change ((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, (s i).reference.map (Sigma.mk i)) Set.univ = 1
    simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    have : ∀ i, ((s i).reference.map (Sigma.mk i)) (Set.univ : Set (Σ i, (s i).Mark)) = 1 := by
      intro i
      rw [Measure.map_apply (measurable_mk i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · change CompactSpace (Σ i, (s i).Mark)
    infer_instance
  · exact continuous_prod_sigma fun i => (hc i).2.1
  · rintro ⟨i, m⟩ hk
    exact (hc i).2.2 m hk
  · have : Measurable fun z : (Σ i, (s i).Mark) × (Config X n × Config Y n) =>
        (s z.1.1).fail (z.2, z.1.2) :=
      measurable_prod_sigma fun i => (h i).2.2.2.2.1.comp measurable_swap
    exact this.comp measurable_swap
  · exact measurable_prod_sigma fun i => (h i).2.2.2.2.2.1
  · exact measurable_prod_sigma fun i => (h i).2.2.2.2.2.2.1
  · exact measurable_prod_sigma fun i => (h i).2.2.2.2.2.2.2.1
  · rintro ⟨r, i, m⟩
    exact (h i).2.2.2.2.2.2.2.2 (r, m)

theorem mass_mixture {c : B} {pt : Finset B} {s : I → MoveRule X Y B block obs n} {C : ℝ}
    (h : ∀ i, (s i).IsSelector) (hC : ∀ i r mark, (s i).fail (r, mark) ≤ C)
    (r : Config X n × Config Y n) :
    (MoveRule.mixture c pt s).mass r = (Fintype.card I : ℝ)⁻¹ * ∑ i, (s i).mass r := by
  refine integral_mixture (s := s) (fun m => (s m.1).fail (r, m.2)) fun i => ?_
  have := (h i).2.1
  refine Integrable.of_bound
    (((h i).2.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) C ?_
  filter_upwards with m
  rw [Real.norm_of_nonneg ((h i).2.2.2.2.2.2.2.2 _)]
  exact hC i r m

/-- The uniform lower bound of the mass, from one good candidate. P2:L1748–1753. -/
theorem mass_mixture_ge [Nonempty I] {c : B} {pt : Finset B} {s : I → MoveRule X Y B block obs n}
    {C m : ℝ} {N : ℕ} (h : ∀ i, (s i).IsSelector) (hC : ∀ i r mark, (s i).fail (r, mark) ≤ C)
    (hm : 0 ≤ m) (hN : Fintype.card I ≤ N) {r : Config X n × Config Y n} {i : I}
    (hi : m ≤ (s i).mass r) : m / N ≤ (MoveRule.mixture c pt s).mass r := by
  have h0 : ∀ k, 0 ≤ (s k).mass r := fun k => integral_nonneg fun _ => (h k).2.2.2.2.2.2.2.2 _
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [mass_mixture h hC, div_eq_inv_mul]
  refine mul_le_mul (inv_anti₀ hcard (by exact_mod_cast hN)) ?_ hm (by positivity)
  exact hi.trans (Finset.single_le_sum (f := fun k => (s k).mass r) (fun k _ => h0 k)
    (Finset.mem_univ i))

theorem mixture_local {c : B} {pt : Finset B} {s : I → MoveRule X Y B block obs n}
    (h : ∀ i, (s i).Local) (hpt : ∀ i, (s i).patch ⊆ pt) :
    (MoveRule.mixture c pt s).Local := by
  have hmem : ∀ {i x}, x ∈ (s i).moving → x ∈ (MoveRule.mixture c pt s).moving := fun {i x} hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hsub : (MoveRule.mixture c pt s).moving ⊆ pt := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hpt i ((h i).1 hi)
  refine ⟨hsub, ?_, ?_, ?_⟩
  · rintro r ⟨i, m⟩ x hx
    exact (h i).2.1 r m x fun hi => hx (hmem hi)
  · rintro r ⟨i, m⟩ x hx
    exact (h i).2.2.1 r m x fun hi => hx (hmem hi)
  · intro r r' h1 h2
    have hh := fun i => (h i).2.2.2 r r' (fun x hx => h1 x (hpt i hx)) (fun x hx => h2 x (hpt i hx))
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rintro ⟨i, m⟩
      exact (hh i).2.1 m
    · rintro ⟨i, m⟩ x hx
      by_cases hi : block x ∈ (s i).moving
      · exact (hh i).2.2.1 m x hi
      · exact ((h i).2.1 r m x hi).trans ((h1 x (hsub hx)).trans ((h i).2.1 r' m x hi).symm)
    · rintro ⟨i, m⟩ x hx
      by_cases hi : obs x ∈ (s i).moving
      · exact (hh i).2.2.2 m x hi
      · exact ((h i).2.2.1 r m x hi).trans ((h2 x (hsub hx)).trans ((h i).2.2.1 r' m x hi).symm)

theorem mixture_blockMaps {c : B} {pt : Finset B} {s : I → MoveRule X Y B block obs n}
    (h : ∀ i, (s i).BlockMaps) : (MoveRule.mixture c pt s).BlockMaps := fun m => h m.1 m.2

theorem mixture_equivariant {c : B} {pt : Finset B} {s : I → MoveRule X Y B block obs n}
    (h : ∀ i, (s i).RotationEquivariant) : (MoveRule.mixture c pt s).RotationEquivariant := by
  intro a
  choose e he h2 using fun i => h i a
  refine ⟨sigmaHomeo (Equiv.refl I) e, sigmaHomeo_preserving (s' := s) (Equiv.refl I) e he, ?_⟩
  rintro r ⟨i, m⟩
  exact ⟨rfl, (h2 i r m).2.1, (h2 i r m).2.2.1, (h2 i r m).2.2.2⟩

theorem mixture_smoothMaps [Fintype X] [Fintype Y] {c : B} {pt : Finset B}
    {s : I → MoveRule X Y B block obs n} {C : ℝ} (h : ∀ i, (s i).SmoothMaps C) :
    (MoveRule.mixture c pt s).SmoothMaps C := by
  refine ⟨fun m => (h m.1).1 m.2, fun k => ?_⟩
  choose D hD using fun i => (h i).2 k
  have hle : ∀ i, D i ≤ ∑ i, |D i| := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨∑ i, |D i|, fun m => ?_⟩
  exact ⟨((hD m.1 m.2).1).mono (hle _), ((hD m.1 m.2).2).mono (hle _)⟩

theorem mixture_weightBounds [Fintype X] [Fintype Y] {c : B} {pt : Finset B}
    [Nonempty I] {s : I → MoveRule X Y B block obs n} {b C : ℝ}
    (hs : ∀ i, (s i).IsSelector) (h : ∀ i, (s i).WeightBounds b C) :
    (MoveRule.mixture c pt s).WeightBounds b C := by
  have hone : ((MoveRule.mixture c pt s).pass ∘ splitState) =
      (s (Classical.arbitrary I)).pass ∘ splitState := by
    funext r
    exact ((hs _).1 _).symm
  refine ⟨hone ▸ (h _).1, fun r m => (h m.1).2.1 r m.2, fun m => (h m.1).2.2.1 m.2, fun k => ?_⟩
  choose D hD using fun i => (h i).2.2.2 k
  have hle : ∀ i, D i ≤ ∑ i, |D i| := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact ⟨∑ i, |D i|, fun m => (hD m.1 m.2).mono (hle _)⟩

/-- Matches of the candidates over a bijection give the match of the mixtures. P2:L1769. -/
theorem rulesAgree_mixture {X' Y' : Type*} {R R' : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {S : ℕ} {m : Match A A' S}
    (P : RulePatchMap block obs block' obs' m) {I' : Type} [Fintype I']
    {s : I → MoveRule X Y (Site R R) block obs n}
    {s' : I' → MoveRule X' Y' (Site R' R') block' obs' n} {paths : Bool}
    {c : Site R R} {c' : Site R' R'} {pt : Finset (Site R R)} {pt' : Finset (Site R' R')}
    (hpt : pt ⊆ neighbourhood A S) (hpt' : pt' ⊆ neighbourhood A' S)
    (hh : ∀ x : neighbourhood A S, x.val ∈ pt ↔ (m.equiv x).val ∈ pt')
    (π : I ≃ I') (h : ∀ i, P.rulesAgree (s i) (s' (π i)) paths) :
    P.rulesAgree (MoveRule.mixture c pt s) (MoveRule.mixture c' pt' s') paths := by
  choose h1 h2 h3 h4 e he h5 h6 using h
  refine ⟨hpt, hpt', hh, fun x => ?_, sigmaHomeo π e, sigmaHomeo_preserving π e he, ?_, ?_⟩
  · simp only [MoveRule.mixture, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨π i, (h4 i x).mp hi⟩
    · rintro ⟨k, hk⟩
      obtain ⟨i, rfl⟩ := π.surjective k
      exact ⟨i, (h4 i x).mpr hk⟩
  · rintro ⟨i, mark⟩
    exact h5 i mark
  · intro r r' hr
    refine ⟨rfl, ?_⟩
    rintro ⟨i, mark⟩
    exact (h6 i r r' hr).2 mark

end
end SigmaModel.Compact
