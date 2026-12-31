module

public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSigma
public import SigmaModel.Statements.Moves.ObservationSelectors

/-!
# The rule made from a finite list of candidates (P2:L1708–1760)

Every selector of Section 4 of Paper 2 chooses one of finitely many candidates with uniform
probability (P2:L1708) and then applies the candidate: a marked rule with its own mark law,
maps and selection weight. This file defines that rule, `mixture`, and shows that each property
asked of a selector passes from the candidates to the mixture. A candidate is a `MoveRule`
whose pass is one and whose `fail` is the selection weight `w_j` of P2:L1748; the normalisation
of the weights (P2:L1754–1758) is `MoveRule.normalised`, applied to the mixture by the
assemblies.

No geometry of the torus is used: it holds for any block maps. The matching and the symmetries
of the mixture are in `MixtureMatch`.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.MovesMixture

/-! ### Small facts on `smoothBound` -/

theorem smoothBound_of_le {X E : Type*} [Fintype X] {n : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Config X n → E} {m : ℕ} {C C' : ℝ} (h : smoothBound F m C)
    (hC : C ≤ C') : smoothBound F m C' :=
  ⟨h.1, fun q k hk => (h.2 q k hk).trans hC⟩

/-- A finite number of bounds of every order have a common bound. -/
theorem exists_smoothBound_uniform {X E ι : Type*} [Fintype X] {n : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {M : ι → Type*} {F : (i : ι) → M i → Config X n → E}
    (h : ∀ (i : ι) (m : ℕ), ∃ D : ℝ, ∀ z, smoothBound (F i z) m D) (m : ℕ) :
    ∃ D : ℝ, ∀ i z, smoothBound (F i z) m D := by
  have := Fintype.ofFinite ι
  choose D hD using fun i => h i m
  refine ⟨∑ i, |D i|, fun i z => smoothBound_of_le (hD i z) ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem isOpen_ambientChart_univ' {X : Type*} [Finite X] {n : ℕ} :
    IsOpen (ambientChart (Set.univ : Set (Config X n))) := by
  have : ambientChart (Set.univ : Set (Config X n)) = ⋂ x, {v | v x ≠ 0} := by
    ext v
    simp [ambientChart]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const

theorem coe_mem_ambientChart {X : Type*} {n : ℕ} (q : Config X n) :
    (fun x => (q x : Amb n)) ∈ ambientChart (Set.univ : Set (Config X n)) :=
  ⟨fun x h => by
    have h1 := norm_eq_of_mem_sphere (q x)
    have h2 : (q x : Amb n) = 0 := h
    rw [h2] at h1
    simp at h1, trivial⟩

theorem smoothBound_const {X : Type*} [Fintype X] {n : ℕ} (a C : ℝ) (m : ℕ) (hC : |a| ≤ C) :
    smoothBound (fun _ : Config X n => a) m C := by
  have he : ∀ v ∈ ambientChart (Set.univ : Set (Config X n)),
      normalizedExtension (fun _ : Config X n => a) v = a := by
    intro v hv
    obtain ⟨h, -⟩ := hv
    rw [normalizedExtension, dite_eq_left h]
  refine ⟨contDiffOn_const.congr he, fun q k _ => ?_⟩
  have hev : normalizedExtension (fun _ : Config X n => a)
      =ᶠ[nhds (fun x => (q x : Amb n))] fun _ => a :=
    Filter.eventually_of_mem (isOpen_ambientChart_univ'.mem_nhds (coe_mem_ambientChart q)) he
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]
    simpa using hC
  · rw [iteratedFDeriv_const_of_ne hk.ne']
    simpa using (abs_nonneg a).trans hC

/-! ### The mixture -/

variable {X Y B : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
  {ι : Type} [Fintype ι]

/-- Choose a candidate uniformly and apply it. The pass is one, as for a selector; the centre,
the moving set and the patch are given. -/
@[expose] noncomputable def mixture (c : ι → MoveRule X Y B block obs n) (centre : B)
    (moving patch : Finset B) : MoveRule X Y B block obs n where
  Mark := Σ i, (c i).Mark
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := mixtureLaw fun i => (c i).reference
  kind z := (c z.1).kind z.2
  centre := centre
  moving := moving
  patch := patch
  pass _ := 1
  fail z := (c z.2.1).fail (z.1, z.2.2)
  fineMap z := (c z.1).fineMap z.2
  fibreMap z := (c z.1).fibreMap z.2
  path z := (c z.1).path z.2

variable {c : ι → MoveRule X Y B block obs n} {centre : B} {moving patch : Finset B}

theorem mixture_support {r : Config X n × Config Y n} {i : ι} {z : (c i).Mark}
    (h : (r, (⟨i, z⟩ : (mixture c centre moving patch).Mark)) ∈
      (mixture c centre moving patch).support) : (r, z) ∈ (c i).support := by
  let e : (Config X n × Config Y n) × (c i).Mark →
      (Config X n × Config Y n) × (Σ j, (c j).Mark) :=
    Prod.map id (Sigma.mk (β := fun j => (c j).Mark) i)
  have he : IsOpenMap e := IsOpenMap.id.prodMap isOpenMap_sigmaMk
  have hc : Continuous e := continuous_id.prodMap continuous_sigmaMk
  exact he.preimage_closure_subset_closure_preimage
    (s := {w : (Config X n × Config Y n) × (Σ j, (c j).Mark) |
      0 < (c w.2.1).fail (w.1, w.2.2)}) h

theorem integrable_fail {j : MoveRule X Y B block obs n} (hs : j.IsSelector) {C : ℝ}
    (hC : ∀ r mark, j.fail (r, mark) ≤ C) (r : Config X n × Config Y n) :
    Integrable (fun mark => j.fail (r, mark)) j.reference := by
  have := hs.2.1
  have hm : Measurable fun mark : j.Mark => j.fail (r, mark) :=
    hs.2.2.2.2.1.comp measurable_prodMk_left
  refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hs.2.2.2.2.2.2.2.2 _)]
  exact hC r z

theorem mixture_mass (hs : ∀ i, (c i).IsSelector) {C : ℝ}
    (hC : ∀ i r mark, (c i).fail (r, mark) ≤ C) (r : Config X n × Config Y n) :
    (mixture c centre moving patch).mass r =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (c i).mass r :=
  integral_mixtureLaw (fun i => (c i).reference)
    (f := fun z : Σ i, (c i).Mark => (c z.1).fail (r, z.2))
    (fun i => integrable_fail (hs i) (hC i) r)

/-- The mass of one candidate, with its probability, is below the mass of the mixture. -/
theorem le_mixture_mass (hs : ∀ i, (c i).IsSelector) {C : ℝ}
    (hC : ∀ i r mark, (c i).fail (r, mark) ≤ C) (r : Config X n × Config Y n) (i : ι) {m : ℝ}
    (hm : m ≤ (c i).mass r) :
    (Fintype.card ι : ℝ)⁻¹ * m ≤ (mixture c centre moving patch).mass r := by
  rw [mixture_mass hs hC]
  refine mul_le_mul_of_nonneg_left (hm.trans ?_) (by positivity)
  exact Finset.single_le_sum (f := fun i => (c i).mass r)
    (fun k _ => integral_nonneg fun _ => (hs k).2.2.2.2.2.2.2.2 _) (Finset.mem_univ i)

theorem isSelector_mixture [Nonempty ι] (hs : ∀ i, (c i).IsSelector) :
    (mixture c centre moving patch).IsSelector := by
  have hp : ∀ i, IsProbabilityMeasure (c i).reference := fun i => (hs i).2.1
  have hb : ∀ i, BorelSpace (c i).Mark := fun i => (hs i).2.2.1
  refine ⟨fun _ => rfl, isProbabilityMeasure_mixtureLaw _, borelSpace_sigma, ?_, ?_, ?_, ?_, ?_,
    fun z => (hs z.2.1).2.2.2.2.2.2.2.2 _⟩
  · have hr : ∀ i, (c i).MarkRegular := fun i => (hs i).2.2.2.1
    have hk : ∀ i, CompactSpace (c i).Mark := fun i => (hr i).1
    refine ⟨inferInstanceAs (CompactSpace (Σ i, (c i).Mark)), ?_, ?_⟩
    · have hc : Continuous fun w : Σ i, (c i).Mark × (Config X n × Config Y n) =>
          ((c w.1).map w.2.1).symm w.2.2 := continuous_sigma fun i => (hr i).2.1
      exact hc.comp (Homeomorph.sigmaProdDistrib
        (X := fun i => (c i).Mark) (Y := Config X n × Config Y n)).continuous
    · rintro ⟨i, z⟩ hz
      exact (hr i).2.2 z hz
  · have h : Measurable fun w : (Σ i, (c i).Mark) × (Config X n × Config Y n) =>
        (c w.1.1).fail (w.2, w.1.2) :=
      measurable_sigma_prod fun i => (hs i).2.2.2.2.1.comp measurable_swap
    exact h.comp measurable_swap
  · exact measurable_sigma_prod (α := fun i => (c i).Mark) (β := Config X n × Config Y n)
      (f := fun w => (c w.1.1).map w.1.2 w.2) fun i => (hs i).2.2.2.2.2.1
  · exact measurable_sigma_prod (α := fun i => (c i).Mark) (β := Config X n × Config Y n)
      (f := fun w => ((c w.1.1).map w.1.2).symm w.2) fun i => (hs i).2.2.2.2.2.2.1
  · exact measurable_sigma_prod (α := fun i => (c i).Mark) (β := ℝ × (Config X n × Config Y n))
      (f := fun w => (c w.1.1).path w.1.2 w.2.1 w.2.2) fun i => (hs i).2.2.2.2.2.2.2.1

theorem local_mixture (hmp : moving ⊆ patch) (hl : ∀ i, (c i).Local)
    (hm : ∀ i, (c i).moving ⊆ moving) (hp : ∀ i, (c i).patch ⊆ patch) :
    (mixture c centre moving patch).Local := by
  refine ⟨hmp, ?_, ?_, fun r r' hx hy => ⟨rfl, ?_, ?_, ?_⟩⟩
  · rintro r ⟨i, z⟩ x hn
    exact (hl i).2.1 r z x fun h => hn (hm i h)
  · rintro r ⟨i, z⟩ y hn
    exact (hl i).2.2.1 r z y fun h => hn (hm i h)
  · rintro ⟨i, z⟩
    exact ((hl i).2.2.2 r r' (fun x h => hx x (hp i h)) (fun y h => hy y (hp i h))).2.1 z
  · rintro ⟨i, z⟩ x h
    by_cases hi : block x ∈ (c i).moving
    · exact ((hl i).2.2.2 r r' (fun x h => hx x (hp i h))
        (fun y h => hy y (hp i h))).2.2.1 z x hi
    · change (((c i).map z) r).1 x = (((c i).map z) r').1 x
      rw [(hl i).2.1 r z x hi, (hl i).2.1 r' z x hi]
      exact hx x (hmp h)
  · rintro ⟨i, z⟩ y h
    by_cases hi : obs y ∈ (c i).moving
    · exact ((hl i).2.2.2 r r' (fun x h => hx x (hp i h))
        (fun y h => hy y (hp i h))).2.2.2 z y hi
    · change (((c i).map z) r).2 y = (((c i).map z) r').2 y
      rw [(hl i).2.2.1 r z y hi, (hl i).2.2.1 r' z y hi]
      exact hy y (hmp h)

theorem blockMaps_mixture (h : ∀ i, (c i).BlockMaps) :
    (mixture c centre moving patch).BlockMaps := by
  rintro ⟨i, z⟩
  exact h i z

theorem rotationEquivariant_mixture (hb : ∀ i, BorelSpace (c i).Mark)
    (h : ∀ i, (c i).RotationEquivariant) : (mixture c centre moving patch).RotationEquivariant := by
  intro a
  choose e he hr using fun i => h i a
  refine ⟨sigmaHomeomorph (Equiv.refl ι) e,
    measurePreserving_mixtureLaw (ν := fun i => (c i).reference)
      (ν' := fun i => (c i).reference) (Equiv.refl ι) e he, ?_⟩
  rintro r ⟨i, z⟩
  exact ⟨rfl, (hr i r z).2.1, (hr i r z).2.2.1, (hr i r z).2.2.2⟩

theorem smoothMaps_mixture [Fintype X] [Fintype Y] {C : ℝ} (h : ∀ i, (c i).SmoothMaps C) :
    (mixture c centre moving patch).SmoothMaps C := by
  refine ⟨?_, fun m => ?_⟩
  · rintro ⟨i, z⟩
    exact (h i).1 z
  · have h1 := exists_smoothBound_uniform (M := fun i => (c i).Mark)
      (F := fun i z (r : Config (X ⊕ Y) n) x => (stateMap ((c i).map z) r x : Amb n))
      (fun i m => ((h i).2 m).imp fun D hD z => (hD z).1) m
    have h2 := exists_smoothBound_uniform (M := fun i => (c i).Mark)
      (F := fun i z (r : Config (X ⊕ Y) n) x => (stateMap ((c i).map z).symm r x : Amb n))
      (fun i m => ((h i).2 m).imp fun D hD z => (hD z).2) m
    obtain ⟨D1, hD1⟩ := h1
    obtain ⟨D2, hD2⟩ := h2
    refine ⟨max D1 D2, ?_⟩
    rintro ⟨i, z⟩
    exact ⟨smoothBound_of_le (hD1 i z) (le_max_left _ _),
      smoothBound_of_le (hD2 i z) (le_max_right _ _)⟩

theorem weightBounds_mixture [Fintype X] [Fintype Y] {b C : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C)
    (h : ∀ i, (c i).WeightBounds b C) : (mixture c centre moving patch).WeightBounds b C := by
  have hbC : (1 : ℝ) ≤ b ^ C := Real.one_le_rpow hb (by linarith)
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · exact smoothBound_const 1 _ 9 (by
      rw [abs_one]
      exact one_le_mul_of_one_le_of_one_le hC hbC)
  · rintro r ⟨i, z⟩
    exact (h i).2.1 r z
  · rintro ⟨i, z⟩
    exact (h i).2.2.1 z
  · have h1 := exists_smoothBound_uniform (M := fun i => (c i).Mark)
      (F := fun i z (r : Config (X ⊕ Y) n) => (c i).fail (splitState r, z))
      (fun i m => (h i).2.2.2 m) k
    obtain ⟨D, hD⟩ := h1
    refine ⟨D, ?_⟩
    rintro ⟨i, z⟩
    exact hD i z

theorem descends_mixture {A : Config X n × Config Y n → ℝ}
    {D : Set (Config X n × Config Y n)} {c₀ : ℝ} (h : ∀ i, (c i).Descends A D c₀) :
    (mixture c centre moving patch).Descends A D c₀ := by
  rintro r ⟨i, z⟩ hs hr
  exact h i r z (mixture_support hs) hr

theorem pathMaps_mixture [Fintype X] [Fintype Y] {C : ℝ} (h : ∀ i, (c i).PathMaps C)
    (hm : ∀ i, (c i).moving ⊆ moving) : (mixture c centre moving patch).PathMaps C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, z⟩ r
    exact (h i).1 z r
  · rintro ⟨i, z⟩ t h0 h1
    obtain ⟨f, g, a, b, c', d, e, k⟩ := (h i).2.1 z t h0 h1
    exact ⟨f, g, fun r => ⟨(a r).1, (a r).2.1,
      fun x hx => (a r).2.2.1 x fun hh => hx (hm i hh),
      fun y hy => (a r).2.2.2 y fun hh => hy (hm i hh)⟩, b, c', d, e, k⟩
  · rintro ⟨i, z⟩ r x
    exact (h i).2.2.1 z r x
  · rintro ⟨i, z⟩ r s t h0 h1 h2 h3 x
    exact (h i).2.2.2 z r s t h0 h1 h2 h3 x

theorem pathDescent_mixture {A : Config X n × Config Y n → ℝ}
    {D : Set (Config X n × Config Y n)} {b C d : ℝ} (h : ∀ i, (c i).PathDescent A D b C d) :
    (mixture c centre moving patch).PathDescent A D b C d := by
  rintro r ⟨i, z⟩ hs hr
  exact h i r z (mixture_support hs) hr

theorem spinMoves_mixture {N : ℕ} [NeZero N] {block : Site N N → B}
    {c : ι → MoveRule (Site N N) Y B block obs n} {d : Tests} {U : Config (Site N N) n → ℝ}
    {kf Dsw : ℕ} {c₀ : ℝ} {paths : Bool} (h : ∀ i, (c i).SpinMoves d U kf Dsw c₀ paths)
    (hm : ∀ i, (c i).moving ⊆ moving) :
    (mixture c centre moving patch).SpinMoves d U kf Dsw c₀ paths := by
  rintro r ⟨i, z⟩ hs hr hk
  obtain ⟨y, hy, h1⟩ := h i r z (mixture_support hs) hr hk
  exact ⟨y, hm i hy, h1⟩

theorem noiseMoves_mixture {g : Grid} {c : ι → MoveRule g.X g.Y g.Y g.index id n}
    {centre : g.Y} {moving patch : Finset g.Y} {φ : ℝ → ℝ} {d : Tests} {drop : ℝ}
    {paths : Bool} (h : ∀ i, g.NoiseMoves φ d (c i) drop paths)
    (hm : ∀ i, (c i).moving ⊆ moving) :
    g.NoiseMoves φ d (mixture c centre moving patch) drop paths := by
  rintro r ⟨i, z⟩ hs hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i r z (mixture_support hs) hr
  refine ⟨h1, fun hk => ?_, h3, h4, h5⟩
  obtain ⟨e, y, hy, h6⟩ := h2 hk
  exact ⟨e, y, hm i hy, h6⟩

theorem chordMargin_mixture {N : ℕ} {block : Site N N → B}
    {c : ι → MoveRule (Site N N) Y B block obs n} {τ : ℝ} (h : ∀ i, (c i).ChordMargin τ) :
    (mixture c centre moving patch).ChordMargin τ := by
  rintro r ⟨i, z⟩ hs e
  exact h i r z (mixture_support hs) e

theorem kind_mixture {P : MoveKind → Prop} (h : ∀ i z, P ((c i).kind z)) :
    ∀ z, P ((mixture c centre moving patch).kind z) := fun z => h z.1 z.2

end SigmaModel.MovesMixture
