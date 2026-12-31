module

public import SigmaModel.Proofs.Gap.TerminalPathLaw.Paths
public import SigmaModel.Proofs.Gap.TerminalPathLaw.Domination
public import SigmaModel.Proofs.Prob.Rotation.RestrictedRotation

/-!
# The laws of the field along the three arcs of `GapTerminalPathLaw` (P2:L6217–6224)

The density `ρ` of the terminal law and the density `σ` of the terminal law without the incident
bonds enter only through their comparison on fields with short chords which agree off the
interior.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapTerminalPathLaw

open Compact Del

variable {R n : ℕ} [NeZero R]

/-- The fields with all chords at most `c`. -/
@[expose] def short (R n : ℕ) (c : ℝ) : Set (Config (Site R R) n) := {q | ∀ e, chord q e ≤ c}

omit [NeZero R] in
theorem measurableSet_short [NeZero R] (c : ℝ) : MeasurableSet (short R n c) := by
  have : short R n c = ⋂ e : Bond R, {q | chord q e ≤ c} := by ext q; simp [short]
  rw [this]
  refine MeasurableSet.iInter fun e => (isClosed_le ?_ continuous_const).measurableSet
  unfold chord
  exact ((continuous_subtype_val.comp (continuous_apply e.1)).sub
    (continuous_subtype_val.comp (continuous_apply e.tip))).norm

/-- The data of a density comparison: two measurable densities on fields. -/
structure Comparison (I : Finset (Site R R)) (ρ σ : Config (Site R R) n → ℝ≥0∞)
    (c : ℝ) (C : ℝ≥0∞) : Prop where
  left : Measurable ρ
  right : Measurable σ
  le : ∀ q ∈ short R n c, ∀ v ∈ short R n c, agreesOff I q v → ρ q ≤ C * σ v

/-- The two end arcs, P2:L6217. -/
theorem end_arc {O A : Type*} [MeasurableSpace O] [MeasurableSpace A] (hn : 0 < n)
    {act : ℝ × (O × Sph n) → Sph n} (hact : Measurable act) {B : Set O}
    {I : Finset (Site R R)} {ρ σ : Config (Site R R) n → ℝ≥0∞} {c d : ℝ} {C : ℝ≥0∞}
    (h : Comparison I ρ σ d C) (hcd : c ≤ d)
    {P : Measure A} [SFinite P] {M : Measure (I → O)} [IsProbabilityMeasure M]
    (hM : ∀ᵐ o ∂M, ∀ i, o i ∈ B) {τ : ℝ}
    (hpres : ∀ o ∈ B, MeasurePreserving (fun q => act (τ, (o, q))) (sphUnif n) (sphUnif n))
    (hshort : ∀ o : I → O, (∀ i, o i ∈ B) → ∀ q ∈ short R n c, turn act I τ o q ∈ short R n d)
    {f : A → Config (Site R R) n} (hf : Measurable f)
    (hlaw : P.map f = (productUnif (Site R R) n).withDensity ρ)
    (hadm : ∀ᵐ a ∂P, f a ∈ short R n c) :
    (P.prod M).map (fun s => turn act I τ s.2 (f s.1)) ≤
      C • (productUnif (Site R R) n).withDensity σ := by
  have := isProbabilityMeasure_sphUnif hn
  have hm (o : I → O) : Measurable (fun q => turn act I τ o q) :=
    measurable_turn hact I measurable_const measurable_const measurable_id
  refine map_prod_le (measurable_turn hact I measurable_const measurable_snd
    (hf.comp measurable_fst)) (hM.mono fun o ho => ?_)
  have e : P.map (fun a => turn act I τ o (f a)) =
      ((productUnif (Site R R) n).withDensity ρ).map (turn act I τ o) := by
    rw [← hlaw, Measure.map_map (hm o) hf]
    rfl
  change P.map (fun a => turn act I τ o (f a)) ≤ _
  rw [e]
  have hT : MeasurePreserving (turn act I τ o) (productUnif (Site R R) n)
      (productUnif (Site R R) n) := by
    refine measurePreserving_pi (fun _ : Site R R => sphUnif n) (fun _ => sphUnif n)
      (f := fun x y => if h : x ∈ I then act (τ, (o ⟨x, h⟩, y)) else y) fun x => ?_
    by_cases hx : x ∈ I
    · simp only [dite_eq_left hx]
      exact hpres _ (ho ⟨x, hx⟩)
    · simp only [dite_eq_right hx]
      exact MeasurePreserving.id _
  refine map_le_of_density hT h.left h.right ?_
  have hae : ∀ᵐ q ∂(productUnif (Site R R) n).withDensity ρ, q ∈ short R n c := by
    rw [← hlaw]
    exact (ae_map_iff hf.aemeasurable (measurableSet_short c)).2 hadm
  refine hae.mono fun q hq => h.le q (fun e => (hq e).trans hcd) _ (hshort o ho q hq) ?_
  intro x hx
  exact (turn_of_notMem act τ o q hx).symm

/-- The middle arc, P2:L6219–6223. -/
theorem middle_arc {O A : Type} [MeasurableSpace O] [MeasurableSpace A] (hn : 0 < n)
    {act : ℝ × (O × Sph n) → Sph n} (hact : Measurable act) {η : Measure O}
    [IsProbabilityMeasure η] {B : Set O} (hB : MeasurableSet B) (hB0 : η B ≠ 0)
    (hunif : ∀ q, η.map (fun o => act (1, (o, q))) = sphUnif n)
    {I : Finset (Site R R)} {ρ σ : Config (Site R R) n → ℝ≥0∞} {c d : ℝ} {C : ℝ≥0∞}
    (h : Comparison I ρ σ d C) (hcd : c ≤ d)
    {P : Measure A} [IsProbabilityMeasure P] {f G : A → Config (Site R R) n}
    (hf : Measurable f) (hG : Measurable G)
    (hlaw : P.map f = (productUnif (Site R R) n).withDensity ρ)
    (hadm : ∀ᵐ a ∂P, f a ∈ short R n c) (hoff : ∀ᵐ a ∂P, ∀ x ∉ I, G a x = f a x)
    (hshort : ∀ᵐ s ∂P.prod (Measure.pi fun _ : I => normalize (η.restrict B)),
      turn act I 1 s.2 (G s.1) ∈ short R n d) :
    (P.prod (Measure.pi fun _ : I => normalize (η.restrict B))).map
        (fun s => turn act I 1 s.2 (G s.1)) ≤
      ((η B)⁻¹ ^ I.card * C) • (productUnif (Site R R) n).withDensity σ := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (normalize (η.restrict B)) :=
    isProbabilityMeasure_normalize (by simpa using hB0) (measure_ne_top _ _)
  set M := Measure.pi fun _ : I => normalize (η.restrict B) with hM
  set μI := productUnif I n with hμI
  have : IsProbabilityMeasure μI := by rw [hμI]; unfold productUnif; infer_instance
  have hrot := ProbRestrictedRotation.proof A I O n hn P η (fun z => act (1, z))
    (fun a (i : I) => G a i.1) B (hact.comp measurable_prodMk_left)
    (Measurable.of_eval fun i => (measurable_pi_apply _).comp hG) hB hB0 hunif
  rw [Fintype.card_coe, ← hM, ← hμI] at hrot
  set Φ : A × (I → O) → A × (I → Sph n) :=
    fun z => (z.1, fun i => act (1, (z.2 i, G z.1 i.1))) with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => hact.comp
      (measurable_const.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk ?_)))
    exact (measurable_pi_apply _).comp (hG.comp measurable_fst)
  set Ψ : A × (I → Sph n) → Config (Site R R) n := fun z => glueOn I (f z.1, z.2) with hΨ
  have hΨm : Measurable Ψ :=
    (measurable_glueOn I).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have hym : Measurable (fun s : A × (I → O) => turn act I 1 s.2 (G s.1)) :=
    measurable_turn hact I measurable_const measurable_snd (hG.comp measurable_fst)
  have e : (P.prod M).map (fun s => turn act I 1 s.2 (G s.1)) =
      ((P.prod M).map Φ).map Ψ := by
    rw [Measure.map_map hΨm hΦm]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hoff] with s hs
    funext x
    simp only [Function.comp_apply, hΦ, hΨ, glueOn, turn]
    split_ifs with hx
    · rfl
    · exact hs x hx
  have e2 : (P.prod μI).map Ψ =
      (((productUnif (Site R R) n).withDensity ρ).prod μI).map (glueOn I) := by
    have : ((productUnif (Site R R) n).withDensity ρ).prod μI =
        (P.prod μI).map (Prod.map f id) := by
      rw [← Measure.map_prod_map _ _ hf measurable_id, hlaw, Measure.map_id]
    rw [this, Measure.map_map (measurable_glueOn I) (hf.prodMap measurable_id)]
    rfl
  have hle : (P.prod M).map (fun s => turn act I 1 s.2 (G s.1)) ≤
      (η B)⁻¹ ^ I.card • (((productUnif (Site R R) n).withDensity ρ).prod μI).map (glueOn I) := by
    rw [e, ← e2]
    refine (Measure.map_mono hrot hΨm).trans_eq ?_
    exact Measure.map_smul _ hΨm.aemeasurable
  refine Measure.le_iff.2 fun E hE => ?_
  have hV := measurableSet_short (R := R) (n := n) d
  have hsupp : (P.prod M).map (fun s => turn act I 1 s.2 (G s.1)) E =
      (P.prod M).map (fun s => turn act I 1 s.2 (G s.1)) (E ∩ short R n d) := by
    refine (measure_inter_conull ?_).symm
    exact (ae_map_iff hym.aemeasurable hV).2 hshort
  have hae : ∀ᵐ q ∂(productUnif (Site R R) n).withDensity ρ, q ∈ short R n c := by
    rw [← hlaw]
    exact (ae_map_iff hf.aemeasurable (measurableSet_short c)).2 hadm
  have hglue := glue_le_of_density I (sphUnif n) h.left h.right (measurableSet_short c) hV hae
    (C := C) (fun q hq v hv hqv => h.le q (fun e => (hq e).trans hcd) v hv hqv) hE
  rw [hsupp]
  refine (Measure.le_iff'.1 hle _).trans ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_right hglue _

end SigmaModel.GapTerminalPathLaw
