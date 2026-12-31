module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.BandGeometry
public import SigmaModel.Proofs.Tilt.CumulantDiameter.SplitLaws

/-! Laws of the microscopic footprint tests for `TiltCumulantDiameter`, P2:L5249–5251. -/

public section

open Finset MeasureTheory SigmaModel.Tilt

namespace SigmaModel.TiltCumulantDiameter

private theorem continuous_glue {R n : ℕ} (S : Finset (Site R R))
    (q₀ : Config (Site R R) n) :
    Continuous (fun q : Config S n => glue S q q₀) := by
  apply continuous_pi
  intro y
  by_cases h : y ∈ S
  · have he : (fun q : Config S n => glue S q q₀ y) = fun q => q ⟨y, h⟩ := by
      funext q
      exact dite_eq_left h
    rw [he]
    exact continuous_apply _
  · have he : (fun q : Config S n => glue S q q₀ y) = fun _ => q₀ y := by
      funext q
      exact dite_eq_right h
    rw [he]
    exact continuous_const

/-- The cumulant of the original tests can be read on the two restricted bands.
The independent band laws make its comparison cumulant vanish, and both laws
retain the individual moments needed for the perturbation bound. -/
theorem exists_footprint_laws {n m L J j p : ℕ} [NeZero (m * L^J)] (hn : 0 < n)
    {β : ℝ} {A : Finset (Site 0 0)}
    {X : Config (Site (m * L^J) (m * L^J)) n → Site (m * L^j) (m * L^j) → Amb n}
    (hX : MicroscopicRead n L J m j β X) (u : A × Fin n → ℂ) (x : Fin p → Site m m)
    (I : Finset (Fin p)) (hI : I.Nonempty) (hIc : I ≠ univ) :
    let F := fun i => footprint L J j A (x i)
    let S := bandSites F I
    let T := bandSites F (univ \ I)
    let Y := fun i => complexTest L j A X u (x i)
    let P := torusLaw β (m * L^J) (m * L^J) n
    ∃ (Z : Fin p → Config S n × Config T n → ℂ)
      (μ ν : ProbabilityMeasure (Config S n × Config T n)),
      Bg.tv (μ : Measure (Config S n × Config T n)) (ν : Measure (Config S n × Config T n)) =
        countBandTV (n := n) β S T ∧
      (∀ i, Continuous (Z i)) ∧
      Bg.jointCumulant P Y = Bg.jointCumulant (μ : Measure (Config S n × Config T n)) Z ∧
      Bg.jointCumulant (ν : Measure (Config S n × Config T n)) Z = 0 ∧
      ∀ i k, let M := ∫ q, ‖Y i q‖ ^ k ∂P
        (∫ z, ‖Z i z‖ ^ k ∂(μ : Measure (Config S n × Config T n))) = M ∧
        (∫ z, ‖Z i z‖ ^ k ∂(ν : Measure (Config S n × Config T n))) = M := by
  classical
  dsimp only
  let F := fun i => footprint L J j A (x i)
  let S := bandSites F I
  let T := bandSites F (univ \ I)
  let Ω := Config (Site (m * L^J) (m * L^J)) n
  let r := fun (q : Ω) (y : S) => q y
  let s := fun (q : Ω) (y : T) => q y
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
  have hs : Measurable s := Measurable.of_eval fun _ => measurable_pi_apply _
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨e⟩ : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let q₀ : Ω := fun _ => e
  let Y := fun i => complexTest L j A X u (x i)
  let f := fun i q => Y i (glue S q q₀)
  let g := fun i q => Y i (glue T q q₀)
  have hY (i : Fin p) : Continuous (Y i) :=
    continuous_complexTest (continuous_microscopicRead hX) L j A u (x i)
  have hrep (i : Fin p) (q : Ω) : Y i q = if i ∈ I then f i (r q) else g i (s q) := by
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi]
      apply test_eq_of_agree hX
      intro y hy
      have h : y ∈ S := mem_bandSites.mpr ⟨i, hi, hy⟩
      simp [glue, h, r]
    · rw [ite_eq_right hi]
      apply test_eq_of_agree hX
      intro y hy
      have h : y ∈ T := mem_bandSites.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, hy⟩
      simp [glue, h, s]
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P := torusLaw β (m * L^J) (m * L^J) n
  let : IsProbabilityMeasure P := isProbabilityMeasure_torusLaw hn β _ _
  obtain ⟨Z, μ, ν, hμ, hν, hc, he, hz, hM⟩ := exists_split_laws P r s hr hs I hI hIc Y f g
    (fun i => (hY i).comp (continuous_glue S q₀))
    (fun i => (hY i).comp (continuous_glue T q₀)) hrep
  refine ⟨Z, μ, ν, ?_, hc, he, hz, hM⟩
  rw [hμ, hν]
  rfl

end SigmaModel.TiltCumulantDiameter
