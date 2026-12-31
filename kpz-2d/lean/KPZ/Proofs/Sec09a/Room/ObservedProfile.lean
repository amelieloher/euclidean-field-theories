module

public import KPZ.Proofs.Sec09a.Room.Regional
public import KPZ.Proofs.Sec09a.Room.Redraw
import KPZ.Proofs.Sec09a.Room.ProfileLaw

/-!
# Transferring a neighbour profile from its regional versions

A profile is the supremum of countably many sums, with the two summands
measurable on their respective sides of the redraw cut. This implements the
data dependence in Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem observed_profile_law {Ω X : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (regions : MeasurableSpace Ω × MeasurableSpace Ω) (hn : regions.2 ≤ mΩ)
    (F : (RegionalSample Ω regions.1 × X) × RegionalSample Ω regions.2 → ℝ)
    [MeasurableSpace X] (hF : Measurable F) {U : Ω → ℝ} (a : Ω) (x : X)
    (he : (fun ω => F ((⟨a⟩, x), ⟨ω⟩)) =ᵐ[P] U) :
    IdentDistrib (fun v => F ((⟨a⟩, x), v)) U
      (P.map (fun ω => (⟨ω⟩ : RegionalSample Ω regions.2))) P := by
  let : MeasurableSpace Ω := mΩ
  let V (v : RegionalSample Ω regions.2) := F ((⟨a⟩, x), v)
  have hV : Measurable V := hF.comp measurable_prodMk_left
  have hc : Measurable (fun ω : Ω => (⟨ω⟩ : RegionalSample Ω regions.2)) := by
    rw [measurable_iff_comap_le]
    change (regions.2.comap RegionalSample.val).comap _ ≤ mΩ
    rw [MeasurableSpace.comap_comp]
    change regions.2.comap id ≤ mΩ
    simpa only [MeasurableSpace.comap_id] using hn
  exact ⟨hV.aemeasurable, (hV.comp hc).aemeasurable.congr he,
    (Measure.map_map hV hc).trans (Measure.map_congr he)⟩

/-- The actual deviation of the profile from its median under redraw is
controlled by the conditional information at the cut. -/
public theorem observed_profile_bound {Ω E X : Type}
    [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Ω × E)) [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.fst = P) (regions : MeasurableSpace Ω × MeasurableSpace Ω)
    (hm : regions.1 ≤ mΩ) (hn : regions.2 ≤ mΩ) (hind : Indep regions.1 regions.2 P)
    {idx : Ω × E → X} (hi : Measurable idx)
    (hinfo : condMutualInfo μ idx (regions.2.comap Prod.fst) (regions.1.comap Prod.fst) ≠ ⊤)
    (O : Ω → X → ℕ → ℝ) (N : Ω → X → ℕ → ℝ)
    (O' : RegionalSample Ω regions.1 → X → ℕ → ℝ) (N' : RegionalSample Ω regions.2 → X → ℕ → ℝ)
    (hO' : ∀ x j, Measurable fun ω => O' ω x j) (hN' : ∀ x j, Measurable fun ω => N' ω x j)
    (hO : ∀ᵐ ω ∂P, ∀ x j, O' ⟨ω⟩ x j = O ω x j)
    (hN : ∀ᵐ ω ∂P, ∀ x j, N' ⟨ω⟩ x j = N ω x j)
    {b k δ : ℝ} (hb : 0 < b) (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ht : ∀ x ω,
      let U (v : Ω) := ⨆ j, O ω x j + N v x j
      ∀ z : ℝ, 0 ≤ z →
        P.real {v | z * b < |U v - lowerMedian P U|} ≤
          2 * Real.exp (-(k * min (z ^ 2) z))) :
    let D (p : Ω × E) :=
      let U (v : Ω) := ⨆ j, O p.1 (idx p) j + N v (idx p) j
      |U p.1 - lowerMedian P U|
    Integrable D μ ∧ (∫ p, D p ∂μ) ≤ b * (δ +
      ((condMutualInfo μ idx (regions.2.comap Prod.fst) (regions.1.comap Prod.fst)).toReal + Real.log 3) / (k / 2 * δ)) := by
  let : MeasurableSpace Ω := mΩ
  let G := RegionalSample Ω regions.1
  let A := RegionalSample Ω regions.2
  let R (p : Ω × E) : G × X := (observe regions.1 p, idx p)
  let F (q : (G × X) × A) := ⨆ j, O' q.1.1 q.1.2 j + N' q.2 q.1.2 j
  have hF : Measurable F := by
    have H₀ (j : ℕ) : Measurable (fun p : G × X => O' p.1 p.2 j) :=
      measurable_from_prod_countable_left (fun x => hO' x j)
    have H₁ (j : ℕ) : Measurable (fun p : A × X => N' p.1 p.2 j) :=
      measurable_from_prod_countable_left (fun x => hN' x j)
    exact Measurable.iSup fun j => ((H₀ j).comp measurable_fst).add
      ((H₁ j).comp (measurable_snd.prodMk measurable_fst.snd))
  have hg := measurable_observe (E := E) hm
  have ha := measurable_observe (E := E) hn
  have hR : Measurable R := hg.prodMk hi
  let ν := μ.map (observe (E := E) regions.2)
  have hν : ν = P.map (fun ω => (⟨ω⟩ : A)) := by
    let f (ω : Ω) : A := ⟨ω⟩
    have hf : Measurable f := by
      rw [measurable_iff_comap_le]
      change (regions.2.comap RegionalSample.val).comap f ≤ _
      rw [MeasurableSpace.comap_comp]
      change regions.2.comap id ≤ mΩ
      simpa only [MeasurableSpace.comap_id] using hn
    change μ.map (f ∘ Prod.fst) = P.map f
    rw [← Measure.map_map hf measurable_fst, hμ]
  have hOμ : ∀ᵐ p ∂μ, ∀ x j, O' ⟨p.1⟩ x j = O p.1 x j :=
    ae_of_ae_map measurable_fst.aemeasurable (hμ ▸ hO)
  have hNμ : ∀ᵐ p ∂μ, ∀ x j, N' ⟨p.1⟩ x j = N p.1 x j :=
    ae_of_ae_map measurable_fst.aemeasurable (hμ ▸ hN)
  have hid {p : Ω × E} (hp : ∀ x j, O' ⟨p.1⟩ x j = O p.1 x j) :
      IdentDistrib (fun v => F (R p, v)) (fun v => ⨆ j, O p.1 (idx p) j + N v (idx p) j) ν P := by
    rw [hν]
    apply observed_profile_law regions hn F hF p.1 (idx p)
    filter_upwards [hN] with ω hω
    dsimp only [F]
    simp_rw [hp, hω]
  have hmF : Measurable (fun g : G × X => lowerMedian ν (fun v => F (g, v))) :=
    measurable_lowerMedian ν hF
  have htail (z : ℝ) (hz : 0 ≤ z) : ∀ᵐ g ∂μ.map R,
      ν.real {c | z * b < |F (g, c) - lowerMedian ν (fun v => F (g, v))|} ≤
        2 * Real.exp (-(k * min (z ^ 2) z)) := by
    have hset : MeasurableSet {q : (G × X) × A |
        z * b < |F q - lowerMedian ν (fun v => F (q.1, v))|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (hF.sub (hmF.comp measurable_fst)))
    have hprob : Measurable fun g : G × X =>
        ν.real {c | z * b < |F (g, c) - lowerMedian ν (fun v => F (g, v))|} :=
      (measurable_measure_prodMk_left hset).ennreal_toReal
    apply (ae_map_iff hR.aemeasurable (measurableSet_le hprob measurable_const)).mpr
    filter_upwards [hOμ] with p hp
    let U : Ω → ℝ := fun v => ⨆ j, O p.1 (idx p) j + N v (idx p) j
    have hd := hid hp
    have heq : ν.real {c | z * b < |F (R p, c) - lowerMedian ν (fun v => F (R p, v))|} =
        P.real {v | z * b < |U v - lowerMedian P U|} := by
      rw [lowerMedian_eq_of_identDistrib hd]
      exact congrArg ENNReal.toReal (hd.measure_mem_eq
        (s := {v | z * b < |v - lowerMedian P U|})
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((measurable_id : Measurable (id : ℝ → ℝ)).sub_const (lowerMedian P U)))))
    rw [heq]
    exact ht (idx p) p.1 z hz
  have hInfo : condMutualInfo μ idx (MeasurableSpace.comap (observe (E := E) regions.2) inferInstance)
      (MeasurableSpace.comap (observe (E := E) regions.1) inferInstance) ≠ ⊤ := by
    rw [observe_comap, observe_comap]
    exact hinfo
  obtain ⟨hD, hDb⟩ := profile_redraw_bound μ hi hg ha (observed_indep hm hn hμ hind)
    hInfo hF hb hk hδ hδ₁ htail
  have hDae : (fun p : Ω × E =>
      |F (R p, observe regions.2 p) - lowerMedian ν (fun v => F (R p, v))|) =ᵐ[μ]
      (fun p =>
        let U (v : Ω) := ⨆ j, O p.1 (idx p) j + N v (idx p) j
        |U p.1 - lowerMedian P U|) := by
    filter_upwards [hOμ, hNμ] with p hp hq
    have hmed := lowerMedian_eq_of_identDistrib (hid hp)
    rw [hmed]
    dsimp only [F, R, observe]
    simp_rw [hp, hq]
  refine ⟨hD.congr hDae, ?_⟩
  rw [← integral_congr_ae hDae]
  simpa only [observe_comap] using hDb

end KPZ.Room
