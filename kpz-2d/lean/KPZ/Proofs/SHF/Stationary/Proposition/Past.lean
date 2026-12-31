module

public import KPZ.Proofs.SHF.Stationary.Proposition.EvolSetup
public import Mathlib.Probability.Independence.Basic

/-!
# Step 4 of Proposition 4.1: the past measures and the future flow are independent

`paper-shf/sections/04-stationary.tex:160-162` (P4.1(v)). The measures `ν_u`, `u ≤ s`, are
functions of `ν_0` and of the flow during `(0, s]`; `ν_0` is independent of the whole flow, and
the flow during `(-∞, s]` is independent of the flow during `[s, ∞)` (Lemma 2.3, `LimitIndependence`).

* `indep_sup_of_indep`: `M ⊥ 𝒜 ∨ ℬ` and `𝒜 ⊥ ℬ` give `M ∨ 𝒜 ⊥ ℬ` (a π-system argument);
* `gT_le_past`: `σ(ν_0, (Z_q)_{q ∈ T_t}) ≤ σ(ν_0) ∨ σ(Z_q : t_q ≤ s)` for `t ≤ s`;
* `past_indep`: P4.1(v), for measures that are `gT`-measurable at positive times.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace KPZ.SHF.StationaryProof

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Grouping independent σ-algebras**: if `M ⊥ 𝒜 ∨ ℬ` (through a σ-algebra `C ≥ 𝒜, ℬ`) and
`𝒜 ⊥ ℬ`, then `M ∨ 𝒜 ⊥ ℬ`. -/
public theorem indep_sup_of_indep [IsProbabilityMeasure P] {M A B C : MeasurableSpace Ω}
    (hM : M ≤ mΩ) (hA : A ≤ mΩ) (hB : B ≤ mΩ) (hAC : A ≤ C) (hBC : B ≤ C)
    (hMC : Indep M C P) (hAB : Indep A B P) : Indep (M ⊔ A) B P := by
  let p1 : Set (Set Ω) := {s | ∃ a b, MeasurableSet[M] a ∧ MeasurableSet[A] b ∧ s = a ∩ b}
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ -
    refine ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', ?_⟩
    ext x
    simp only [mem_inter_iff]
    tauto
  have hgen : M ⊔ A = MeasurableSpace.generateFrom p1 := by
    refine le_antisymm (sup_le (fun a ha => ?_) fun b hb => ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨a, univ, ha, MeasurableSet.univ,
        (inter_univ a).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, b, MeasurableSet.univ, hb,
        (univ_inter b).symm⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact (le_sup_left (b := A) _ ha).inter (le_sup_right (a := M) _ hb)
  refine IndepSets.indep (sup_le hM hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
  rw [IndepSets_iff]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have hbc : MeasurableSet[C] (b ∩ c) := @MeasurableSet.inter Ω C b c (hAC _ hb) (hBC _ hc)
  have h1 := (Indep_iff M C P).1 hMC a (b ∩ c) ha hbc
  have h2 := (Indep_iff M C P).1 hMC a b ha (hAC _ hb)
  have h3 := (Indep_iff A B P).1 hAB b c hb hc
  rw [inter_assoc, h1, h3, h2, mul_assoc]

variable {ν₀ : Ω → Measure Plane} {Z : Flow Ω}

omit mΩ in
/-- `σ(ν_0, (Z_q)_{q ∈ T_t}) ≤ σ(ν_0) ∨ σ(Z_q : t_q ≤ s)` for `t ≤ s`. -/
public theorem gT_le_past {t s : ℝ} (hts : t ≤ s) :
    gT ν₀ Z t ≤ measureSigma ν₀ ⊔ flowSigma Z {q | q.1.2.1 ≤ s} := by
  let m : MeasurableSpace Ω := measureSigma ν₀ ⊔ flowSigma Z {q | q.1.2.1 ≤ s}
  have h1 : Measurable[m] ν₀ := (comap_measurable ν₀).mono le_sup_left le_rfl
  have h2 : ∀ q : TestsIn t, Measurable[m] fun ω => flowPairings Z q.1 ω := fun q => by
    have hq : q.1 ∈ {q : FlowTest | q.1.2.1 ≤ s} := q.2.2.trans hts
    refine (comap_measurable (flowPairings Z q.1)).mono (le_sup_right.trans' ?_) le_rfl
    exact le_iSup₂ (f := fun q (_ : q ∈ {q : FlowTest | q.1.2.1 ≤ s}) =>
      MeasurableSpace.comap (flowPairings Z q) inferInstance) q.1 hq
  have h : Measurable[m] (readT ν₀ Z t) :=
    Measurable.prodMk (m := m) h1 (measurable_pi_iff.2 h2)
  exact h.comap_le

/-- **P4.1(v)** (`04-stationary.tex:160-162`): if `ν_0 = ν₀` is independent of the flow, the flow
has independent increments over `(-∞, s]` and `[s, ∞)`, and each `ν_u` (`u > 0`) is a function
of `ν_0` and of the flow during `(0, u]`, then the measures up to time `s` are independent of
the flow after `s`. -/
public theorem past_indep [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane}
    (hν₀ : Measurable ν₀) (hZ : IsRandomFlow Z) (h0 : ν 0 = ν₀)
    (hmeas : ∀ u : ℝ≥0, 0 < u → Measurable[gT ν₀ Z u] (ν u))
    (hind : Indep (measureSigma ν₀) (flowSigma Z univ) P) (s : ℝ≥0)
    (hlim : Indep (flowSigma Z {q | q.1.2.1 ≤ s}) (flowSigma Z {q | (s : ℝ) ≤ q.1.1}) P) :
    Indep (⨆ u ≤ s, measureSigma (ν u)) (flowSigma Z {q | (s : ℝ) ≤ q.1.1}) P := by
  have hfl : ∀ A : Set FlowTest, flowSigma Z A ≤ mΩ := fun A =>
    iSup₂_le fun q _ => (measurable_flowPairings hZ.measurable q).comap_le
  have hmono : ∀ A B : Set FlowTest, A ⊆ B → flowSigma Z A ≤ flowSigma Z B := fun A B hAB =>
    iSup₂_le fun q hq => le_iSup₂ (f := fun q (_ : q ∈ B) =>
      MeasurableSpace.comap (flowPairings Z q) inferInstance) q (hAB hq)
  refine indep_of_indep_of_le_left (indep_sup_of_indep hν₀.comap_le (hfl _) (hfl _)
    (hmono _ _ (subset_univ _)) (hmono _ _ (subset_univ _)) hind hlim) ?_
  refine iSup₂_le fun u hu => ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
  · rw [h0]
    exact le_sup_left
  · exact ((hmeas u hu0).comap_le).trans (gT_le_past (by exact_mod_cast hu))

end KPZ.SHF.StationaryProof
