module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Conditional projections for independent sigma algebras, P2:L6143–6146.
Adapted from the formalization of the KPZ papers, KPZ/Proofs/Foundations/Projections.lean,
Apache License 2.0. -/

public section

open MeasureTheory ProbabilityTheory MeasurableSpace

namespace SigmaModel.ProbVariance

private theorem sup_eq_generateFrom_inter {Ω : Type*} (m n : MeasurableSpace Ω) :
    m ⊔ n = generateFrom (Set.image2 (· ∩ ·)
      {s | MeasurableSet[m] s} {t | MeasurableSet[n] t}) := by
  refine le_antisymm (sup_le ?_ ?_) (generateFrom_le ?_)
  · intro s hs
    exact measurableSet_generateFrom ⟨s, hs, Set.univ, MeasurableSet.univ, Set.inter_univ s⟩
  · intro t ht
    exact measurableSet_generateFrom ⟨Set.univ, MeasurableSet.univ, t, ht, Set.univ_inter t⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact ((show m ≤ m ⊔ n from le_sup_left) s hs).inter
      ((show n ≤ m ⊔ n from le_sup_right) t ht)

private theorem setIntegral_inter_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hn : n ≤ mΩ) (hind : Indep n m P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    {s t : Set Ω} (hs : MeasurableSet[m] s) (ht : MeasurableSet[n] t) :
    ∫ ω in s ∩ t, f ω ∂P = P.real t * ∫ ω in s, f ω ∂P := by
  have hid : @Measurable Ω Ω mΩ m id := by
    rw [measurable_iff_comap_le, comap_id]
    exact hm
  have hcomp : @AEStronglyMeasurable Ω ℝ _ m m (s.indicator f) (@Measure.map Ω Ω mΩ m id P) :=
    (hf.indicator hs).aestronglyMeasurable
  have h := @Indep.setIntegral_eq_mul Ω Ω n mΩ P m id t hn (s.indicator f)
    (by simpa only [comap_id] using hind) ⟨id, hid, Filter.EventuallyEq.rfl⟩ ht hcomp
  simp only [id_eq] at h
  rw [setIntegral_indicator (hm s hs), integral_indicator (hm s hs), Set.inter_comm] at h
  exact h

/-- Conditional means for independent coordinates compose by intersecting the retained sets. -/
theorem condExp_indep_projection {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Integrable X P)
    (G : ι → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ) (hInd : iIndep G P)
    (S T : Set ι) :
    condExp (⨆ i ∈ T, G i) P (condExp (⨆ i ∈ S, G i) P X) =ᵐ[P]
      condExp (⨆ i ∈ S ∩ T, G i) P X := by
  let M := fun U : Set ι => ⨆ i ∈ U, G i
  have hle (U : Set ι) : M U ≤ mΩ := iSup_le fun i => iSup_le fun _ => hG i
  have hmono : Monotone M := fun _ _ h => iSup_mono fun _ => iSup_mono' fun hi => ⟨h hi, le_rfl⟩
  have hST : T = (S ∩ T) ∪ (T \ S) := by
    ext i
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsplit : M T = M (S ∩ T) ⊔ M (T \ S) := by
    conv_lhs => rw [hST]
    exact iSup_union
  have hdis : Disjoint (T \ S) S := Set.disjoint_left.mpr fun _ h h' => h.2 h'
  have hind := indep_iSup_of_disjoint hG hInd hdis
  let Y := condExp (M S) P X
  let Z := condExp (M (S ∩ T)) P X
  have hY : Integrable Y P := integrable_condExp
  have hZ : Integrable Z P := integrable_condExp
  change condExp (M T) P Y =ᵐ[P] Z
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (hle T) hY (fun _ _ _ => hZ.integrableOn)
    (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.mono (hmono Set.inter_subset_right)).aestronglyMeasurable
  have hgen := hsplit.trans (sup_eq_generateFrom_inter (M (S ∩ T)) (M (T \ S)))
  refine @MeasurableSpace.induction_on_inter Ω (M T) (C := fun s _ =>
    ∫ x in s, Z x ∂P = ∫ x in s, Y x ∂P) _ hgen ?_ (by simp) ?_ ?_ ?_ s hs
  · intro s hs t ht _
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    obtain ⟨c, hc, d, hd, rfl⟩ := ht
    exact ⟨a ∩ c, (show MeasurableSet[M (S ∩ T)] a from ha).inter hc,
      b ∩ d, (show MeasurableSet[M (T \ S)] b from hb).inter hd,
      by ext x; simp only [Set.mem_inter_iff]; tauto⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have haS := hmono Set.inter_subset_left a ha
    rw [setIntegral_inter_indep (hle (S ∩ T)) (hle (T \ S))
        (fun a b ha hb => hind a b ha (hmono Set.inter_subset_left b hb))
        stronglyMeasurable_condExp ha hb,
      setIntegral_inter_indep (hle S) (hle (T \ S)) hind stronglyMeasurable_condExp haS hb,
      setIntegral_condExp (hle (S ∩ T)) hX ha, setIntegral_condExp (hle S) hX haS]
  · intro a ha ih
    rw [setIntegral_compl (hle T a ha) hZ, setIntegral_compl (hle T a ha) hY, ih]
    rw [integral_condExp (hle (S ∩ T)), integral_condExp (hle S)]
  · intro f hd hm ih
    rw [integral_iUnion (fun i => hle T _ (hm i)) hd hZ.integrableOn,
      integral_iUnion (fun i => hle T _ (hm i)) hd hY.integrableOn]
    exact tsum_congr ih

end SigmaModel.ProbVariance
