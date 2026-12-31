module

public import SigmaModel.Proofs.Bg.Laws.Tower.Separated
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure

/-! The law of separated enlargements is the exponential of the sum of their potentials
(L4836). Uses the reference-law and density arguments from
`SigmaModel/Proofs/Bg/Laws/Tower/Separated.lean`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostExteriorTwo

open Bg FormCalc

private theorem product_density {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsFiniteMeasure ((P i).withDensity (f i))] :
    Measure.pi (fun i => (P i).withDensity (f i)) =
      (Measure.pi P).withDensity (fun x => ∏ i, f i (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
    ← lintegral_indicator (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  have he (x : ∀ i, X i) : (Set.univ.pi s).indicator (fun y => ∏ i, f i (y i)) x =
      ∏ i, (s i).indicator (f i) (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [he, withDensity_apply _ (hs _)]
  let I (i : ι) := (s i).indicator (f i)
  have hm (i : ι) : Measurable (I i) := (hf i).indicator (hs i)
  have hI := iIndepFun_pi (μ := P) (X := I) (fun i => (hm i).aemeasurable)
  calc
    _ = ∏ i, ∫⁻ x : (j : ι) → X j, I i (x i) ∂Measure.pi P :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        (fun i (x : (j : ι) → X j) => I i (x i)) hI
        (fun i => (hm i).comp (measurable_pi_apply i))
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hmap : (Measure.pi P).map (fun x => x i) = P i :=
        by simpa using Measure.pi_map_eval P i
      rw [← lintegral_map (hm i) (measurable_pi_apply i), hmap]
      exact lintegral_indicator (hs i) (f i)

theorem mem_region_union {ι : Type*} [Fintype ι] {t w : ℕ}
    (Q : ι → Finset (Site t w)) (x : Site t w) :
    x ∈ Finset.univ.biUnion Q ↔ ∃ j, x ∈ Q j := by
  simp

private noncomputable def regionEquiv {ι : Type*} [Fintype ι] {t w : ℕ}
    (Q : ι → Finset (Site t w))
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) :
    (Σ j, ↥(Q j)) ≃ ↥(Finset.univ.biUnion Q) := by
  classical
  refine Equiv.ofBijective (fun p => ⟨p.2, (mem_region_union Q _).mpr ⟨p.1, p.2.property⟩⟩)
    ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have he : (x : Site t w) = y := congrArg Subtype.val h
    have hij : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hd i j hij) x.property (he.symm ▸ y.property)
    subst j
    rw [show x = y from Subtype.ext he]
  · intro x
    obtain ⟨i, hi⟩ := (mem_region_union Q x).mp x.property
    exact ⟨⟨i, ⟨x, hi⟩⟩, Subtype.ext rfl⟩

private theorem region_reference {ι : Type*} [Fintype ι] {n t w : ℕ} (hn : 0 < n)
    (Q : ι → Finset (Site t w)) (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) :
    MeasurePreserving
      (fun (q : Config (Finset.univ.biUnion Q) n) j (x : Q j) =>
        q ⟨x, (mem_region_union Q x).mpr ⟨j, x.property⟩⟩)
      (productUnif (Finset.univ.biUnion Q) n) (Measure.pi (fun j => productUnif (Q j) n)) := by
  classical
  have := isProbabilityMeasure_sphUnif hn
  let e := regionEquiv Q hd
  let E := MeasurableEquiv.piCongrLeft (fun _ => Sph n) e
  let C := MeasurableEquiv.piCurry (fun j (_ : Q j) => Sph n)
  have hp : MeasurePreserving E (productUnif (Σ j, ↥(Q j)) n)
      (productUnif (Finset.univ.biUnion Q) n) :=
    measurePreserving_piCongrLeft (fun _ => sphUnif n) e
  have hC : MeasurePreserving C (productUnif (Σ j, ↥(Q j)) n)
      (Measure.pi (fun j => productUnif (Q j) n)) := by
    refine ⟨C.measurable, ?_⟩
    simpa only [C, productUnif, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun j (_ : Q j) => sphUnif n))
  exact hC.comp (hp.symm E)

/-- Inclusion of each region into the union of the regions. -/
@[expose] def regionInclusion {ι : Type} [Fintype ι] {t w : ℕ}
    (Q : ι → Finset (Site t w)) (j : ι) (x : Q j) : ↥(Finset.univ.biUnion Q) :=
  ⟨x, (mem_region_union Q x).mpr ⟨j, x.property⟩⟩

theorem regionInclusion_injective {ι : Type} [Fintype ι] {t w : ℕ}
    (Q : ι → Finset (Site t w)) (j : ι) : Function.Injective (regionInclusion Q j) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(Finset.univ.biUnion Q) → Site t w) h)

private theorem expLaw_map_region {ι : Type} [Fintype ι] {n t w : ℕ} (hn : 0 < n)
    (Q : ι → Finset (Site t w)) (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (U : ∀ j, (Q j → Amb n) → ℝ) (hU : ∀ j, Continuous (U j))
    (hfin : ∀ j, IsFiniteMeasure (expLaw (U j))) :
    (expLaw (fun u => ∑ j, U j (u ∘ regionInclusion Q j))).map
      (fun (q : Config (Finset.univ.biUnion Q) n) j x => q (regionInclusion Q j x)) =
      Measure.pi (fun j => expLaw (U j)) := by
  classical
  let R := Finset.univ.biUnion Q
  let T (q : Config R n) (j : ι) (x : Q j) := q (regionInclusion Q j x)
  have hT : MeasurePreserving T (productUnif R n) (Measure.pi (fun j => productUnif (Q j) n)) :=
    region_reference hn Q hd
  let f (j : ι) (q : Config (Q j) n) := ENNReal.ofReal (Real.exp (-U j (ambient q)))
  have hf (j : ι) : Measurable (f j) :=
    (Real.continuous_exp.comp ((hU j).comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x))).neg).measurable.ennreal_ofReal
  have := isProbabilityMeasure_sphUnif hn
  have : ∀ j, IsProbabilityMeasure (productUnif (Q j) n) := by
    intro j
    unfold productUnif
    infer_instance
  let : ∀ j, IsFiniteMeasure ((productUnif (Q j) n).withDensity (f j)) := hfin
  let g (x : ∀ j, Config (Q j) n) := ∏ j, f j (x j)
  have hg : Measurable g :=
    Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
  have hraw : Measure.pi (fun j => (productUnif (Q j) n).withDensity (f j)) =
      (Measure.pi (fun j => productUnif (Q j) n)).withDensity g :=
    product_density (fun j => productUnif (Q j) n) f hf
  have he (q : Config R n) : ENNReal.ofReal (Real.exp
      (-(∑ j, U j (ambient q ∘ regionInclusion Q j)))) = g (T q) := by
    unfold g
    rw [← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    rfl
  have hmap := LawTower.map_withDensity_comp hT hg
  change ((productUnif R n).withDensity (fun q => ENNReal.ofReal
    (Real.exp (-(∑ j, U j (ambient q ∘ regionInclusion Q j)))))).map T =
      Measure.pi (fun j => (productUnif (Q j) n).withDensity (f j))
  rw [funext he, hraw]
  exact hmap

/-- The product of the normalized conditional exponential densities has the law on the union. -/
theorem separated_expLaw {ι : Type} [Fintype ι] {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (Q : ι → Finset (Site t w))
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (η : Config (Site t w) n)
    (U : ∀ j, (Q j → Amb n) → ℝ) (hU : ∀ j, Continuous (U j))
    (hUlaw : ∀ j, expLaw (U j) = condLaw β (Q j) η) :
    condLaw β (Finset.univ.biUnion Q) η =
      expLaw (fun u => ∑ j, U j (u ∘ regionInclusion Q j)) := by
  classical
  let R := Finset.univ.biUnion Q
  let T (q : Config R n) (j : ι) (x : Q j) := q (regionInclusion Q j x)
  have hTi : Function.Injective T := by
    intro q q' h
    funext x
    obtain ⟨i, hi⟩ := (mem_region_union Q x).mp x.property
    have he : regionInclusion Q i ⟨x, hi⟩ = x := rfl
    simpa only [T, he] using congrFun (congrFun h i) ⟨x, hi⟩
  have hTc : Continuous T := continuous_pi fun j => continuous_pi fun x => continuous_apply _
  have hTm : MeasurableEmbedding T := (hTc.isClosedEmbedding hTi).measurableEmbedding
  apply hTm.map_injective
  have hTglue (q : Config R n) (j : ι) : (Q j).restrict (glue R q η) = T q j := by
    funext x
    exact glue_of_mem _ _ (regionInclusion Q j x).property
  have hcond := CondSeparated.proof ι n t w hn β Q hd hsep η
  rw [condUpdate, Measure.map_map
    (Measurable.of_eval fun j => Finset.measurable_restrict (Q j))
    (continuous_glue R η).measurable] at hcond
  simp only [Function.comp_def, hTglue] at hcond
  change (condLaw β R η).map T = _ at hcond
  rw [hcond]
  have hfin (j : ι) : IsFiniteMeasure (expLaw (U j)) := by
    rw [hUlaw]
    let := isProbabilityMeasure_condLaw hn β (Q j) η
    infer_instance
  rw [expLaw_map_region hn Q hd U hU hfin]
  simp_rw [hUlaw]

end SigmaModel.CostExteriorTwo
