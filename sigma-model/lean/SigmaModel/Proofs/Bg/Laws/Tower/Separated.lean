module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure

/-!
# CondSeparated
Separated regions share no bond. The energy splits over the regions, and
the normalized product reference density gives independent conditional laws
(L4836, L5633, L5924).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg

private theorem normalize_product_density {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsProbabilityMeasure (normalize ((P i).withDensity (f i)))] :
    normalize ((Measure.pi P).withDensity (fun x => ∏ i, f i (x i))) =
      Measure.pi (fun i => normalize ((P i).withDensity (f i))) := by
  classical
  let D (i : ι) := (P i).withDensity (f i)
  let z (i : ι) := D i Set.univ
  have hz (i : ι) : z i ≠ 0 ∧ z i ≠ ∞ := by
    have h : (z i)⁻¹ * z i = 1 := by
      simpa only [normalize, Measure.smul_apply, smul_eq_mul, z] using
        (measure_univ (μ := normalize (D i)))
    constructor
    · intro h₀
      simp [h₀] at h
    · intro ht
      simp [ht] at h
  have : ∀ i, IsFiniteMeasure (D i) := fun i => ⟨lt_top_iff_ne_top.mpr (hz i).2⟩
  have hraw : Measure.pi D = (Measure.pi P).withDensity (fun x => ∏ i, f i (x i)) := by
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
    simp_rw [he, D, withDensity_apply _ (hs _)]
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
  rw [← hraw]
  symm
  change Measure.pi (fun i => normalize (D i)) = normalize (Measure.pi D)
  refine Measure.pi_eq fun s hs => ?_
  rw [normalize, Measure.smul_apply, smul_eq_mul, Measure.pi_univ, Measure.pi_pi]
  simp only [normalize, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  change (∏ i, z i)⁻¹ = ∏ i, (z i)⁻¹
  suffices ∀ s : Finset ι, (∏ i ∈ s, z i)⁻¹ = ∏ i ∈ s, (z i)⁻¹ from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ENNReal.mul_inv (Or.inl (hz i).1)
      (Or.inl (hz i).2), ih]

private theorem mem_bonds {t w : ℕ} {Q : Finset (Site t w)} {i : Fin 2} {x : Site t w} :
    x ∈ bondsMeeting Q i ↔ x ∈ Q ∨ x + step t w i ∈ Q := by
  simp only [bondsMeeting, Finset.mem_union, Finset.mem_image, sub_eq_iff_eq_add]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

private theorem mem_region_union {ι : Type*} [Fintype ι] {t w : ℕ}
    (Q : ι → Finset (Site t w)) (x : Site t w) :
    x ∈ Finset.univ.biUnion Q ↔ ∃ j, x ∈ Q j := by
  simp

private theorem bonds_disjoint {ι : Type*} {t w : ℕ} {Q : ι → Finset (Site t w)}
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hn : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (k : Fin 2) {i j : ι} (hij : i ≠ j) :
    Disjoint (bondsMeeting (Q i) k) (bondsMeeting (Q j) k) := by
  refine Finset.disjoint_left.mpr fun x hi hj => ?_
  have h := Finset.disjoint_left.mp (hd i j hij)
  rcases mem_bonds.mp hi with hi | hi <;> rcases mem_bonds.mp hj with hj | hj
  · exact h hi hj
  · exact hn i j hij x hi k hj
  · exact hn j i (Ne.symm hij) x hj k hi
  · exact h hi hj

private theorem exterior_endpoint {ι : Type*} [Fintype ι] {t w : ℕ}
    {Q : ι → Finset (Site t w)}
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hn : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    {j : ι} {k : Fin 2} {x : Site t w} (hb : x ∈ bondsMeeting (Q j) k) :
    (x ∈ Finset.univ.biUnion Q → x ∈ Q j) ∧
      (x + step t w k ∈ Finset.univ.biUnion Q → x + step t w k ∈ Q j) := by
  have localize (y : Site t w) (hy : y = x ∨ y = x + step t w k)
      (hm : y ∈ Finset.univ.biUnion Q) : y ∈ Q j := by
    obtain ⟨i, hi⟩ := (mem_region_union Q y).mp hm
    have heb : x ∈ bondsMeeting (Q i) k := by
      rcases hy with rfl | rfl
      · exact mem_bonds.mpr (Or.inl hi)
      · exact mem_bonds.mpr (Or.inr hi)
    by_contra hnj
    have hij : i ≠ j := fun h => hnj (h ▸ hi)
    exact Finset.disjoint_left.mp (bonds_disjoint hd hn k hij) heb hb
  exact ⟨localize x (Or.inl rfl), localize _ (Or.inr rfl)⟩

private theorem energy_separated {ι : Type*} [Fintype ι] {n t w : ℕ} (β : ℝ)
    (Q : ι → Finset (Site t w))
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hn : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (η : Config (Site t w) n) (q : Config (Finset.univ.biUnion Q) n) :
    energyOn β (Finset.univ.biUnion Q) (glue (Finset.univ.biUnion Q) q η) =
      ∑ j, energyOn β (Q j) (glue (Q j) ((Q j).restrict (glue _ q η)) η) := by
  unfold energyOn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu : bondsMeeting (Finset.univ.biUnion Q) k =
      Finset.univ.biUnion (fun j => bondsMeeting (Q j) k) := by
    ext x
    simp only [mem_bonds, mem_region_union]
    exact exists_or.symm
  rw [hu, Finset.sum_biUnion (fun i _ j _ hij => bonds_disjoint hd hn k hij)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := exterior_endpoint hd hn hx
  have hagree (y : Site t w) (hy : y ∈ Finset.univ.biUnion Q → y ∈ Q j) :
      glue (Q j) ((Q j).restrict (glue _ q η)) η y = glue _ q η y := by
    by_cases h : y ∈ Q j
    · exact glue_of_mem _ _ h
    · rw [glue_of_notMem _ _ h, glue_of_notMem _ _ (fun hU => h (hy hU))]
  simp only [bondEnergy, hagree x h₁, hagree _ h₂]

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

theorem CondSeparated.proof : CondSeparated.Stmt := by
  intro ι _ n t w hn β Q hd hsep η
  classical
  let R := Finset.univ.biUnion Q
  let T (q : Config R n) (j : ι) (x : Q j) :=
    q ⟨x, (mem_region_union Q x).mpr ⟨j, x.property⟩⟩
  have hT : MeasurePreserving T (productUnif R n) (Measure.pi (fun j => productUnif (Q j) n)) :=
    region_reference hn Q hd
  let f (j : ι) (q : Config (Q j) n) :=
    ENNReal.ofReal (Real.exp (-energyOn β (Q j) (glue (Q j) q η)))
  have hf (j : ι) : Measurable (f j) :=
    (Real.continuous_exp.comp
      ((continuous_energyOn β (Q j)).comp (continuous_glue (Q j) η)).neg).measurable.ennreal_ofReal
  have hp := isProbabilityMeasure_sphUnif hn
  have : ∀ j, IsProbabilityMeasure (productUnif (Q j) n) := by
    intro j
    unfold productUnif
    infer_instance
  have : ∀ j, IsProbabilityMeasure (normalize ((productUnif (Q j) n).withDensity (f j))) :=
    fun j => isProbabilityMeasure_condLaw hn β (Q j) η
  have hTglue (q : Config R n) (j : ι) : (Q j).restrict (glue R q η) = T q j := by
    funext x
    exact glue_of_mem _ _ ((mem_region_union Q x).mpr ⟨j, x.property⟩)
  unfold condUpdate condLaw
  rw [Measure.map_map
    (Measurable.of_eval fun j => Finset.measurable_restrict (Q j))
    (continuous_glue R η).measurable]
  simp only [Function.comp_def, hTglue]
  change (normalize ((productUnif R n).withDensity
    (fun q => ENNReal.ofReal (Real.exp (-energyOn β R (glue R q η)))))).map T = _
  have hs (q : Config R n) :
      ENNReal.ofReal (Real.exp (-energyOn β R (glue R q η))) = ∏ j, f j (T q j) := by
    rw [energy_separated β Q hd hsep η q, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    change ENNReal.ofReal (Real.exp
      (-energyOn β (Q j) (glue (Q j) ((Q j).restrict (glue R q η)) η))) = f j (T q j)
    rw [hTglue]
  rw [funext hs]
  have hm : Measurable (fun x : ∀ j, Config (Q j) n => ∏ j, f j (x j)) :=
    Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
  rw [LawTower.normalize_map _ hT.measurable]
  exact (congrArg normalize (LawTower.map_withDensity_comp hT hm)).trans
    (normalize_product_density _ f hf)

end SigmaModel.Bg



