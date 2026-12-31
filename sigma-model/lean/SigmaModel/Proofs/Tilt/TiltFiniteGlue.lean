module

public import SigmaModel.Statements.Tilt.PathTerm

/-!
# Proof of `TiltFiniteGlue`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SigmaModel

theorem cond_sum {Ω F : Type} [MeasurableSpace Ω] [MeasurableSpace F] [Fintype F]
    [MeasurableSingletonClass F] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → F)
    (hf : Measurable f) : ∑ a, (μ.map f {a}) • μ[|f ⁻¹' {a}] = μ := by
  ext s hs
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have h1 : ∀ a, μ.map f {a} * μ[|f ⁻¹' {a}] s = μ (f ⁻¹' {a} ∩ s) := fun a => by
    rw [Measure.map_apply hf (measurableSet_singleton a), mul_comm]
    exact cond_mul_eq_inter (hf (measurableSet_singleton a)) s μ
  simp only [h1]
  rw [← measure_biUnion_finset]
  · congr 1; ext x; simp
  · intro a _ b _ hab
    refine Set.disjoint_left.mpr fun x hx hx' => hab ?_
    exact (Set.mem_singleton_iff.mp hx.1).symm.trans (Set.mem_singleton_iff.mp hx'.1)
  · exact fun a _ => (hf (measurableSet_singleton a)).inter hs

theorem TiltFiniteGlue.proof : TiltFiniteGlue.Stmt := by
  intro Ω Ω' F F' _ _ _ _ _ _ _ _ μ ν _ _ f f' hf hf' ρ hρ
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  classical
  let m := fun a : F => μ[|f ⁻¹' {a}]
  let n := fun b : F' => ν[|f' ⁻¹' {b}]
  have hρ1 : ∀ a, ∑ b, ρ {(a,b)} = μ.map f {a} := fun a => by
    rw [← hρ.1, Measure.map_apply measurable_fst (measurableSet_singleton a),
      ← measure_biUnion_finset]
    · congr 1; ext ⟨x, y⟩; simp [eq_comm]
    · intro b _ c _ hbc
      exact Set.disjoint_singleton.mpr fun h => hbc (Prod.mk.inj h).2
    · exact fun b _ => measurableSet_singleton _
  have hρ2 : ∀ b, ∑ a, ρ {(a,b)} = ν.map f' {b} := fun b => by
    rw [← hρ.2, Measure.map_apply measurable_snd (measurableSet_singleton b),
      ← measure_biUnion_finset]
    · congr 1; ext ⟨x, y⟩; simp [eq_comm]
    · intro a _ c _ hac
      exact Set.disjoint_singleton.mpr fun h => hac (Prod.mk.inj h).1
    · exact fun b _ => measurableSet_singleton _
  have hmp : ∀ a b, ρ {(a,b)} ≠ 0 → IsProbabilityMeasure (m a) ∧ IsProbabilityMeasure (n b) := by
    intro a b hab
    constructor
    · refine cond_isProbabilityMeasure fun h0 => hab ?_
      have h1 := hρ1 a
      rw [Measure.map_apply hf (measurableSet_singleton a), h0] at h1
      exact (Finset.sum_eq_zero_iff.mp h1) b (Finset.mem_univ _)
    · refine cond_isProbabilityMeasure fun h0 => hab ?_
      have h1 := hρ2 b
      rw [Measure.map_apply hf' (measurableSet_singleton b), h0] at h1
      exact (Finset.sum_eq_zero_iff.mp h1) a (Finset.mem_univ _)
  let π := ∑ a, ∑ b, ρ {(a,b)} • (m a).prod (n b)
  have hsf : ∀ a, SFinite (m a) := fun a => inferInstance
  have hsn : ∀ b, SFinite (n b) := fun a => inferInstance
  have hterm1 : ∀ a b, (ρ {(a,b)} • (m a).prod (n b)).map Prod.fst = ρ {(a,b)} • m a := by
    intro a b
    by_cases h : ρ {(a,b)} = 0
    · simp [h]
    · have := (hmp a b h).2
      rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod]; simp
  have hterm2 : ∀ a b, (ρ {(a,b)} • (m a).prod (n b)).map Prod.snd = ρ {(a,b)} • n b := by
    intro a b
    by_cases h : ρ {(a,b)} = 0
    · simp [h]
    · have := (hmp a b h).1
      rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod]; simp
  have hff : Measurable (Prod.map f f') := hf.prodMap hf'
  have hmapsum : ∀ {Z : Type} [MeasurableSpace Z] (g : Ω × Ω' → Z), Measurable g →
      π.map g = ∑ a, ∑ b, (ρ {(a,b)} • (m a).prod (n b)).map g := by
    intro Z _ g hg
    ext s hs
    simp only [π, Measure.map_apply hg hs, Measure.coe_finsetSum, Finset.sum_apply]
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · rw [hmapsum _ measurable_fst]
    simp only [hterm1, ← Finset.sum_smul, hρ1]
    exact cond_sum μ f hf
  · rw [hmapsum _ measurable_snd, Finset.sum_comm]
    simp only [hterm2, ← Finset.sum_smul, hρ2]
    exact cond_sum ν f' hf'
  · have hone : ∀ a b, (ρ {(a,b)} • (m a).prod (n b)).map (Prod.map f f') =
        ρ {(a,b)} • Measure.dirac (a,b) := by
      intro a b
      by_cases h : ρ {(a,b)} = 0
      · simp [h]
      · obtain ⟨_, _⟩ := hmp a b h
        have e1 : (m a).map f = Measure.dirac a := by
          have : f =ᵐ[m a] fun _ => a := by
            filter_upwards [ae_cond_mem (hf (measurableSet_singleton a))] with x hx using hx
          rw [Measure.map_congr this, Measure.map_const]; simp
        have e2 : (n b).map f' = Measure.dirac b := by
          have : f' =ᵐ[n b] fun _ => b := by
            filter_upwards [ae_cond_mem (hf' (measurableSet_singleton b))] with x hx using hx
          rw [Measure.map_congr this, Measure.map_const]; simp
        rw [Measure.map_smul _ hff.aemeasurable, ← Measure.map_prod_map _ _ hf hf', e1, e2, Measure.dirac_prod_dirac]
    rw [hmapsum _ hff]
    simp only [hone]
    ext s hs
    have h1 : s = ⋃ z ∈ (Finset.univ.filter fun z : F × F' => z ∈ s), {z} := by ext z; simp
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    conv_rhs => rw [h1]
    rw [measure_biUnion_finset (fun a _ b _ h => Set.disjoint_singleton.mpr h)
      (fun z _ => measurableSet_singleton z), Finset.sum_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : (a,b) ∈ s <;> simp [h]

end SigmaModel
