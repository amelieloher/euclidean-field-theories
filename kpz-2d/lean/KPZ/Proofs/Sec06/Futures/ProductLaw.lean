module

public import KPZ.Proofs.Sec06.Futures.Blocks
public import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Product-law identities for independent draws, including unused
coordinates of the input law in the proof of Lemma 6.7. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Futures

public theorem appendLaw {A : Type*} [MeasurableSpace A] {m n : ℕ}
    (μ : Fin (m+n) → Measure A) [∀ i, IsFiniteMeasure (μ i)] :
    ((Measure.pi fun j => μ (Fin.castAdd n j)).prod
      (Measure.pi fun j => μ (Fin.natAdd m j))).map
      (fun Z => Fin.append Z.1 Z.2) = Measure.pi μ := by
  symm
  refine Measure.pi_eq fun S hS => ?_
  have hmeas : Measurable (fun Z : (Fin m → A) × (Fin n → A) => Fin.append Z.1 Z.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_fst (β := Fin n → A))
    | right i => simpa only [Fin.append_right, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_snd (α := Fin m → A))
  have hpre : (fun Z : (Fin m → A) × (Fin n → A) => Fin.append Z.1 Z.2) ⁻¹' (univ.pi S) =
      (univ.pi fun j => S (Fin.castAdd n j)) ×ˢ (univ.pi fun j => S (Fin.natAdd m j)) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨fun i => (Fin.append_left Z.1 Z.2 i) ▸ h (Fin.castAdd n i),
        fun i => (Fin.append_right Z.1 Z.2 i) ▸ h (Fin.natAdd m i)⟩
    · rintro ⟨hl,hr⟩ i
      cases i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using hl i
      | right i => simpa only [Fin.append_right] using hr i
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS), hpre, Measure.prod_prod,
    Measure.pi_pi _ _, Measure.pi_pi _ _]
  exact (Fin.prod_univ_add (fun i => μ i (S i))).symm

/-- Concatenation sends the three independent block laws to the coordinate product. -/
public theorem joinBlocks_law {n₀ n₁ n₂ : ℕ} (μ : Fin (n₀+n₁+n₂) → Measure Plane)
    [∀ i, IsFiniteMeasure (μ i)] :
    ((Measure.pi fun j : Fin n₀ => μ ⟨j, by omega⟩).prod
      ((Measure.pi fun j : Fin n₁ => μ ⟨n₀+j, by omega⟩).prod
       (Measure.pi fun j : Fin n₂ => μ ⟨n₀+n₁+j, by omega⟩))).map joinBlocks = Measure.pi μ := by
  let μ₀ := Measure.pi fun j : Fin n₀ => μ ⟨j, by omega⟩
  let μ₁ := Measure.pi fun j : Fin n₁ => μ ⟨n₀+j, by omega⟩
  let μ₂ := Measure.pi fun j : Fin n₂ => μ ⟨n₀+n₁+j, by omega⟩
  let join₁ (p : (Fin n₀ → Plane) × (Fin n₁ → Plane)) := Fin.append p.1 p.2
  let join₂ (p : (Fin (n₀+n₁) → Plane) × (Fin n₂ → Plane)) := Fin.append p.1 p.2
  have hm {m n : ℕ} : Measurable (fun p : (Fin m → Plane) × (Fin n → Plane) =>
      Fin.append p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_fst (β := Fin n → Plane))
    | right i => simpa only [Fin.append_right, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_snd (α := Fin m → Plane))
  have hμ₀₁ : (μ₀.prod μ₁).map join₁ =
      Measure.pi (fun i : Fin (n₀+n₁) => μ (i.castAdd n₂)) :=
    appendLaw (fun i : Fin (n₀+n₁) => μ (i.castAdd n₂))
  have hμ := (measurePreserving_prodAssoc (μa := μ₀) (μb := μ₁) (μc := μ₂)).symm.map_eq
  change (μ₀.prod (μ₁.prod μ₂)).map joinBlocks = _
  calc
    _ = ((μ₀.prod μ₁).prod μ₂).map (join₂ ∘ Prod.map join₁ id) := by
      rw [← hμ, Measure.map_map (hm.comp (hm.prodMap measurable_id))
        (MeasurableEquiv.prodAssoc (α := Fin n₀ → Plane) (β := Fin n₁ → Plane)
          (γ := Fin n₂ → Plane)).symm.measurable]
      rfl
    _ = _ := by
      rw [← Measure.map_map hm (hm.prodMap measurable_id),
        ← Measure.map_prod_map (μ₀.prod μ₁) μ₂ hm measurable_id, Measure.map_id, hμ₀₁]
      exact appendLaw μ

/-- From a finite independent sample, select an injective list of coordinates. -/
public theorem pi_injective_sample {A I J : Type*} [MeasurableSpace A] [Fintype I] [Fintype J]
    (μ : Measure A) [IsProbabilityMeasure μ] (e : I ↪ J) :
    (Measure.pi (fun _ : J => μ)).map (fun X i => X (e i)) = Measure.pi (fun _ : I => μ) := by
  classical
  symm
  refine Measure.pi_eq fun S hS => ?_
  let U := Finset.univ.image e
  let S' (j : J) := Function.extend e S (fun _ => univ) j
  have he (i : I) : S' (e i) = S i := e.injective.extend_apply _ _ _
  have hs' (j : J) : MeasurableSet (S' j) := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [he]
      exact hS i
    · simp [S', Function.extend, hj]
  have hm : Measurable (fun (X : J → A) i => X (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hpre : (fun (X : J → A) i => X (e i)) ⁻¹' (univ.pi S) = (U : Set J).pi S' := by
    ext X
    rw [mem_preimage, mem_univ_pi]
    simp only [mem_pi, Finset.mem_coe, U, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index]
    exact ⟨fun h j i hi => hi ▸ he i ▸ h i, fun h i => he i ▸ h (e i) i rfl⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS), hpre, Measure.pi_pi_finset,
    Finset.prod_image e.injective.injOn]
  simp only [he]

/-- A finite family of measurable probability kernels gives a probability
kernel of independent position draws. -/
public theorem exists_kernel_pi {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (n : ℕ) (κ : Fin n → Kernel A E) [∀ i, IsMarkovKernel (κ i)] :
    ∃ k : Kernel A (Fin n → E), IsMarkovKernel k ∧ ∀ a, k a = Measure.pi (fun i => κ i a) := by
  let C := Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set E | MeasurableSet s})
  have hm : Measurable (fun a => Measure.pi (fun i => κ i a)) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hg : (inferInstance : MeasurableSpace (Fin n → E)) = MeasurableSpace.generateFrom C :=
      generateFrom_pi.symm
    induction S, hS using MeasurableSpace.induction_on_inter hg isPiSystem_pi with
    | empty => simp
    | basic S hS =>
      obtain ⟨U, hU, rfl⟩ := hS
      simp only [Measure.pi_pi _ _]
      exact Finset.measurable_prod _ fun i _ => (κ i).measurable_coe (hU i trivial)
    | compl S hS ih =>
      simp only [measure_compl hS (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    | iUnion f hfd hf ih =>
      simp only [measure_iUnion hfd hf]
      exact Measurable.tsum ih
  exact ⟨⟨_, hm⟩, ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i => κ i a))⟩,
    fun _ => rfl⟩

end KPZ.Futures
