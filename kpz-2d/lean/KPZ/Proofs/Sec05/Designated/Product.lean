module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Grouping independent positions in pairs

The grouping of the (2q) positions in Step 3 of the proof of Proposition 5.10
and the laws of one or two coordinate projections.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

/-- Assemble the coordinates of the (q) designated pairs. -/
@[expose] public def assemble {E : Type*} {q : ℕ} (x : Fin q → E × E) (i : Fin (q * 2)) : E :=
  let ab := finProdFinEquiv.symm i
  if ab.2 = 0 then (x ab.1).1 else (x ab.1).2

@[simp] public theorem assemble_zero {E : Type*} {q : ℕ} (x : Fin q → E × E) (a : Fin q) :
    assemble x (finProdFinEquiv (a, 0)) = (x a).1 := by simp [assemble]

@[simp] public theorem assemble_one {E : Type*} {q : ℕ} (x : Fin q → E × E) (a : Fin q) :
    assemble x (finProdFinEquiv (a, 1)) = (x a).2 := by simp [assemble]

public theorem measurable_assemble {E : Type*} [MeasurableSpace E] {q : ℕ} :
    Measurable (assemble (E := E) (q := q)) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : (finProdFinEquiv.symm i).2 = 0
  · simpa only [assemble, ite_eq_left h] using
      ((measurable_pi_apply (finProdFinEquiv.symm i).1).fst :
        Measurable fun x : Fin q → E × E => (x (finProdFinEquiv.symm i).1).1)
  · simpa only [assemble, ite_eq_right h] using
      ((measurable_pi_apply (finProdFinEquiv.symm i).1).snd :
        Measurable fun x : Fin q → E × E => (x (finProdFinEquiv.symm i).1).2)

/-- The measure on configurations may be integrated in its designated
blocks, even if the laws of the individual coordinates differ. -/
public theorem measurePreserving_assemble {E : Type*} [MeasurableSpace E] {q : ℕ}
    (μ : Fin (q * 2) → Measure E) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving assemble
      (Measure.pi fun a => (μ (finProdFinEquiv (a, 0))).prod (μ (finProdFinEquiv (a, 1))))
      (Measure.pi μ) := by
  classical
  refine ⟨measurable_assemble, (Measure.pi_eq fun S hS => ?_).symm⟩
  have he : assemble ⁻¹' (univ.pi S) = univ.pi (fun a =>
      S (finProdFinEquiv (a, 0)) ×ˢ S (finProdFinEquiv (a, 1))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h a
      exact ⟨by simpa using h (finProdFinEquiv (a, 0)), by simpa using h (finProdFinEquiv (a, 1))⟩
    · intro h i
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      fin_cases b
      · simpa using (h a).1
      · simpa using (h a).2
  rw [Measure.map_apply measurable_assemble (MeasurableSet.univ_pi hS), he, Measure.pi_pi]
  simp only [Measure.prod_prod]
  rw [← Fintype.prod_equiv finProdFinEquiv (fun ab => μ (finProdFinEquiv ab) (S (finProdFinEquiv ab)))
    (fun i => μ i (S i)) (fun _ => rfl), Fintype.prod_prod_type]
  simp [Fin.prod_univ_two]

/-- Projection on two distinct coordinates of a finite product measure. -/
public theorem map_pi_pair {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    (Measure.pi μ).map (fun x => (x i, x j)) =
      (∏ k ∈ (Finset.univ.erase i).erase j, μ k univ) • (μ i).prod (μ j) := by
  apply Measure.ext_prod
  intro s t hs ht
  let S (k : ι) := if k = i then s else if k = j then t else univ
  have he : (fun x : ι → E => (x i, x j)) ⁻¹' (s ×ˢ t) = univ.pi S := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨hi, hj⟩ k
      by_cases hki : k = i
      · simpa [S, hki] using hi
      by_cases hkj : k = j
      · simpa [S, hki, hkj, hij.symm] using hj
      · simp [S, hki, hkj]
    · intro h
      exact ⟨by simpa [S] using h i, by simpa [S, hij.symm] using h j⟩
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht),
    he, Measure.pi_pi, Measure.smul_apply, smul_eq_mul, Measure.prod_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [S, ite_eq_left rfl, ite_eq_right hij.symm]
  have hprod :
      (∏ x ∈ (Finset.univ.erase i).erase j, μ x (if x = i then s else if x = j then t else univ)) =
        ∏ x ∈ (Finset.univ.erase i).erase j, μ x univ := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hj := Finset.ne_of_mem_erase hk
    have hi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [hi, hj]
  rw [hprod]
  ac_rfl

end KPZ.Designated
