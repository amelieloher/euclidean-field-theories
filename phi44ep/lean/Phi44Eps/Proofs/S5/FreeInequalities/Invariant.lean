module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FreeState.Main

/-!
# Symmetries of the free state and of the laws on a torus

Paper `paper/phi44eps.tex`, lines 976, 983 and 1549. A finite ferromagnet does not depend on the names of its sites. So a bijection `e` of `ℤ³` with `J(e x - e y) = J(x - y)`
maps the free law in `Λ` to the free law in `e(Λ)`. The free laws converge along all finite sets, so their limit is invariant under `e`.

* `ferroLaw_map_equiv`: the names of the sites.
* `freeStateInvariant`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FreeInequalities

section Finite

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem ferroRef_map_equiv (e : Y ≃ X) (g : ℝ≥0∞) (b : ℝ) : (ferroRef g b X).map (fun φ y => φ (e y)) = ferroRef g b Y := by
  have hp := (measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e).symm
  have h : (fun (φ : X → ℝ) y => φ (e y)) = (MeasurableEquiv.piCongrLeft (fun _ : X => ℝ) e).symm := rfl
  rw [h]
  exact hp.map_eq

/-- A finite ferromagnet does not depend on the names of the sites. -/
theorem ferroLaw_map_equiv (e : Y ≃ X) (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    (ferroLaw g b J h).map (fun φ y => φ (e y)) = ferroLaw g b (J.submatrix e e) fun y => h (e y) := by
  have hT : Measurable fun (φ : X → ℝ) y => φ (e y) := by fun_prop
  have hE (φ : X → ℝ) : ferroExponent (J.submatrix e e) (fun y => h (e y)) (fun y => φ (e y)) = ferroExponent J h φ := by
    unfold ferroExponent
    rw [← e.sum_comp fun x => ∑ y, J x y * φ x * φ y, ← e.sum_comp fun x => h x * φ x]
    congr 2
    exact sum_congr rfl fun x _ => e.sum_comp fun y => J (e x) y * φ (e x) * φ y
  have hM : (ferroMeasure g b J h).map (fun φ y => φ (e y)) = ferroMeasure g b (J.submatrix e e) fun y => h (e y) := by
    have hw : Measurable fun φ : Y → ℝ => ENNReal.ofReal (Real.exp (ferroExponent (J.submatrix e e) (fun y => h (e y)) φ)) :=
      ((continuous_ferroExponent _ _).rexp.measurable).ennreal_ofReal
    ext s hs
    rw [ferroMeasure_eq, ferroMeasure_eq, Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs, ← ferroRef_map_equiv e,
      setLIntegral_map hs hw hT]
    simp only [hE]
  have hZ : ferroPartition g b (J.submatrix e e) (fun y => h (e y)) = ferroPartition g b J h := by
    rw [ferroPartition, ← hM, Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, ferroPartition]
  rw [ferroLaw, ferroLaw, Measure.map_smul, hM, hZ]
  exact hT.aemeasurable

end Finite

/-- A bijection of the sites that preserves the interaction maps free laws to free laws. -/
private theorem boxLaw_map_equiv (g : ℝ≥0∞) (b : ℝ) {J : Site → ℝ} (c : ℝ) (e : Site ≃ Site) (he : ∀ x y, J (e x - e y) = J (x - y)) (Λ : Finset Site) :
    (boxLaw g b J (Λ.map e.toEmbedding) fun _ => c).map (fun φ x => φ (e x)) = boxLaw g b J Λ fun _ => c := by
  have hT : Measurable fun (φ : Field) x => φ (e x) := by fun_prop
  let e' : Λ ≃ Λ.map e.toEmbedding := e.subtypeEquiv fun _ => (mem_map' e.toEmbedding).symm
  have hT' : Measurable fun (φ : Λ.map e.toEmbedding → ℝ) y => φ (e' y) := by fun_prop
  have h1 : (fun (φ : Field) x => φ (e x)) ∘ extendZero (Λ.map e.toEmbedding) = extendZero Λ ∘ fun φ y => φ (e' y) := by
    funext φ x
    have hx : e x ∈ Λ.map e.toEmbedding ↔ x ∈ Λ := mem_map' e.toEmbedding
    by_cases h : x ∈ Λ
    · simp only [Function.comp_apply, extendZero, hx, h, dite_true]
      rfl
    · simp only [Function.comp_apply, extendZero, hx, h, dite_false]
  have h2 : (finiteLaw g b J (Λ.map e.toEmbedding) fun _ => c).map (fun φ y => φ (e' y)) = finiteLaw g b J Λ fun _ => c := by
    refine (ferroLaw_map_equiv e' g b _ _).trans ?_
    have h3 : (kernelMatrix J (Λ.map e.toEmbedding)).submatrix e' e' = kernelMatrix J Λ := by
      ext x y
      exact he x y
    rw [h3]
    rfl
  rw [boxLaw, Measure.map_map hT (measurable_extendZero _), h1, ← Measure.map_map (measurable_extendZero Λ) hT', h2, boxLaw]

private theorem tendsto_map_equiv (e : Site ≃ Site) : Tendsto (fun Λ : Finset Site => Λ.map e.toEmbedding) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => map_subset_map.2 h) fun x => ⟨{e.symm x}, by simp⟩

/-- The free state in a uniform field `c ≥ 0` is invariant under every bijection of the sites that preserves the interaction. -/
theorem freeState_map_equiv {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {c : ℝ} (hc : 0 ≤ c) (e : Site ≃ Site)
    (he : ∀ x y, J (e x - e y) = J (x - y)) : (freeState g b J fun _ => c).map (fun φ x => φ (e x)) = freeState g b J fun _ => c := by
  have hT : Measurable fun (φ : Field) x => φ (e x) := by fun_prop
  obtain ⟨-, hexp, -, hlim⟩ := FreeState.freeState_limit hgb hJ (h := fun _ => c) (H := c) (fun _ => hc) fun _ => le_rfl
  have hP := hexp.1
  have hmap (μ : Measure Field) {m : ℕ} (x : Fin m → Site) : spinMoment (μ.map fun φ x => φ (e x)) univ x = spinMoment μ univ fun i => e (x i) :=
    integral_map hT.aemeasurable (by fun_prop : Measurable fun φ : Field => ∏ i, φ (x i)).aestronglyMeasurable
  refine Convergence.eq_of_moments ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hP, fun s C => ?_⟩ hexp fun m x => ?_
  · refine (integrable_map_measure (by fun_prop : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)).aestronglyMeasurable hT.aemeasurable).2 ?_
    have h := hexp.2 (s.map e.toEmbedding) C
    simp only [sum_map] at h
    exact h
  · rw [hmap]
    refine tendsto_nhds_unique ((hlim m fun i => e (x i)).comp (tendsto_map_equiv e)) ((hlim m x).congr fun Λ => ?_)
    rw [← boxLaw_map_equiv g b c e he Λ, hmap]
    rfl

end FreeInequalities

/-- **Invariance** (lines 976, 983, 1549): the free state under translations and symmetries of the interaction, the laws on a torus under translations. -/
theorem freeStateInvariant : Phi44Eps.FreeStateInvariant.Stmt := by
  refine ⟨fun g b J c hgb hJ hc _ => ⟨fun a => ?_, fun T hT => ?_⟩, fun N _ ε g lam D c a => ?_⟩
  · exact FreeInequalities.freeState_map_equiv hgb hJ hc (Equiv.addRight a) fun x y => by simp
  · exact FreeInequalities.freeState_map_equiv hgb hJ hc T.toEquiv fun x y => (congrArg J (map_sub T x y)).symm.trans (hT _)
  · have h : (torusMatrix N ε lam D).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam D := by
      ext x y
      simp [torusMatrix]
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam D) fun _ => c).trans ?_
    rw [h, torusLaw]

end Phi44Eps.Proofs
