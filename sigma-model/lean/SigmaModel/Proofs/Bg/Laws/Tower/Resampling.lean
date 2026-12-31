module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Finite Gibbs resampling for CondTower and TorusDisintegration
Factor a joint Gibbs density into an exterior density and a normalized
fibre kernel (L203–L209, L239–L241, L5816–L5825).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg.LawTower

private theorem density_mass_regular {B : Type*} [MeasurableSpace B]
    (m : Measure B) [IsProbabilityMeasure (normalize m)] :
    m Set.univ ≠ 0 ∧ m Set.univ ≠ ∞ := by
  have h : (m Set.univ)⁻¹ * m Set.univ = 1 := by
    simpa only [normalize, Measure.smul_apply, smul_eq_mul] using
      (measure_univ (μ := normalize m))
  constructor
  · intro hz
    simp [hz] at h
  · intro ht
    simp [ht] at h

private theorem density_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (N : Measure B) [SFinite P] [SFinite N]
    {f : A × B → ℝ≥0∞} (hf : Measurable f) {g : A → ℝ≥0∞} (hg : Measurable g)
    (K : Kernel A B) [IsMarkovKernel K]
    (hK : ∀ a, K a = normalize (N.withDensity fun b => f (a, b))) :
    let z := fun a => (N.withDensity fun b => f (a, b)) Set.univ
    (P.prod N).withDensity (fun p => g p.1 * f p) =
      (P.withDensity (fun a => g a * z a)) ⊗ₘ K := by
  intro z
  have hz (a : A) : z a ≠ 0 ∧ z a ≠ ∞ := by
    have : IsProbabilityMeasure (normalize (N.withDensity fun b => f (a, b))) :=
      hK a ▸ (inferInstance : IsProbabilityMeasure (K a))
    exact density_mass_regular _
  have hmz : Measurable z := by
    have h := hf.lintegral_prod_right' (ν := N)
    simpa only [z, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  let q (a : A) (b : B) := (z a)⁻¹ * f (a, b)
  have hq : Measurable (Function.uncurry q) :=
    ((hmz.comp measurable_fst).inv).mul hf
  have he : (Kernel.const A N).withDensity q = K := by
    ext a s hs : 2
    rw [Kernel.withDensity_apply _ hq, Kernel.const_apply, hK, normalize,
      ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (hz a).1)]
    rfl
  have : IsMarkovKernel ((Kernel.const A N).withDensity q) := he.symm ▸ ‹IsMarkovKernel K›
  change _ = (P.withDensity (g * z)) ⊗ₘ K
  have hgz : Measurable (g * z) := hg.mul hmz
  rw [← he, Measure.withDensity_compProd_withDensity hgz hq, Measure.compProd_const]
  congr 1
  funext p
  dsimp [q]
  rw [mul_assoc, ← mul_assoc (z p.1), ENNReal.mul_inv_cancel (hz p.1).1 (hz p.1).2, one_mul]

theorem resample_density {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure A) (N : Measure B) [SFinite P] [SFinite N]
    {f : A × B → ℝ≥0∞} (hf : Measurable f) {g : A → ℝ≥0∞} (hg : Measurable g)
    {fill : A × B → C} (hfill : Measurable fill)
    (K : Kernel A B) [IsMarkovKernel K]
    (hK : ∀ a, K a = normalize (N.withDensity fun b => f (a, b)))
    (U : Kernel C C) [IsMarkovKernel U]
    (hU : ∀ a b, U (fill (a, b)) = (K a).map (fun b' => fill (a, b'))) :
    let m := ((P.prod N).withDensity (fun p => g p.1 * f p)).map fill
    (normalize m).bind U = normalize m := by
  intro m
  suffices hm : m.bind U = m by
    unfold normalize
    rw [Measure.bind_smul _ _ U.aemeasurable, hm]
  let ν := P.withDensity (fun a => g a * (N.withDensity fun b => f (a, b)) Set.univ)
  have he : m = (ν ⊗ₘ K).map fill := by
    dsimp [m, ν]
    rw [density_compProd P N hf hg K hK]
  rw [he]
  ext s hs
  have hco : Measurable (fun p => U (fill p) s) := (U.measurable_coe hs).comp hfill
  rw [Measure.bind_apply hs U.aemeasurable,
    lintegral_map (U.measurable_coe hs) hfill, Measure.map_apply hfill hs,
    Measure.lintegral_compProd hco, Measure.compProd_apply (hfill hs)]
  simp only [hU]
  have hp (a : A) : Measurable (fun b : B => fill (a, b)) :=
    hfill.comp (measurable_prodMk_left (x := a))
  simp_rw [Measure.map_apply (hp _) hs, lintegral_const, measure_univ, mul_one]
  rfl

end SigmaModel.Bg.LawTower

