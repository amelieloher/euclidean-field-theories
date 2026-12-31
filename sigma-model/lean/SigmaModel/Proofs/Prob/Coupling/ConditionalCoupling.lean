module

public import SigmaModel.Statements.Prob.Disintegration
public import SigmaModel.Proofs.Prob.Coupling.DensityCoupling
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationDensity
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# ProbConditionalCoupling
P2:L4733–4752 and the maximal coupling used at P2:L4778.
The common dominating kernel is the sum of the two input kernels.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel

private theorem density_rnDeriv_of_le {A X : Type*} [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (K B : Kernel A X) [IsFiniteKernel K] [IsFiniteKernel B]
    (a : A) (h : K a ≤ B a) :
    (B a).withDensity (K.rnDeriv B a) = K a := by
  rw [← Kernel.withDensity_apply B (Kernel.measurable_rnDeriv K B) a]
  exact Kernel.withDensity_rnDeriv_eq (Measure.absolutelyContinuous_of_le h)

private theorem conditionalCoupling {A X : Type*} [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [MeasurableEq X]
    (K L : Kernel A X) [IsMarkovKernel K] [IsMarkovKernel L] :
    ∃ κ : Kernel A (X × X), IsMarkovKernel κ ∧ ∀ a,
      Bg.IsCoupling (K a) (L a) (κ a) ∧ κ a {p | p.1 ≠ p.2} = Bg.tv (K a) (L a) := by
  let B := K + L
  let f := K.rnDeriv B
  let g := L.rnDeriv B
  have hf : Measurable (Function.uncurry f) := Kernel.measurable_rnDeriv K B
  have hg : Measurable (Function.uncurry g) := Kernel.measurable_rnDeriv L B
  have hK (a : A) : (B a).withDensity (f a) = K a := by
    apply density_rnDeriv_of_le K B
    rw [show B a = K a + L a from add_apply K L a]
    exact Measure.le_add_right le_rfl
  have hL (a : A) : (B a).withDensity (g a) = L a := by
    apply density_rnDeriv_of_le L B
    rw [show B a = K a + L a from add_apply K L a]
    exact Measure.le_add_left le_rfl
  let C := B.withDensity fun a x => min (f a x) (g a x)
  let R := B.withDensity fun a x => f a x - g a x
  let S := B.withDensity fun a x => g a x - f a x
  have hC a : C a = (B a).withDensity (fun x => min (f a x) (g a x)) :=
    Kernel.withDensity_apply B (f := fun a x => min (f a x) (g a x)) (hf.min hg) a
  have hR a : R a = (B a).withDensity (fun x => f a x - g a x) :=
    Kernel.withDensity_apply B (f := fun a x => f a x - g a x) (hf.sub hg) a
  have hS a : S a = (B a).withDensity (fun x => g a x - f a x) :=
    Kernel.withDensity_apply B (f := fun a x => g a x - f a x) (hg.sub hf) a
  let : IsFiniteKernel R := ⟨1, ENNReal.one_lt_top, fun a => by
    rw [hR, ← measure_univ (μ := K a), ← hK]
    exact withDensity_mono (ae_of_all (B a) fun _ => tsub_le_self) univ⟩
  let : IsFiniteKernel S := ⟨1, ENNReal.one_lt_top, fun a => by
    rw [hS, ← measure_univ (μ := L a), ← hL]
    exact withDensity_mono (ae_of_all (B a) fun _ => tsub_le_self) univ⟩
  have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  let D := C.map (fun x => (x, x))
  let κ : Kernel A (X × X) :=
    ⟨fun a => D a + (R a univ)⁻¹ • (R.prod S) a,
      Measure.measurable_of_measurable_coe _ fun E hE => by
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        exact (D.measurable_coe hE).add
          ((R.measurable_coe MeasurableSet.univ).inv.mul ((R.prod S).measurable_coe hE))⟩
  have fiber (a : A) : Bg.IsCoupling (K a) (L a) (κ a) ∧
      κ a {p | p.1 ≠ p.2} = Bg.tv (K a) (L a) := by
    have hfa : Measurable (f a) := hf.of_uncurry_left
    have hga : Measurable (g a) := hg.of_uncurry_left
    have hm : (B a).withDensity (f a) univ = (B a).withDensity (g a) univ := by
      rw [hK, hL, measure_univ, measure_univ]
    have hfinite : (B a).withDensity (f a) univ ≠ ∞ := by rw [hK, measure_univ]; simp
    have hf1 : ∫⁻ x, f a x ∂B a = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hK, measure_univ]
    have hg1 : ∫⁻ x, g a x ∂B a = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hL, measure_univ]
    have htv := (Bg.TotalVariationDensity.proof X (B a) (f a) (g a) hfa hga
      1 hf1 one_ne_zero ENNReal.one_ne_top hg1).1 rfl
    rw [hK, hL, Bg.densityL1] at htv
    rw [htv]
    simpa only [κ, Kernel.coe_mk, D, Kernel.map_apply _ hdiag, Kernel.prod_apply, hC, hR, hS,
      hK, hL, Function.comp_def] using
      ProbCoupling.density_overlap_coupling (B a) hfa hga hm hfinite
  refine ⟨κ, ⟨fun a => ⟨?_⟩⟩, fiber⟩
  have h := congrArg (fun μ : Measure X => μ univ) (fiber a).1.1
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

theorem ProbConditionalCoupling.proof : ProbConditionalCoupling.Stmt := by
  intro A X _ _ _ _ K L _ _
  exact conditionalCoupling K L

end SigmaModel
