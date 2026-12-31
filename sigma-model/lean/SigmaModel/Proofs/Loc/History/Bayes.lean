module

public import SigmaModel.Proofs.Loc.History.Density
public import Mathlib.Probability.Kernel.WithDensity

/-! The normalized forward and Bayes densities at every configuration (L767–L773, L3046–L3049). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)

theorem forward_kernel (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i) :
    ∃ κ : Kernel (Config (X.Grp i) n) (Config (X.Grp (i + 1)) n), IsMarkovKernel κ ∧
      ∀ q, κ q = (productUnif (X.Grp (i + 1)) n).withDensity
        (fun V => ENNReal.ofReal (X.locTransition g b i q V)) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure (productUnif (X.Grp (i + 1)) n) := by
    unfold productUnif
    infer_instance
  let B := Kernel.const (Config (X.Grp i) n) (productUnif (X.Grp (i + 1)) n)
  have hB : IsMarkovKernel B := by dsimp [B]; infer_instance
  let d (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
    ENNReal.ofReal (X.locTransition g b i q V)
  have hd : Measurable (Function.uncurry d) :=
    (transition_continuous (n := n) X g b hBlock A hn i hg hb).measurable.ennreal_ofReal
  have he (q : Config (X.Grp i) n) :
      (B.withDensity d) q = (productUnif (X.Grp (i + 1)) n).withDensity (d q) := by
    rw [Kernel.withDensity_apply _ hd]
    simp only [B, Kernel.const_apply]
  refine ⟨B.withDensity d, ⟨fun q => ⟨?_⟩⟩, he⟩
  rw [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact transition_lintegral X g b hBlock A hn i hg hb q

/-- Bayes' density relative to the input reference product. -/
noncomputable def bayesWeight (i : ℕ) (V : Config (X.Grp (i + 1)) n)
    (q : Config (X.Grp i) n) : ℝ≥0∞ :=
  ENNReal.ofReal (X.locDensity g b β i q) * ENNReal.ofReal (X.locTransition g b i q V) /
    ENNReal.ofReal (X.locDensity g b β (i + 1) V)

/-- The one-coordinate reverse kernel. -/
noncomputable def bayesKernel (i : ℕ) :
    Kernel (Config (X.Grp (i + 1)) n) (Config (X.Grp i) n) :=
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif (X.Grp i) n) := by unfold productUnif; infer_instance
  (Kernel.const _ (productUnif (X.Grp i) n)).withDensity (bayesWeight X g b β i)

private theorem bayes_measurable (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i < J) :
    Measurable (Function.uncurry (bayesWeight (n := n) X g b β i)) := by
  have hs := (density_regularity (n := n) X g b β hBlock A hn hr i hi.le).1.measurable
  have ho := (density_regularity (n := n) X g b β hBlock A hn hr (i + 1)
    (by omega)).1.measurable
  have ht := (transition_continuous (n := n) X g b hBlock A hn i
    (hr i hi).1 (hr i hi).2).measurable
  have hm := ((hs.comp (measurable_snd :
    Measurable (Prod.snd : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → _))).ennreal_ofReal.mul
    (ht.comp measurable_swap).ennreal_ofReal).div (ho.comp measurable_fst).ennreal_ofReal
  exact hm

theorem bayes_apply (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i < J)
    (V : Config (X.Grp (i + 1)) n) :
    bayesKernel X g b β i V = (productUnif (X.Grp i) n).withDensity (bayesWeight X g b β i V) := by
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif (X.Grp i) n) := by unfold productUnif; infer_instance
  unfold bayesKernel
  rw [Kernel.withDensity_apply _ (bayes_measurable X g b β hBlock A hn hr i hi), Kernel.const_apply]

theorem bayes_eq_below (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i < J)
    (V : Config (X.Grp (i + 1)) n) :
    bayesKernel X g b β i V = X.locBelow g b β i V := by
  rw [bayes_apply X g b β hBlock A hn hr i hi V, TorusChain.locBelow]
  congr 1
  funext q
  have hp := (density_regularity (n := n) X g b β hBlock A hn hr i hi.le).2 q
  have hV := (density_regularity (n := n) X g b β hBlock A hn hr (i + 1) (by omega)).2 V
  simp only [bayesWeight, ENNReal.ofReal_div_of_pos hV, ENNReal.ofReal_mul hp.le]

theorem bayes_markov (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i < J) :
    IsMarkovKernel (bayesKernel (n := n) X g b β i) := by
  refine ⟨fun V => ⟨?_⟩⟩
  have hV := (density_regularity (n := n) X g b β hBlock A hn hr (i + 1) (by omega)).2 V
  have hnum : Measurable (fun q : Config (X.Grp i) n =>
      ENNReal.ofReal (X.locDensity g b β i q) *
        ENNReal.ofReal (X.locTransition g b i q V)) :=
    (density_regularity (n := n) X g b β hBlock A hn hr i hi.le).1.measurable.ennreal_ofReal.mul
      (Measurable.of_uncurry_right (f := fun q v => ENNReal.ofReal (X.locTransition g b i q v))
        (transition_continuous (n := n) X g b hBlock A hn i
          (hr i hi).1 (hr i hi).2).measurable.ennreal_ofReal)
  rw [bayes_apply X g b β hBlock A hn hr i hi V, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [bayesWeight, div_eq_mul_inv]
  rw [lintegral_mul_const _ hnum, ← density_lintegral_succ X g b β hBlock A hn hr i hi V,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hV).ne' ENNReal.ofReal_ne_top]

theorem lintegral_bayes (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i < J)
    (V : Config (X.Grp (i + 1)) n) (F : Config (X.Grp i) n → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (X.locDensity g b β (i + 1) V) *
      (∫⁻ q, F q ∂bayesKernel X g b β i V) =
      ∫⁻ q, ENNReal.ofReal (X.locDensity g b β i q) *
        (ENNReal.ofReal (X.locTransition g b i q V) * F q) ∂productUnif (X.Grp i) n := by
  have hm := Measurable.of_uncurry_left (x := V)
    (bayes_measurable (n := n) X g b β hBlock A hn hr i hi)
  have hV := (density_regularity (n := n) X g b β hBlock A hn hr (i + 1) (by omega)).2 V
  rw [bayes_apply X g b β hBlock A hn hr i hi V, lintegral_withDensity_eq_lintegral_mul _ hm hF,
    ← lintegral_const_mul _ (hm.mul hF)]
  refine lintegral_congr fun q => ?_
  rw [Pi.mul_apply, ← mul_assoc, bayesWeight,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hV).ne' ENNReal.ofReal_ne_top, mul_assoc]

end SigmaModel.LocHistoryProof
