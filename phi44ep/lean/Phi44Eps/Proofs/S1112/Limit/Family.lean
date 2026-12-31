module

public import Phi44Eps.Proofs.S1112.Limit.JointLaws
public import Phi44Eps.Statements.Foundations.FndA.Stochastic

/-! The limiting laws are a linear family of laws with locally bounded second
moments, as in paper lines 3839–3844. -/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs.ScalingLimit

variable {ε : ℝ}

theorem finite_law_family (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hC : ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
      HasExpMoments (scalingLaw ε f) ∧ ConvergesWithMoments (fun R : ℝ => rescaledLaw ε 1 R f) atTop (scalingLaw ε f))
    {C : ℝ → ℝ} (hsecond : ∀ a b f, IsCc f → SupportedInCube a f → (∀ x, |f x| ≤ b) →
      Integrable (fun y => y ^ 2) (scalingLaw₁ ε f) ∧ ∫ y, y ^ 2 ∂scalingLaw₁ ε f ≤ C a * b ^ 2) :
    IsLinearFamilyOfLaws (fun _ f => scalingLaw ε f) := by
  refine ⟨fun k f hf => (hC k f hf).1.1, ?_, ?_⟩
  · intro k l A f hf
    let q : Fin l → Space → ℝ := fun i x => ∑ j, A i j * f j x
    let L : (Fin k → ℝ) → Fin l → ℝ := fun y => A *ᵥ y
    have hq (i : Fin l) : IsCc (q i) := isCc_linear f hf (A i)
    have hL : Continuous L := by
      change Continuous (fun (y : Fin k → ℝ) i => ∑ j, A i j * y j)
      fun_prop
    have hP := (hC k f hf).1.1
    have hQ := (hC l q hq).1.1
    have hE := critical_expMoments hε (one_pos : 0 < (1 : ℝ≥0∞))
    have ev (m : ℕ) (u : Fin m → Space → ℝ) (hu : ∀ i, IsCc (u i)) :
        ∀ᶠ R in atTop, IsProbabilityMeasure (rescaledLaw ε 1 R u) :=
      (eventually_ge_atTop (1 : ℝ)).mono fun R hR => (joint_expMoments hE hR u hu).1
    have H := weak_of_moments hP (ev k f hf) (hC k f hf).2
    have H' := weak_of_moments hQ (ev l q hq) (hC l q hq).2
    have HM := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ H hL
    have eqL : ∀ᶠ R in atTop, (toFinite (rescaledLaw ε 1 R f)).map L = toFinite (rescaledLaw ε 1 R q) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), ev k f hf, ev l q hq] with R hR hμ hν
      have hfin : IsFiniteMeasure (rescaledLaw ε 1 R f) := inferInstance
      have hfin' : IsFiniteMeasure (rescaledLaw ε 1 R q) := inferInstance
      rw [show toFinite (rescaledLaw ε 1 R f) = ⟨_, hfin⟩ from dite_eq_left hfin,
        show toFinite (rescaledLaw ε 1 R q) = ⟨_, hfin'⟩ from dite_eq_left hfin']
      apply Subtype.ext
      change (rescaledLaw ε 1 R f).map L = rescaledLaw ε 1 R q
      rw [rescaledLaw, Measure.map_map hL.measurable (Measurable.of_eval fun i => (rescaledField_continuous hR (hf i)).measurable)]
      congr 1
      funext φ i
      exact (rescaledField_linear hR f hf (A i) φ).symm
    exact congrArg (fun m : FiniteMeasure (Fin l → ℝ) => (m : Measure (Fin l → ℝ)))
      (tendsto_nhds_unique H' (HM.congr' eqL))
  · intro a
    refine ⟨C a, fun f b hf ha hb => ?_⟩
    have hfa : SupportedInCube a f := fun x ⟨i, hi⟩ => ha x
      (hi.trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i))
    have H := hsecond a b f hf hfa hb
    have hm : Measurable fun y : Fin 1 → ℝ => y 0 := measurable_pi_apply 0
    rw [scalingLaw₁] at H
    exact ⟨(integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).1 H.1,
      (integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable) ▸ H.2⟩

end Phi44Eps.Proofs.ScalingLimit
