module

public import SigmaModel.Statements.Bg.Paths.GaussCompletion
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CoupledWithinCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Identification of the completed Gaussian law and its cost, L8224–L8236. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The mixed characteristic functional determines a finite joint law of two
Euclidean variables. -/
theorem joint_measure_ext_of_mixed_char {n d : ℕ}
    (μ ν : Measure (Amb n × Amb d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (ξ : Amb d) (φ : Amb n → ℂ), Measurable φ →
      (∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) →
      (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ)) ∂μ) =
      ∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ)) ∂ν) :
    μ = ν := by
  let F : Amb n × Amb d → WithLp 2 (Amb n × Amb d) := WithLp.toLp 2
  let G : WithLp 2 (Amb n × Amb d) → Amb n × Amb d := WithLp.ofLp
  have hF : Measurable F := WithLp.measurable_toLp _ _
  have hG : Measurable G := WithLp.measurable_ofLp _ _
  have hmap : μ.map F = ν.map F := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, charFun_apply]
    have hm : Measurable (fun x : WithLp 2 (Amb n × Amb d) =>
        Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) := by fun_prop
    rw [integral_map hF.aemeasurable hm.aestronglyMeasurable,
      integral_map hF.aemeasurable hm.aestronglyMeasurable]
    let φ : Amb n → ℂ := fun e => Complex.exp ((inner ℝ e (G t).1 : ℂ) * Complex.I)
    have hφ : Measurable φ := by dsimp [φ]; fun_prop
    have hφb : ∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C :=
      ⟨1, fun e => (Complex.norm_exp_ofReal_mul_I _).le⟩
    have hsplit (z : Amb n × Amb d) :
        Complex.exp ((inner ℝ (F z) t : ℂ) * Complex.I) =
          φ z.1 * Complex.exp (Complex.I * (inner ℝ (G t).2 z.2 : ℂ)) := by
      rw [WithLp.prod_inner_apply]
      change Complex.exp (((inner ℝ z.1 (G t).1 + inner ℝ z.2 (G t).2 : ℝ) : ℂ) *
        Complex.I) = _
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, real_inner_comm z.2 (G t).2]
      simp only [φ, mul_comm Complex.I]
    simp_rw [hsplit]
    exact h (G t).2 φ hφ hφb
  have he := congrArg (Measure.map G) hmap
  rwa [Measure.map_map hG hF, Measure.map_map hG hF,
    show G ∘ F = id from rfl, Measure.map_id, Measure.map_id] at he

/-- A joint law with a common first coordinate gives a coupling whose squared
cost is the squared difference of the second coordinates. -/
theorem coupledWithin_shared_direction {n d : ℕ} (γ : Measure (Amb n × Amb d × Amb d))
    (μ ν : Measure (Amb n × Amb d)) (c : ℝ)
    (hμ : γ.map (fun z => (z.1, z.2.1)) = μ)
    (hν : γ.map (fun z => (z.1, z.2.2)) = ν)
    (hc : (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂γ) ≤ ENNReal.ofReal (c ^ 2)) :
    CoupledWithin μ ν c := by
  let F : Amb n × Amb d × Amb d → (Amb n × Amb d) × (Amb n × Amb d) :=
    fun z => ((z.1, z.2.1), (z.1, z.2.2))
  let D : (Amb n × Amb d) × (Amb n × Amb d) → ℝ≥0∞ :=
    fun p => edist p.1.1 p.2.1 ^ 2 + edist p.1.2 p.2.2 ^ 2
  have hF : Measurable F := by fun_prop
  have hD : Measurable D := by dsimp [D]; fun_prop
  refine ⟨γ.map F, D, ?_, ?_, hD, ae_of_all _ fun _ => le_rfl, ?_⟩
  · rw [Measure.map_map measurable_fst hF]
    exact hμ
  · rw [Measure.map_map measurable_snd hF]
    exact hν
  · rw [lintegral_map hD hF]
    simpa [D, F, edist_eq_enorm_sub] using hc

end SigmaModel
