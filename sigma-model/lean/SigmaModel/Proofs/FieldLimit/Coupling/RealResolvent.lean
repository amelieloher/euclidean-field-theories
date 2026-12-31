module

public import SigmaModel.Proofs.FieldLimit.Coupling.RealGenerator
import all SigmaModel.Proofs.Model.Heat.Real

/-! # Realness of shifted field resolvents, L8155–L8186. -/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate NNReal

namespace SigmaModel.FieldCouplingProof

open Bg Bg.Spectrum

variable {ι : Type*} {n : ℕ} [MeasurableSpace ι] {μ : Measure (Config ι n)}

/-- Every positive-shift resolvent preserves real-valued classes. -/
theorem shifted_resolvent_real
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ)
    (hP : IsFormCalculus (gradGraph μ) P) (s : ℝ) (hs : 0 < s) (f : FunL2 μ)
    (hf : ∀ᵐ q ∂μ, (f q).im = 0) :
    ∀ᵐ q ∂μ, (P (resolventSymbol s) f q).im = 0 := by
  have hre : funConj μ f = f := (funConj_eq_self_iff f).mpr hf
  obtain ⟨u, ⟨hu, huf⟩, huniq⟩ := hP.resolvent s hs f
  have hmem := graphConj_mem hu.1
  have hweak : SolvesGraphForm (gradGraph μ) s f (graphConj μ u) := by
    refine ⟨hmem, fun v hv => ?_⟩
    have h := congrArg conj (hu.2 (graphConj μ v) (graphConj_mem hv))
    simp only [map_add, map_mul] at h
    have hreal : conj (RCLike.ofReal s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
    rw [hreal] at h
    have hfinner (a b : FunL2 μ) :
        conj ⟪a, funConj μ b⟫_ℂ = ⟪funConj μ a, b⟫_ℂ := by
      rw [← funConj_inner, show funConj μ (funConj μ b) = b from
        lpConj_involutive scalarConj Complex.conj_conj b]
    have hdinner (a b : FormL2 μ) :
        conj ⟪a, formConj μ b⟫_ℂ = ⟪formConj μ a, b⟫_ℂ := by
      rw [← lpConj_inner vectorConj vectorConj_inner]
      change ⟪formConj μ a, formConj μ (formConj μ b)⟫_ℂ = _
      rw [show formConj μ (formConj μ b) = b from
        lpConj_involutive vectorConj vectorConj_involutive b]
    change conj ⟪u.fst, funConj μ v.fst⟫_ℂ +
        (s : ℂ) * conj ⟪u.snd, formConj μ v.snd⟫_ℂ =
      conj ⟪f, funConj μ v.fst⟫_ℂ at h
    rw [hfinner, hdinner, hfinner, hre] at h
    exact h
  have heq : graphConj μ u = u := by
    -- Uniqueness of the weak form solution at a positive shift.
    let w := graphConj μ u - u
    have hw : w ∈ gradGraph μ := (gradGraph μ).sub_mem hmem hu.1
    have he : ⟪w.fst, w.fst⟫_ℂ + (s : ℂ) * ⟪w.snd, w.snd⟫_ℂ = 0 := by
      change ⟪(graphConj μ u).fst - u.fst, w.fst⟫_ℂ +
        (s : ℂ) * ⟪(graphConj μ u).snd - u.snd, w.snd⟫_ℂ = 0
      rw [inner_sub_left, inner_sub_left]
      linear_combination hweak.2 w hw - hu.2 w hw
    have he' := congrArg Complex.re he
    simp [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re, Complex.mul_im] at he'
    have h₁ : ‖w.fst‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖w.snd‖, mul_nonneg hs.le (sq_nonneg ‖w.snd‖)]
    have h₂ : ‖w.snd‖ ^ 2 = 0 := by
      have hh : s * ‖w.snd‖ ^ 2 = 0 := by nlinarith
      exact (mul_eq_zero.mp hh).resolve_left hs.ne'
    have hz : ‖w‖ ^ 2 = 0 := by rw [WithLp.prod_norm_sq_eq_of_L2, h₁, h₂, add_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hz))
  have h := congrArg WithLp.fst heq
  change funConj μ u.fst = u.fst at h
  rw [huf] at h
  exact (funConj_eq_self_iff _).mp h

/-- On real-valued scalar classes the real-part map preserves the L² norm. -/
theorem norm_realClass_eq {ι : Type} {n : ℕ} (μ : Measure (Config ι n))
    (f : FunL2 μ) (hf : ∀ᵐ q ∂μ, (f q).im = 0) :
    ‖realClass μ f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable
    (Lp.memLp _).aestronglyMeasurable
  filter_upwards [realClass_ae μ f, hf] with q hq hi
  rw [hq]
  have he : ((f q).re : ℂ) = f q := by
    apply Complex.ext
    · simp
    · simpa using hi.symm
  rw [← he, Complex.norm_real, Complex.ofReal_re]

end SigmaModel.FieldCouplingProof
