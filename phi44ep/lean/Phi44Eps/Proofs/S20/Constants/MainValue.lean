module

public import Phi44Eps.Proofs.S20.Constants.Weights
import Phi44Eps.Proofs.S20.Diagram.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The main terms (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9135–9141 and 9160–9166. `profOne α s q = e^{-s|q|^α}/|q|^α` and `profZero α s q = e^{-s|q|^α}`. The integral of `profOne(p₁) profOne(p₂) profOne(p₁+p₂)` is `(2π)⁶ I(s)`. The integral of
`profOne(p₁) profOne(p₂) profZero(p₁+p₂)` is one third of that of `Σ_α e^{-sΣ_α}/(|p₁|^α |p₂|^α |p₃|^α)`, by symmetry, and this is `-(d/ds) (2π)⁶ I(s)`, which scaling gives in closed form.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

/-- `e^{-s|q|^α}/|q|^α`. -/
@[expose] noncomputable def profOne (α s : ℝ) (q : Space) : ℝ := Real.exp (-(s * ‖q‖ ^ α)) * (‖q‖ ^ α)⁻¹

/-- `e^{-s|q|^α}`. -/
@[expose] noncomputable def profZero (α s : ℝ) (q : Space) : ℝ := Real.exp (-(s * ‖q‖ ^ α))

theorem profOne_nonneg (α s : ℝ) (q : Space) : 0 ≤ profOne α s q := by unfold profOne; positivity
theorem profZero_nonneg (α s : ℝ) (q : Space) : 0 ≤ profZero α s q := (Real.exp_pos _).le
theorem measurable_profOne (α s : ℝ) : Measurable (profOne α s) := by unfold profOne; fun_prop
theorem measurable_profZero (α s : ℝ) : Measurable (profZero α s) := by unfold profZero; fun_prop

/-- `Σ_α`. -/
private noncomputable def total (α : ℝ) (p : Space × Space) : ℝ := ‖p.1‖ ^ α + ‖p.2‖ ^ α + ‖p.1 + p.2‖ ^ α

private theorem total_nonneg (α : ℝ) (p : Space × Space) : 0 ≤ total α p := by unfold total; positivity
private theorem measurable_total (α : ℝ) : Measurable (total α) := by unfold total; fun_prop

private theorem integrand_total (α s : ℝ) (p : Space × Space) :
    diagramIntegrand α s p = Real.exp (-(s * total α p)) * (‖p.1‖ ^ α * ‖p.2‖ ^ α * ‖p.1 + p.2‖ ^ α)⁻¹ := by
  rw [diagramIntegrand, norm_third, total, neg_mul, div_eq_mul_inv]

theorem profOne_three (α s : ℝ) (p : Space × Space) : profOne α s p.1 * profOne α s p.2 * profOne α s (p.1 + p.2) = diagramIntegrand α s p := by
  rw [integrand_total, profOne, profOne, profOne, total, mul_add, mul_add, neg_add, neg_add, Real.exp_add, Real.exp_add, mul_inv, mul_inv]
  ring

theorem profOne_two (α s : ℝ) {p : Space × Space} (h : 0 < ‖p.1 + p.2‖) :
    profOne α s p.1 * profOne α s p.2 * profZero α s (p.1 + p.2) = ‖p.1 + p.2‖ ^ α * diagramIntegrand α s p := by
  have h1 : ‖p.1 + p.2‖ ^ α * (‖p.1 + p.2‖ ^ α)⁻¹ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos h _).ne'
  rw [integrand_total, profOne, profOne, profZero, total, mul_add, mul_add, neg_add, neg_add, Real.exp_add, Real.exp_add, mul_inv, mul_inv]
  linear_combination -(Real.exp (-(s * ‖p.1‖ ^ α)) * Real.exp (-(s * ‖p.2‖ ^ α)) * Real.exp (-(s * ‖p.1 + p.2‖ ^ α)) * (‖p.1‖ ^ α)⁻¹ * (‖p.2‖ ^ α)⁻¹) * h1

/-! ### The weight bounds the integrands -/

private theorem norm_le_total {α x : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x) : x ≤ 1 + x ^ α := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_nonneg hx α]
  · linarith [Real.self_le_rpow_of_one_le h hα]

private theorem norms_le {α : ℝ} (hα : 1 ≤ α) (p : Space × Space) : ‖p.1‖ + ‖p.2‖ + ‖p.1 + p.2‖ ≤ 3 + total α p := by
  have h1 := norm_le_total hα (norm_nonneg p.1)
  have h2 := norm_le_total hα (norm_nonneg p.2)
  have h3 := norm_le_total hα (norm_nonneg (p.1 + p.2))
  unfold total; linarith

private theorem exp_bounds {S s : ℝ} (hS : 0 ≤ S) (hs : 1 ≤ s) : Real.exp (-(s * S)) * (4 + S) ≤ 16 * Real.exp (-(1 / 2 * S)) ∧
    S * Real.exp (-(s * S)) * (4 + S) ≤ 16 * Real.exp (-(1 / 2 * S)) := by
  have h1 : Real.exp (-(s * S)) ≤ Real.exp (-(1 / 2 * S)) * Real.exp (-(1 / 2 * S)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 2 * S by positivity)
  have h3 : Real.exp (1 / 2 * S) * Real.exp (-(1 / 2 * S)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he := Real.exp_pos (-(1 / 2 * S))
  have key (P : ℝ) (hP0 : 0 ≤ P) (hP : P ≤ 16 * Real.exp (1 / 2 * S)) : P * Real.exp (-(s * S)) ≤ 16 * Real.exp (-(1 / 2 * S)) := by
    calc P * Real.exp (-(s * S)) ≤ P * (Real.exp (-(1 / 2 * S)) * Real.exp (-(1 / 2 * S))) := mul_le_mul_of_nonneg_left h1 hP0
      _ = P * Real.exp (-(1 / 2 * S)) * Real.exp (-(1 / 2 * S)) := by ring
      _ ≤ 16 * Real.exp (1 / 2 * S) * Real.exp (-(1 / 2 * S)) * Real.exp (-(1 / 2 * S)) := by gcongr
      _ = 16 * (Real.exp (1 / 2 * S) * Real.exp (-(1 / 2 * S))) * Real.exp (-(1 / 2 * S)) := by ring
      _ = _ := by rw [h3, mul_one]
  constructor
  · rw [mul_comm]; exact key _ (by positivity) (by nlinarith)
  · rw [show S * Real.exp (-(s * S)) * (4 + S) = S * (4 + S) * Real.exp (-(s * S)) by ring]
    exact key _ (by positivity) (by nlinarith)

theorem profOne_three_le {α s : ℝ} (hα : 1 ≤ α) (hs : 1 ≤ s) (p : Space × Space) :
    profOne α s p.1 * profOne α s p.2 * profOne α s (p.1 + p.2) * (1 + (‖p.1‖ + ‖p.2‖ + ‖p.1 + p.2‖)) ≤ 16 * dom α p := by
  have hn := norms_le hα p
  have h := (exp_bounds (total_nonneg α p) hs).1
  rw [profOne_three, dom, integrand_total, integrand_total]
  set I := (‖p.1‖ ^ α * ‖p.2‖ ^ α * ‖p.1 + p.2‖ ^ α)⁻¹ with hI
  have hI0 : 0 ≤ I := by positivity
  calc _ ≤ Real.exp (-(s * total α p)) * I * (4 + total α p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = Real.exp (-(s * total α p)) * (4 + total α p) * I := by ring
    _ ≤ 16 * Real.exp (-(1 / 2 * total α p)) * I := mul_le_mul_of_nonneg_right h hI0
    _ = _ := by ring

theorem profOne_two_le {α s : ℝ} (hα : 1 ≤ α) (hs : 1 ≤ s) {p : Space × Space} (hp : 0 < ‖p.1 + p.2‖) :
    profOne α s p.1 * profOne α s p.2 * profZero α s (p.1 + p.2) * (1 + (‖p.1‖ + ‖p.2‖ + ‖p.1 + p.2‖)) ≤ 16 * dom α p := by
  have hn := norms_le hα p
  have h := (exp_bounds (total_nonneg α p) hs).2
  have hS : ‖p.1 + p.2‖ ^ α ≤ total α p := by
    have h1 := Real.rpow_nonneg (norm_nonneg p.1) α
    have h2 := Real.rpow_nonneg (norm_nonneg p.2) α
    unfold total; linarith
  rw [profOne_two _ _ hp, dom, integrand_total, integrand_total]
  set I := (‖p.1‖ ^ α * ‖p.2‖ ^ α * ‖p.1 + p.2‖ ^ α)⁻¹ with hI
  have hI0 : 0 ≤ I := by positivity
  have hT := total_nonneg α p
  calc _ ≤ total α p * (Real.exp (-(s * total α p)) * I) * (4 + total α p) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS (by positivity)) (by linarith) (by positivity) (by positivity)
    _ = total α p * Real.exp (-(s * total α p)) * (4 + total α p) * I := by ring
    _ ≤ 16 * Real.exp (-(1 / 2 * total α p)) * I := mul_le_mul_of_nonneg_right h hI0
    _ = _ := by ring

/-! ### The second integral -/

section

variable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5)
include hε hε1

theorem integral_diagram {s : ℝ} (hs : 0 < s) :
    ∫ p, diagramIntegrand (alphaExp ε) s p = s ^ (3 - 6 / alphaExp ε) * ∫ p, diagramIntegrand (alphaExp ε) 1 p := by
  obtain ⟨C, -, h⟩ := diagramIntegral
  have h1 := ((h ε hε hε1).1 s hs).2
  have hπ : (2 * Real.pi) ^ 6 ≠ 0 := by have := Real.pi_pos; positivity
  rwa [Phi44Eps.diagramIntegral, Phi44Eps.diagramIntegral, mul_div_assoc', div_left_inj' hπ] at h1

theorem integrable_diagram {s : ℝ} (hs : 0 < s) : Integrable (diagramIntegrand (alphaExp ε) s) := by
  obtain ⟨C, -, h⟩ := diagramIntegral
  exact ((h ε hε hε1).1 s hs).1

private theorem total_mul_le {s x : ℝ} (hs : 0 < s) (hx : s / 2 < x) (p : Space × Space) :
    total (alphaExp ε) p * diagramIntegrand (alphaExp ε) x p ≤ 4 / s * diagramIntegrand (alphaExp ε) (s / 4) p := by
  rw [integrand_total, integrand_total]
  set S := total (alphaExp ε) p with hS
  have hS0 : 0 ≤ S := total_nonneg _ p
  have h1 : S * Real.exp (-(x * S)) ≤ 4 / s * Real.exp (-(s / 4 * S)) := by
    have h2 : s / 4 * S ≤ Real.exp (s / 4 * S) := by linarith [Real.add_one_le_exp (s / 4 * S)]
    have h3 : S ≤ 4 / s * Real.exp (s / 4 * S) := by
      calc S = 4 / s * (s / 4 * S) := by field_simp
        _ ≤ _ := by gcongr
    calc S * Real.exp (-(x * S)) ≤ 4 / s * Real.exp (s / 4 * S) * Real.exp (-(s / 2 * S)) := by gcongr
      _ = 4 / s * (Real.exp (s / 4 * S) * Real.exp (-(s / 2 * S))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem integral_total {s : ℝ} (hs : 0 < s) : Integrable (fun p => total (alphaExp ε) p * diagramIntegrand (alphaExp ε) s p) ∧
    ∫ p, total (alphaExp ε) p * diagramIntegrand (alphaExp ε) s p = (6 / alphaExp ε - 3) * s ^ (2 - 6 / alphaExp ε) * ∫ p, diagramIntegrand (alphaExp ε) 1 p := by
  set α := alphaExp ε
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Space × Space))) (F := fun x p => diagramIntegrand α x p)
    (F' := fun x p => -(total α p * diagramIntegrand α x p)) (x₀ := s) (s := Ioi (s / 2)) (bound := fun p => 4 / s * diagramIntegrand α (s / 4) p)
    (Ioi_mem_nhds (by linarith)) (.of_forall fun x => (measurable_diagramIntegrand α x).aestronglyMeasurable) (integrable_diagram hε hε1 hs)
    ((measurable_total α).mul (measurable_diagramIntegrand α s)).neg.aestronglyMeasurable
    (.of_forall fun p x hx => by
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (total_nonneg α p) (diagramIntegrand_nonneg α x p))]
      exact total_mul_le hε hε1 hs hx p)
    ((integrable_diagram hε hε1 (by positivity)).const_mul _)
    (.of_forall fun p x _ => by
      simp only [integrand_total]
      have h1 : HasDerivAt (fun x => Real.exp (-(x * total α p))) (Real.exp (-(x * total α p)) * -(1 * total α p)) x := (((hasDerivAt_id x).mul_const _).neg).exp
      exact (h1.mul_const _).congr_deriv (by ring))
  obtain ⟨h1, h2⟩ := hd
  have h3 : HasDerivAt (fun x => ∫ p, diagramIntegrand α x p) ((3 - 6 / α) * s ^ (3 - 6 / α - 1) * ∫ p, diagramIntegrand α 1 p) s := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul_const _).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact integral_diagram hε hε1 hx
  have h4 := h2.unique h3
  rw [integral_neg] at h4
  refine ⟨h1.neg.congr (.of_forall fun p => by simp), ?_⟩
  rw [show 2 - 6 / α = 3 - 6 / α - 1 by ring]
  linarith

/-- The integral over the momenta in `𝓘₂`, without the errors (line 9162). -/
theorem integral_two {s : ℝ} (hs : 0 < s) : ∫ p : Space × Space, profOne (alphaExp ε) s p.1 * profOne (alphaExp ε) s p.2 * profZero (alphaExp ε) s (p.1 + p.2) =
    (6 / alphaExp ε - 3) / 3 * s ^ (2 - 6 / alphaExp ε) * ∫ p, diagramIntegrand (alphaExp ε) 1 p := by
  obtain ⟨hi, hv⟩ := integral_total hε hε1 hs
  set α := alphaExp ε
  have hm := measurable_diagramIntegrand α s
  have part (g : Space × Space → ℝ) (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p) (h1 : ∀ p, g p ≤ total α p) : Integrable fun p => g p * diagramIntegrand α s p := by
    refine hi.mono' (hg.mul hm).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h0 p) (diagramIntegrand_nonneg α s p))]
    exact mul_le_mul_of_nonneg_right (h1 p) (diagramIntegrand_nonneg α s p)
  have q1 (p : Space × Space) : 0 ≤ ‖p.1‖ ^ α := by positivity
  have q2 (p : Space × Space) : 0 ≤ ‖p.2‖ ^ α := by positivity
  have q3 (p : Space × Space) : 0 ≤ ‖p.1 + p.2‖ ^ α := by positivity
  have i1 := part (fun p => ‖p.1‖ ^ α) (by fun_prop) q1 fun p => by unfold total; linarith [q2 p, q3 p]
  have i2 := part (fun p => ‖p.2‖ ^ α) (by fun_prop) q2 fun p => by unfold total; linarith [q1 p, q3 p]
  have i3 := part (fun p => ‖p.1 + p.2‖ ^ α) (by fun_prop) q3 fun p => by unfold total; linarith [q1 p, q2 p]
  have c1 : ∫ p : Space × Space, ‖p.2‖ ^ α * diagramIntegrand α s p = ∫ p : Space × Space, ‖p.1‖ ^ α * diagramIntegrand α s p := by
    rw [← integral_cycle (f := fun p : Space × Space => ‖p.1‖ ^ α * diagramIntegrand α s p) ((by fun_prop : Measurable fun p : Space × Space => ‖p.1‖ ^ α).mul hm)]
    simp only [diagramIntegrand_cycle]
  have c2 : ∫ p : Space × Space, ‖p.1 + p.2‖ ^ α * diagramIntegrand α s p = ∫ p : Space × Space, ‖p.2‖ ^ α * diagramIntegrand α s p := by
    rw [← integral_cycle (f := fun p : Space × Space => ‖p.2‖ ^ α * diagramIntegrand α s p) ((by fun_prop : Measurable fun p : Space × Space => ‖p.2‖ ^ α).mul hm)]
    simp only [diagramIntegrand_cycle, norm_neg]
  have hsum : ∫ p, total α p * diagramIntegrand α s p = (∫ p : Space × Space, ‖p.1‖ ^ α * diagramIntegrand α s p) +
      (∫ p : Space × Space, ‖p.2‖ ^ α * diagramIntegrand α s p) + ∫ p : Space × Space, ‖p.1 + p.2‖ ^ α * diagramIntegrand α s p := by
    have e1 := integral_add i1 i2
    have e2 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at e2
    rw [← e1, ← e2]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [total]; ring
  have he : ∫ p : Space × Space, profOne α s p.1 * profOne α s p.2 * profZero α s (p.1 + p.2) = ∫ p : Space × Space, ‖p.1 + p.2‖ ^ α * diagramIntegrand α s p := by
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_pos] with p hp
    exact profOne_two α s hp.2.2
  rw [he]
  rw [hv] at hsum
  linarith

end

end Phi44Eps.Proofs.LowerConst
