module

public import Phi44.Proofs.S1314.Cubic.FormIntegration
import Phi44.Proofs.S1314.Cubic.RateIntegration

/-!
# Integrability of the rate-parametrized energy

Positive-rate weak resolvents have continuous energy on compact
intervals separated from zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval InnerProductSpace

namespace Phi44.Proofs

/-- The energy function in the rate identity is interval integrable. -/
public theorem cubic_weak_form_rate_integrable {X : Type} [Fintype X] [DecidableEq X]
    (μ : Measure (X → ℝ)) (S : Submodule ℝ ((X → ℝ) → ℂ)) (z : (X → ℝ) → ℂ) (hz : MemLp z 2 μ)
    (f : ℝ → (X → ℝ) → ℂ) (v : ℝ → (X → ℝ) → X → ℂ)
    (h : ∀ s > 0, IsFormResolvent μ S s z (f s) (v s))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s => (sqNormField μ (v s)).toReal) volume a b := by
  classical
  let E : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.rclikeToReal ℂ _
  let V : InnerProductSpace ℝ (Lp (EuclideanSpace ℂ X) 2 μ) := InnerProductSpace.rclikeToReal ℂ _
  let : Inner ℝ (Lp ℂ 2 μ) := E.toInner
  let : Inner ℝ (Lp (EuclideanSpace ℂ X) 2 μ) := V.toInner
  let F (s : ℝ) := if hs : 0 < s then (h s hs).2.2.1.1.toLp (f s) else 0
  let G (s : ℝ) := if hs : 0 < s then
    (cubic_vector_memLp (h s hs).2.2.1.2.1).toLp (fun φ => WithLp.toLp 2 (v s φ)) else 0
  have hgraph : ∀ s > 0, (F s, G s) ∈ cubic_form_graph μ S ∧
      ∀ w ∈ cubic_form_graph μ S,
        ⟪w.2, G s⟫_ℝ + s * ⟪w.1, F s⟫_ℝ = ⟪w.1, hz.toLp z⟫_ℝ := by
    intro s hs
    dsimp only [F, G]
    rw [dite_eq_left hs, dite_eq_left hs]
    refine ⟨⟨f s, v s, (h s hs).2.2.1, (h s hs).2.1, rfl⟩, ?_⟩
    rintro w ⟨k, w₀, hw, hk, rfl⟩
    change (⟪_, _⟫_ℂ).re + s * (⟪_, _⟫_ℂ).re = (⟪_, _⟫_ℂ).re
    rw [cubic_vector_inner hw.2.1 (h s hs).2.2.1.2.1,
      cubic_scalar_inner hw.1 (h s hs).2.2.1.1, cubic_scalar_inner hw.1 hz]
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re ((h s hs).2.2.2 k w₀ hk hw)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hgn s (hs : 0 < s) : ‖G s‖ ^ 2 = (sqNormField μ (v s)).toReal := by
    simp only [G, dite_eq_left hs]
    exact cubic_vector_norm_sq (h s hs).2.2.1.2.1
  apply ContinuousOn.congr _ (fun s hs => (hgn s (ha.trans_le hs.1)).symm)
  intro x hx
  exact ((cubic_form_graph_resolvent_continuousAt (E := Lp ℂ 2 μ)
    (F := Lp (EuclideanSpace ℂ X) 2 μ) (cubic_form_graph μ S)
    (hz.toLp z) F G hgraph (ha.trans_le hx.1)).2.norm.pow 2).continuousWithinAt

end Phi44.Proofs
