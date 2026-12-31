module

public import SigmaModel.Statements.Euclid.Flow

/-!
# A bounded Hessian supplies a range envelope in the zero pseudometric
Used for the range-independent covariance identity at P2:L2622–2624.
-/

public section

open Finset

namespace SigmaModel.EuclidCovariance

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem range_zero [PseudoMetricSpace ι] (hdist : ∀ x y : ι, dist x y = 0)
    (γ : ℝ) (W : EuclidCoords ι d → ℝ) (hW : EuclidPotential W γ) :
    ∃ B : ι → ι → ℝ, EuclidRange W B 1 0 := by
  obtain ⟨K,hK⟩ := hW.2.2.2
  let B := fun (_ _ : ι) => (d : ℝ)^2 * |K|
  refine ⟨B,by norm_num,le_rfl,fun _ _ => ⟨by dsimp [B]; positivity,rfl⟩,?_,?_⟩
  · intro z x y v w
    let V := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖
    let U := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖
    have hv (k : Fin d) : |v k| ≤ V :=
      PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) k
    have hw (l : Fin d) : |w l| ≤ U :=
      PiLp.norm_apply_le (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) l
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k : Fin d, ∑ l : Fin d, (V * |K| * U) := by
        apply sum_le_sum
        intro k _
        refine (norm_sum_le _ _).trans ?_
        apply sum_le_sum
        intro l _
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul
          (mul_le_mul (hv k) ((hK z (x,k) (y,l)).trans (le_abs_self K))
            (abs_nonneg _) (norm_nonneg _))
          (hw l) (abs_nonneg _) (by dsimp [V]; positivity)
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, B, V, U]
        ring
  · intro x
    simp [hdist]

theorem propagator_entry [PseudoMetricSpace ι] (hdist : ∀ x y : ι, dist x y = 0)
    {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (W : EuclidCoords ι d → ℝ)
    (X : Ω → ℝ → EuclidCoords ι d) (G : EuclidPropagator Ω ι d)
    (hW : EuclidPotential W γ) (hG : G.IsSolution W X)
    (hp : EuclidPropagatorBound.Stmt) :
    ∀ ξ t (c e : EuclidCoord ι d), 0 ≤ t → |G ξ t 0 c e| ≤ Real.exp (-γ*t/2) := by
  obtain ⟨B,hB⟩ := range_zero hdist γ W hW
  intro ξ t c e ht
  have h := hp d γ 1 0 W B X G hW hB hG ξ 0 t ht c.1 e.1
    (Pi.single c.2 1) (Pi.single e.2 1)
  change _ ≤ Real.exp (-γ * (t-0) / 2 - euclidRate γ 1 0 * dist c.1 e.1) *
    ‖(PiLp.single 2 c.2 (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ *
    ‖(PiLp.single 2 e.2 (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ at h
  simpa [Pi.single_apply, hdist, PiLp.norm_single] using h

end

end SigmaModel.EuclidCovariance
