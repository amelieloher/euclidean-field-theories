module

public import YMFlow.M2.Proofs.TorusMoment.EBound
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Taylor.Taylor26

/-!
# The bound of the `E` part of the torus moment

`|Σ_x |x_1|² b_E((0,2),(x,2))| ≤ P² B`, where `B` bounds the weighted sums of `|D²E_X|` over the
sets `X ∋ e` with `diam X ≥ P/10`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem w_le (x : Torus L) : ((CoordAbs.cabs x : ℕ) : ℝ) ^ 2 ≤ ((L : ℕ) : ℝ) ^ 2 / 4 := by
  have h := cabs_le_half L x
  have h' : 2 * ((CoordAbs.cabs x : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((CoordAbs.cabs x : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem large_real (d : AdmissibleData N c C Cj L α H) (B : ℝ) (hB : 0 ≤ B) (ξ : Lie N) (hξ : ‖ξ‖ ≤ 1)
    (hOrd : ∀ e : Link (Torus L),
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X ∧ ((L : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
        ∑' es : Fin 1 → Link (Torus L),
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) : ℝ)) ^ (1 : ℝ)) *
            M2.grpCoef (d.E X) X 1 (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) ≤ ENNReal.ofReal B) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => ((L : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
      ∑ t : Pt (Torus L), ∑ y : Pt (Torus L),
        |hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ, atLink ((y, (1 : Dir)) : Link (Torus L)) ξ]| ≤
      4 * ((L : ℕ) : ℝ) ^ 4 * B := by
  have h := large_sum_le d B ξ hξ hOrd
  have hnn : ∀ X t y, 0 ≤ |hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ,
      atLink ((y, (1 : Dir)) : Link (Torus L)) ξ]| := fun _ _ _ => abs_nonneg _
  simp only [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn _ _ _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hnn _ _ _)] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Lib.Taylor.card_link_SmoothEnergy] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **The `E` part**: `|Σ_x |x_1|² b_E((0,2),(x,2))| ≤ P² B` for `P ≥ 4`. -/
theorem Emom_le (d : AdmissibleData N c C Cj L α H) (hP : 4 ≤ (L : ℕ)) (B : ℝ) (hB : 0 ≤ B)
    (hOrd : ∀ e : Link (Torus L),
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X ∧ ((L : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
        ∑' es : Fin 1 → Link (Torus L),
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) : ℝ)) ^ (1 : ℝ)) *
            M2.grpCoef (d.E X) X 1 (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) ≤ ENNReal.ofReal B) :
    |∑ x : Pt (Torus L), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
        blockScalar (fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 ![B, B])
          ((0 : Pt (Torus L)), (1 : Dir)) (x, 1)| ≤ ((L : ℕ) : ℝ) ^ 2 * B := by
  rw [Emom_eq]
  set P : ℝ := ((L : ℕ) : ℝ)
  have hP0 : 0 < P := by positivity
  set S := fun (a : LieIdx N) (X : Finset (Link (Torus L))) => ∑ t : Pt (Torus L), ∑ y : Pt (Torus L),
    ((CoordAbs.cabs ((y - t) 0) : ℕ) : ℝ) ^ 2 *
      hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) (lieBasis N a),
        atLink ((y, (1 : Dir)) : Link (Torus L)) (lieBasis N a)]
  have hS : ∀ a, |∑ X, S a X| ≤ P ^ 2 / 4 * (4 * P ^ 4 * B) := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun X : Finset (Link (Torus L)) => P / 10 ≤ (sdiam X : ℝ))]
    have h0 : ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => ¬ P / 10 ≤ (sdiam X : ℝ)),
        S a X = 0 := by
      refine Finset.sum_eq_zero fun X hX => ?_
      have hX' := (Finset.mem_filter.1 hX).2
      push Not at hX'
      have : 10 * sdiam X ≤ (L : ℕ) := by
        have : ((10 * sdiam X : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact key_moment d X hP this _
    rw [h0, add_zero]
    have hξ : ‖lieBasis N a‖ ≤ 1 := le_of_eq ((lieBasis N).orthonormal.1 a)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (large_real d B hB _ hξ hOrd) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (w_le _) (abs_nonneg _)
  have hc : 0 ≤ (Fintype.card (LieIdx N) : ℝ)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hc]
  calc (P ^ 4)⁻¹ * ((Fintype.card (LieIdx N) : ℝ)⁻¹ * |∑ a, ∑ X, S a X|)
      ≤ (P ^ 4)⁻¹ * ((Fintype.card (LieIdx N) : ℝ)⁻¹ *
          ((Fintype.card (LieIdx N) : ℝ) * (P ^ 2 / 4 * (4 * P ^ 4 * B)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun a _ => hS a).trans ?_
        simp
    _ ≤ P ^ 2 * B := by
        by_cases h0 : (Fintype.card (LieIdx N) : ℝ) = 0
        · rw [h0]; simp; positivity
        · rw [← mul_assoc ((Fintype.card (LieIdx N) : ℝ)⁻¹), inv_mul_cancel₀ h0, one_mul]
          refine le_of_eq ?_
          field_simp

end YMFlow.M2.Proofs.TorusMoment
