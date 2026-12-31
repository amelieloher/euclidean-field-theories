module

public import SigmaModel.Proofs.Cal.CancelContraction.Prediction
public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Proofs.Loc.FreeMoment.Stein

/-!
# Relative rotation produced by prediction, P2:L4944–4953
After subtracting the generator at the fine anchor the predicted tangent
velocity has the required weighted bound with one inverse block side.
-/

public section

namespace SigmaModel.CalCancelContraction

open Bg Compact Stiff Grad

theorem meanGenerator_skew {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (z : g.X) :
    SpinSkew (meanGenerator D V w z) := by
  intro u v
  simp only [meanGenerator, generator, sum_apply, smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun Y _ => by
    rw [LocFreeMoment.spinGenerator_skew (V Y) (w Y) u v, mul_neg]

private theorem spinSkew_sub {n : ℕ} {A B : Amb n →L[ℝ] Amb n}
    (hA : SpinSkew A) (hB : SpinSkew B) : SpinSkew (A-B) := by
  intro u v
  simp only [sub_apply, inner_sub_left, inner_sub_right, hA u v, hB u v]
  ring

/-- The averaged skew generator has a bounded common part at the anchor and its
relative part gains the inverse block side in the weighted tangent bound. -/
theorem relative_velocity {rate B : ℝ} (hrate : 0 < rate) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Grid} {d : ℕ}, g.Legal →
    ∀ D : ConditionalData g d, g.PredictionBound D.φ D.incoming.K rate B →
    ∀ (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X),
    (∀ Y, ‖w Y‖ ≤ 1 + (siteDist (g.index x) Y : ℝ)) →
    let A := meanGenerator D V w x
    SpinSkew A ∧ ‖A‖ ≤ C ∧
    ∀ q : Config g.X (d+1), ∀ z,
      let v := (meanGenerator D V w z - A) (q z : Amb (d+1))
      inner ℝ (q z : Amb (d+1)) v = 0 ∧
        ‖v‖ ≤ C / g.L * (siteDist z x : ℝ) := by
  obtain ⟨K, hK, hk⟩ := prediction_linear_growth hrate hB
  refine ⟨2*K, by positivity, ?_⟩
  intro g d hleg D hpred V w x hw A
  have hh (Y : g.Y) : ‖generator V w Y‖ ≤ 2 * (1 + (siteDist (g.index x) Y : ℝ)) := by
    have h1 := LocFreeMoment.spinGenerator_norm (V Y : Amb (d+1)) (w Y)
    simp only [norm_eq_of_mem_sphere (V Y), mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hw Y) zero_le_two)
  obtain ⟨hval, hdiff⟩ := hk g hleg D.φ D.incoming.K hpred x (generator V w) 2 zero_le_two hh
  refine ⟨meanGenerator_skew D V w x, ?_, ?_⟩
  · have hₓ := hval x
    simp only [(Bg.PathGeometry.dist_zero_iff _ _).2 rfl, Nat.cast_zero, add_zero,
      mul_one] at hₓ
    simpa [A, meanGenerator, mul_comm] using hₓ
  · intro q z v
    let R := meanGenerator D V w z - A
    have hR : SpinSkew R := spinSkew_sub (meanGenerator_skew D V w z)
      (meanGenerator_skew D V w x)
    have ht := hR (q z : Amb (d+1)) (q z : Amb (d+1))
    rw [real_inner_comm] at ht
    refine ⟨by change inner ℝ (q z : Amb (d+1)) (R (q z)) = 0; linarith only [ht], ?_⟩
    have h1 := R.le_opNorm (q z : Amb (d+1))
    rw [norm_eq_of_mem_sphere (q z), mul_one] at h1
    refine h1.trans ?_
    have hb := hdiff z
    change ‖R‖ ≤ K * 2 * ((siteDist x z : ℝ) / g.L) at hb
    rw [Bg.PathGeometry.dist_comm x z] at hb
    exact hb.trans_eq (by ring)

end SigmaModel.CalCancelContraction
