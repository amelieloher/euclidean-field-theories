module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Differentiated fourth-order Hessian bound after the square cancellations (L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore

/-- Function-valued cancellation of the lower-order pieces preserves the fourth-order
budget under every derivative of the common path parameter. -/
theorem hessian_jet_fourth_order {D E F I : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (B : E →L[ℝ] E →L[ℝ] F) (S : Finset I)
    (a b c a' b' c' : I → D → E) (x : D) {t A : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    (ha : ∀ i ∈ S, LiftFlatScore.JetAt r (a i) x (A * t))
    (hb : ∀ i ∈ S, LiftFlatScore.JetAt r (b i) x (A * t ^ 2))
    (hc : ∀ i ∈ S, LiftFlatScore.JetAt r (c i) x (A * t ^ 3))
    (ha' : ∀ i ∈ S, LiftFlatScore.JetAt r (a' i) x (A * t))
    (hb' : ∀ i ∈ S, LiftFlatScore.JetAt r (b' i) x (A * t ^ 2))
    (hc' : ∀ i ∈ S, LiftFlatScore.JetAt r (c' i) x (A * t ^ 3))
    (h₁ : ∀ z, ∑ i ∈ S, B (a i z) (a' i z) = 0)
    (h₂ : ∀ z, ∑ i ∈ S, B (a i z) (b' i z) = 0)
    (h₃ : ∀ z, ∑ i ∈ S, B (b i z) (a' i z) = 0) :
    LiftFlatScore.JetAt r
      (fun z => ∑ i ∈ S, B (a i z + b i z + c i z) (a' i z + b' i z + c' i z))
      x (S.card * (6 * 2 ^ r * ‖B‖ * A ^ 2 * t ^ 4)) := by
  classical
  have he :
      (fun z => ∑ i ∈ S, B (a i z + b i z + c i z) (a' i z + b' i z + c' i z)) =
      fun z => ∑ i ∈ S, (B (b i z + c i z) (b' i z + c' i z) +
        B (a i z) (c' i z) + B (c i z) (a' i z)) := by
    funext z
    calc
      _ = ∑ i ∈ S, (B (a i z) (a' i z) + B (a i z) (b' i z) + B (b i z) (a' i z) +
          (B (b i z + c i z) (b' i z + c' i z) + B (a i z) (c' i z) +
            B (c i z) (a' i z))) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_add, _root_.add_apply]
        abel
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, h₁, h₂, h₃, zero_add, zero_add, zero_add]
  rw [he]
  have ht3 : t ^ 3 ≤ t ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ht _) ht1
  have hadd (i : I) (hi : i ∈ S) :
      LiftFlatScore.JetAt r (fun z => b i z + c i z) x (2 * A * t ^ 2) :=
    ((hb i hi).add (hc i hi)).mono
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ht3 hA)).trans_eq (by ring))
  have hadd' (i : I) (hi : i ∈ S) :
      LiftFlatScore.JetAt r (fun z => b' i z + c' i z) x (2 * A * t ^ 2) :=
    ((hb' i hi).add (hc' i hi)).mono
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ht3 hA)).trans_eq (by ring))
  have hB (i : I) (hi : i ∈ S) :
      LiftFlatScore.JetAt r (fun z => B (b i z + c i z) (b' i z + c' i z) +
        B (a i z) (c' i z) + B (c i z) (a' i z)) x
        (6 * 2 ^ r * ‖B‖ * A ^ 2 * t ^ 4) := by
    refine (((hadd i hi).bilinear (hadd' i hi) B).add
      ((ha i hi).bilinear (hc' i hi) B) |>.add ((hc i hi).bilinear (ha' i hi) B)).mono ?_
    ring_nf
    exact le_rfl
  have h := LiftFlatScore.JetAt.sum S hB
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat] using h

end SigmaModel.Orbit
