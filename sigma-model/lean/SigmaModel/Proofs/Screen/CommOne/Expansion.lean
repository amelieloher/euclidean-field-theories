module

public import SigmaModel.Proofs.Screen.CommOne.Profiles

/-!
# Expansion of the retained score commutator (L6031, L6044–L6049)
The scale telescope for each coordinate-plane product is combined with the matrix identity.
-/

public section

namespace SigmaModel.ScreenCommOne

open FormCalc

noncomputable section

@[expose] def coefficient {n : ℕ} (a : Fin n × Fin n)
    (z : (Fin n × Fin n) × (Fin n × Fin n)) : ℝ :=
  ((planeGen a.1 a.2).transpose *
    screenComm (planeGen z.1.1 z.1.2) (planeGen z.2.1 z.2.2)).trace / 2

variable {t w L J n : ℕ} {a : Site t w} {X U : Finset (Site t w)}
    (H : TileHierarchy X a L J U)

private theorem scoreField_telescope (β : ℝ) (A A' : Matrix (Fin n) (Fin n) ℝ)
    (χ : Amb 2 → ℝ) (u v : ℝ) (q : Config (Site t w) n)
    (I : Idx (Site t w) n 1) :
    (∑ d ∈ Finset.range (J+1),
      scoreField β X A A' (H.tiles d) (H.profile χ u v d) q I) =
      (↑(if (I 0).1 ∈ U then
        screenBoxScore β X A (screenProfileAt (screenProfile χ u v) (I 0).1) q *
          rotField A' q (I 0).1 (I 0).2 else 0) : ℂ) := by
  classical
  let r := rotField A' q (I 0).1 (I 0).2
  have ht := congrArg (fun z : ℝ => ((z * r : ℝ) : ℂ))
    (H.score_telescope β A χ u v q (I 0).1)
  simpa only [Finset.sum_mul, ite_mul, zero_mul, Complex.ofReal_sum, scoreField, r] using ht

/-- Decomposition of the interior commutator score into plane products at every scale. -/
theorem comm_score_expansion (hn : 3 ≤ n) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (β : ℝ) (χ : Amb 2 → ℝ) (u v : ℝ) (q : Config (Site t w) n)
    (I : Idx (Site t w) n 1) :
    (∑ z ∈ (planes n ×ˢ planes n) ×ˢ Finset.range (J+1),
      (coefficient A z.1 : ℂ) *
        scoreField β X (planeGen z.1.1.1 z.1.1.2) (planeGen z.1.2.1 z.1.2.2)
          (H.tiles z.2) (H.profile χ u v z.2) q I) =
      (↑(if (I 0).1 ∈ U then ∑ b ∈ planes n,
        screenBoxScore β X (planeGen b.1 b.2)
          (screenProfileAt (screenProfile χ u v) (I 0).1) q *
          rotField (screenComm (planeGen A.1 A.2) (planeGen b.1 b.2))
            q (I 0).1 (I 0).2 else 0) : ℂ) := by
  classical
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum, scoreField_telescope H]
  by_cases hx : (I 0).1 ∈ U
  · simp only [ite_eq_left hx, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro b hb
    rw [comm_rotation hn hA hb, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by unfold coefficient; ring)
  · simp [hx]

end
end SigmaModel.ScreenCommOne
