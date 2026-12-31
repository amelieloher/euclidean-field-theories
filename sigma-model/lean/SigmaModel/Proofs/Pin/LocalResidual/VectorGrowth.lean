module

public import SigmaModel.Proofs.Tools.AngleGrowth.Iteration
public import SigmaModel.Defs.Lift.Gaussian

/-! Polynomial jets of the finite Gaussian vector inverse, L4463 and L4563. -/

public section

open scoped Matrix
namespace SigmaModel.Tools

open Bg LiftFlatScore

/-- At a fixed inverse order, uniformly polynomial input jets yield uniformly
polynomial jets of each entry of the vector inverse. -/
theorem liftInverseVector_growth (A C : ℝ) (D M r d a e J : ℕ)
    (hA : 1 ≤ A) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I]
        (s : ℝ) (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
        (f : (I → ℝ) → I → ℝ), 1 ≤ s → P.PosSemidef →
        (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ A * s ^ D →
        ‖m‖ ≤ A * s ^ M →
        (∀ i z, JetAt r (coordDeriv i W) z (A * s ^ a)) →
        (∀ j z, JetAt r (fun y => f y j) z (A * s ^ e * (1 + ‖z‖) ^ d)) →
        ∀ i j z, JetAt r (fun y => liftInverseVector P m W f J y i j) z
          (K * s ^ E * (1 + ‖z‖) ^ d) := by
  classical
  choose K E hK hiter using fun l : ℕ =>
    gaussianG1_contract_iterate_growth C A D M r d a 0 l hC
      (zero_le_one.trans hA)
  obtain ⟨G, hG, hangle⟩ := gaussianG1_growth C A D M r d hC (zero_le_one.trans hA)
  let t := M * d + D * (d + 1)
  let N := ∑ l ∈ Finset.range (J + 1), E l
  let B := ∑ l ∈ Finset.range (J + 1), G * K l * A ^ (l + 1)
  have hB : 0 < B := by
    apply Finset.sum_pos
    · intro l _
      have := hK l
      positivity [show 0 < A by linarith]
    · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨B, N + e + t, hB, ?_⟩
  intro I _ _ s P m W f hs hP hdiag hcard hm hw hf i j z
  have hbound (l : ℕ) (hl : l ∈ Finset.range (J + 1)) :
      JetAt r (fun y => gaussianG1 P m ((liftInverseVectorStep P m W)^[l] f) y i j)
        z (G * K l * A ^ (l + 1) * s ^ (N + e + t) * (1 + ‖z‖) ^ d) := by
    have h := hiter l s (A * s ^ e) A P m
      (fun y i => coordDeriv i W y) f hs (by positivity) (by positivity) hP hdiag hcard hm
      (fun i y => by simpa using hw i y) hf
    simp only [Nat.mul_zero, add_zero] at h
    have hh := hangle s (K l * (A * s ^ e) * A ^ l * s ^ E l) P m
      ((liftInverseVectorStep P m W)^[l] f) hs (by positivity [hK l]) hP hdiag hcard hm
      (by exact h) i j z
    have hEN : E l ≤ N := Finset.single_le_sum (fun l _ => Nat.zero_le (E l)) hl
    refine hh.mono ?_
    calc
      _ = G * K l * A ^ (l + 1) * s ^ (E l + e + t) * (1 + ‖z‖) ^ d := by
        simp only [pow_add, pow_succ, t]
        ring
      _ ≤ _ := by
        gcongr
        positivity [hK l]
  have hsum := JetAt.sum (Finset.range (J + 1)) hbound
  unfold liftInverseVector
  refine hsum.mono ?_
  dsimp [B]
  rw [Finset.sum_mul, Finset.sum_mul]

end SigmaModel.Tools
