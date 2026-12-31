module

public import SigmaModel.Proofs.Tools.AngleGrowth.Iteration
public import SigmaModel.Defs.Lift.Gaussian

/-!
# Uniform growth of the finite scalar series
L3939–L3946 and L3965–L3981 (LiftInverseScalarError).
-/

public section

namespace SigmaModel.LiftInverseError

open Bg LiftFlatScore Tools Finset

/-- The finite sum of angle integrals retains polynomial growth, uniformly in dimension. -/
theorem scalar_series_growth (C B : ℝ) (D d a r J : ℕ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I]
        (s F η : ℝ) (P : Matrix I I ℝ) (m : I → ℝ) (W f : (I → ℝ) → ℝ),
        1 ≤ s → 0 ≤ F → 0 ≤ η → η ≤ 1 → P.PosSemidef →
        (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ B * s ^ D → ‖m‖ ≤ B * s ^ 45 →
        (∀ i z, JetAt r (coordDeriv i W) z (η * s ^ d)) →
        (∀ z, JetAt r f z (F * (1 + ‖z‖) ^ a)) →
        ∀ i z, JetAt r (fun y => liftInverseScalar P m W f J y i) z
          (K * F * s ^ e * (1 + ‖z‖) ^ a) := by
  obtain ⟨G, hG, hg⟩ := gaussianG0_growth C B D 45 r a hC hB
  let t := 45 * a + D * (a + 1)
  have hterm (k : ℕ) := gaussianG0_contract_iterate_growth C B D 45 r a d 0 k hC hB
  choose K e hK hk using hterm
  let L := ∑ k ∈ range (J + 1), G * K k
  let n := (range (J + 1)).sup e + t
  have hL : 0 < L := by
    dsimp [L]
    exact sum_pos (fun k _ => mul_pos hG (hK k)) (by simp)
  refine ⟨L, n, hL, ?_⟩
  intro I _ _ s F η P m W f hs hF hη hη1 hP hd hc hm hw hf i z
  have hi (k : ℕ) (hkj : k ∈ range (J + 1)) :
      JetAt r (fun y => gaussianG0 P m ((spinInverseStep P m W)^[k] f) y i) z
        (G * K k * F * s ^ n * (1 + ‖z‖) ^ a) := by
    have hprev := hk k s F η P m (fun y i => coordDeriv i W y) f
      hs hF hη hP hd hc hm (by simpa using hw) hf
    have hj (y : I → ℝ) : JetAt r ((spinInverseStep P m W)^[k] f) y
        (K k * F * η ^ k * s ^ e k * (1 + ‖y‖) ^ a) := by
      change ∀ y, JetAt r ((spinInverseStep P m W)^[k] f) y
        (K k * F * η ^ k * s ^ e k * (1 + ‖y‖) ^ (a + k * 0)) at hprev
      simpa only [Nat.mul_zero, Nat.add_zero] using hprev y
    have hKk := hK k
    have hx := hg s (K k * F * η ^ k * s ^ e k) P m _ hs (by positivity)
      hP hd hc hm hj i z
    refine hx.mono ?_
    calc
      _ = G * K k * F * η ^ k * s ^ (e k + t) * (1 + ‖z‖) ^ a := by
        dsimp [t]
        rw [pow_add]
        ring
      _ ≤ G * K k * F * 1 * s ^ n * (1 + ‖z‖) ^ a := by
        have hn : e k + t ≤ n := Nat.add_le_add_right (le_sup hkj) _
        have hηk : η ^ k ≤ 1 := pow_le_one₀ hη hη1
        gcongr
      _ = _ := by ring
  have hsum := JetAt.sum (range (J + 1)) hi
  refine hsum.mono ?_
  dsimp [L]
  simp only [sum_mul]
  rfl

end SigmaModel.LiftInverseError
