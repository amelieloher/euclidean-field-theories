module

public import SigmaModel.Proofs.Step.WindowRetained.EnergyPath

/-! Polynomial derivative estimates for the unmarked Gaussian mean without a local
small-chord hypothesis, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [Fintype J] {n : ℕ}

/-- Both tangent projections and the two constant matrix contractions in the mean
have an explicit polynomial derivative bound. -/
theorem tangentMean_path_jet (a : E) (D : Matrix J I ℝ) (C : Matrix I I ℝ)
    (T : E → I → Sph n) (F : E → J → Amb n) (K R N : ℝ)
    (hK : 0 ≤ K) (_hR : 0 ≤ R) (hN : 0 ≤ N)
    (hD : ∀ j i, |D j i| ≤ K) (hC : ∀ i j, |C i j| ≤ K)
    (hT : ∀ i, LiftFlatScore.JetAt 8 (fun t => (T t i : Amb n)) a R)
    (hF : ∀ j, LiftFlatScore.JetAt 8 (fun t => F t j) a N) (x : I) :
    LiftFlatScore.JetAt 8 (fun t => tangentMean D C (T t) (F t) x) a
      (Fintype.card I * Fintype.card J * K ^ 2 * N * (1 + 2 ^ 16 * R ^ 2) ^ 2) := by
  let B := Fintype.card J * K * N
  let U := 1 + 2 ^ 16 * R ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hs (y : I) : LiftFlatScore.JetAt 8 (fun t => ∑ r, D r y • F t r) a B :=
    weighted_path_sum a _ _ K N hK hN (fun j => hD j y) hF
  have ht (y : I) : LiftFlatScore.JetAt 8
      (fun t => tang (T t y : Amb n) (∑ r, D r y • F t r)) a (U * B) := by
    apply (tangent_jet (hT y) (hs y)).mono
    dsimp [U]
    ring_nf
    rfl
  have hp := weighted_path_sum a _ _ K (U * B) hK (mul_nonneg hU hB) (hC x) ht
  have hh := (tangent_jet (hT x) hp).smul (-1)
  unfold tangentMean
  have he : (fun t => -tang (T t x : Amb n)
      (∑ y, C x y • tang (T t y : Amb n) (∑ r, D r y • F t r))) =
      fun t => (-1 : ℝ) • tang (T t x : Amb n)
        (∑ y, C x y • tang (T t y : Amb n) (∑ r, D r y • F t r)) := by
    funext t
    simp
  rw [he]
  apply hh.mono
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul]
  dsimp [B,U]
  ring_nf
  rfl

end SigmaModel.WindowRetained
