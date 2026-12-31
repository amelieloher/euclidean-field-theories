module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepA.Schedule

/-!
# The reference stiffness denominator in the infrared band

At fixed mass the leading term of the stiffness derivative is
independent of the stiffness. The infrared finite-size estimate keeps
both its error and the difference across the fitting interval of order
mass squared (paper lines 2062–2066).
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t c C : ℝ}

/-- The reference denominator is uniformly positive for small output
mass, and its change across the trial interval is of order mass squared. -/
public theorem stepA_referenceBand (hc : 0 < c) (hC : 0 < C) (ht : 0 < t)
    (ht' : t ≤ 1 / 8) (hsize : 1 ≤ t * (N : ℝ)^2) (hτ : tau b m ∈ Set.Icc (0 : ℝ) 2)
    (hsmall : C * (1 + 24 / c^4) * t^2 ≤ 1 / 2)
    (hRef : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      |secondMoment (refInvDerivNu b m N u t) + 2 * ((1 + t * tau b m)⁻¹)^2| ≤
        C * (t^2 + Real.exp (-c * N)))
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
    1 / 2 ≤ -secondMoment (refInvDerivNu b m N ν t) ∧
    ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      |secondMoment (refInvDerivNu b m N u t) - secondMoment (refInvDerivNu b m N ν t)| ≤
        2 * C * (1 + 24 / c^4) * t^2 := by
  let d := 2 * ((1 + t * tau b m)⁻¹)^2
  let E := C * (1 + 24 / c^4) * t^2
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hf := stepA_finiteSize_le hc hn hsize
  have hb (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
      |secondMoment (refInvDerivNu b m N u t) + d| ≤ E := by
    refine (hRef u hu).trans ?_
    unfold E
    calc
      _ ≤ C * (t^2 + (24 / c^4) * t^2) := mul_le_mul_of_nonneg_left (add_le_add_right hf _) hC.le
      _ = _ := by ring
  have hd0 : 0 < 1 + t * tau b m := by linarith only [mul_nonneg ht.le hτ.1]
  have hd1 : 1 + t * tau b m ≤ 5 / 4 := by
    nlinarith only [mul_le_mul ht' hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hd2 : (4 / 5 : ℝ) ≤ (1 + t * tau b m)⁻¹ := by
    calc
      (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ hd0 hd1
  have hd : 1 ≤ d := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hd2 2
    dsimp [d]
    linarith only [hh]
  constructor
  · have hh := (abs_le.mp (hb ν hν)).2
    change E ≤ 1 / 2 at hsmall
    linarith only [hh, hd, hsmall]
  · intro u hu
    have he : secondMoment (refInvDerivNu b m N u t) - secondMoment (refInvDerivNu b m N ν t) =
        (secondMoment (refInvDerivNu b m N u t) + d) - (secondMoment (refInvDerivNu b m N ν t) + d) := by ring
    rw [he]
    exact ((abs_sub _ _).trans (add_le_add (hb u hu) (hb ν hν))).trans_eq (by dsimp only [E]; ring)

end Phi44.Proofs
