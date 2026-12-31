module

public import SigmaModel.Proofs.Mass.LocalCost.Tile
public import SigmaModel.Proofs.Mass.Sides.Transfer

/-! # Transfer of the local trace bound, MassLocalCost at L6269. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassLocalCost

open CostTuples

/-- Transfer a trace-ratio moment from a comparison period by reading the
conditional law on a square enlarged by one site on all sides. -/
theorem transfer_ratio {n R P v : ℕ} [NeZero R] [NeZero P]
    (hn : 2 ≤ n) (hv : 0 < v) {β D p K : ℝ}
    (hβ : 0 < β) (hlo : (R : ℝ) / Real.sqrt 2 ≤ P)
    (hp : 1 ≤ p) (hfit : 4 * (v + 2) ≤ R)
    (hsides : ∀ (a : Site 0 0) (s : ℕ), 4 * s ≤ R →
      ∀ (F : Config (square a s) n → ℝ), Measurable F → ∀ p : ℝ, 1 ≤ p →
      eLpNorm (massRead Subtype.val F : Config (Site R R) n → ℝ)
          (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal D * eLpNorm (massRead Subtype.val F : Config (Site P P) n → ℝ)
          (ENNReal.ofReal (4 * p)) (torusLaw β P P n))
    (hbound : ∀ o : Site P P,
      eLpNorm (FormCalc.traceRatio (n := n) β v o v) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n) ≤ ENNReal.ofReal K) (o : Site R R) :
    eLpNorm (FormCalc.traceRatio (n := n) β v o v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal D * ENNReal.ofReal K := by
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hrel : (R : ℝ) ≤ 2 * P := by
    have hh := (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mp hlo
    linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg P)]
  have hrel' : R ≤ 2 * P := by exact_mod_cast hrel
  have hfitP : v + 2 ≤ P := by omega
  let a : Site 0 0 := ((show ℤ from (o.1.val : ℤ) - 1),
    (show ℤ from (o.2.val : ℤ) - 1))
  have ha : squareCorner (toTorus R a) 1 1 = o := by
    apply Prod.ext <;> simp [a, squareCorner, toTorus, coordInt, Int.cast_sub]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  obtain ⟨F, hF, he⟩ := common_trace_test hn hv hβ hv' a
  have heR : (massRead Subtype.val F : Config (Site R R) n → ℝ) =
      FormCalc.traceRatio β v o v := by
    funext q
    rw [he R (by omega) q, ha]
  have heP : (massRead Subtype.val F : Config (Site P P) n → ℝ) =
      FormCalc.traceRatio β v (squareCorner (toTorus P a) 1 1) v := by
    funext q
    exact he P hfitP q
  have h := hsides a (v + 2) hfit F hF p hp
  rw [heR, heP] at h
  exact h.trans (by gcongr; exact hbound _)

end SigmaModel.MassLocalCost
