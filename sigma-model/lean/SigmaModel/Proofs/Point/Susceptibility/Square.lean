module

public import SigmaModel.Defs.Spins
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A square of lattice sites inside a graph ball, for the lower bound of L7850. -/

public section

namespace SigmaModel.PointSusceptibilityTools

/-- The mass of a nonnegative function bounded below on a ball of radius no larger
than the period. The period zero represents the plane. -/
theorem ball_mass_lower {R : ℕ} {r b : ℝ} (hr : 0 < r) (hR : R = 0 ∨ r ≤ R)
    (hb : 0 ≤ b) {f : Site R R → ℝ} (hs : Summable f) (hf : ∀ y, 0 ≤ f y)
    (hl : ∀ y : Site R R, (siteDist 0 y : ℝ) ≤ r → b ≤ f y) :
    r ^ 2 / 4 * b ≤ ∑' y, f y := by
  classical
  let m := ⌈r / 2⌉₊
  let e : Fin m × Fin m → Site R R := fun p => ((p.1.val : ZMod R), (p.2.val : ZMod R))
  have hi (i : Fin m) : (i.val : ℝ) < r / 2 := (Nat.lt_ceil).mp i.isLt
  have hrep (i : Fin m) : (i.val : ZMod R).valMinAbs = (i.val : ℤ) := by
    rcases hR with rfl | hR
    · rfl
    · apply ZMod.valMinAbs_natCast_of_le_half
      have h : 2 * i.val < R := by
        exact_mod_cast (show 2 * (i.val : ℝ) < R by linarith [hi i])
      omega
  have hinj : Function.Injective e := by
    intro x y h
    apply Prod.ext
    · apply Fin.ext
      have he := congrArg (fun z : Site R R => z.1.valMinAbs) h
      change (x.1.val : ZMod R).valMinAbs = (y.1.val : ZMod R).valMinAbs at he
      simpa only [hrep, Int.natCast_inj] using he
    · apply Fin.ext
      have he := congrArg (fun z : Site R R => z.2.valMinAbs) h
      change (x.2.val : ZMod R).valMinAbs = (y.2.val : ZMod R).valMinAbs at he
      simpa only [hrep, Int.natCast_inj] using he
  have hdist (p : Fin m × Fin m) : (siteDist 0 (e p) : ℝ) ≤ r := by
    simp only [siteDist, e, Prod.fst_zero, Prod.snd_zero, zero_sub,
      ZMod.natAbs_valMinAbs_neg, hrep, Int.natAbs_natCast, Nat.cast_add]
    linarith [hi p.1, hi p.2]
  have hm : r / 2 ≤ (m : ℝ) := Nat.le_ceil _
  calc
    r ^ 2 / 4 * b ≤ (m : ℝ) ^ 2 * b := by
      apply mul_le_mul_of_nonneg_right _ hb
      nlinarith [sq_nonneg ((m : ℝ) - r / 2)]
    _ = ∑ _ : Fin m × Fin m, b := by
      simp [pow_two, Fintype.card_prod]
    _ ≤ ∑ p : Fin m × Fin m, f (e p) := Finset.sum_le_sum fun p _ => hl _ (hdist p)
    _ = ∑ y ∈ Finset.univ.image e, f y := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    _ ≤ ∑' y, f y := hs.sum_le_tsum _ fun y _ => hf y

end SigmaModel.PointSusceptibilityTools
