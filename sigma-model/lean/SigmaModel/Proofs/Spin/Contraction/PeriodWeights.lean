module

public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Centered period weights for SpinCentredContraction

L3439: the centered square lifts realize the shortest displacement, and
periodization decreases the input distance.
-/

public section

namespace SigmaModel.SpinContraction

open ObsTorus

theorem abs_valMinAbs_intCast_le (m : ℕ) [NeZero m] (z : ℤ) :
    |((z : ZMod m).valMinAbs : ℝ)| ≤ |(z : ℝ)| := by
  let a := (z : ZMod m).valMinAbs
  have hcast : (a : ZMod m) = z := ZMod.coe_valMinAbs _
  have ha := ZMod.valMinAbs_mem_Ioc (z : ZMod m)
  have hdiv : (m : ℤ) ∣ z - a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_sub, hcast, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have habs : |a| ≤ |z| := by
    by_cases h : k = 0
    · simp [h] at hk
      have he : z = a := sub_eq_zero.mp hk
      rw [he]
    · by_cases hp : 0 < k
      · have hmk : (m : ℤ) ≤ m * k := by
          exact le_mul_of_one_le_right hm.le (by omega)
        have hz : z ≥ |a| := by
          have h₁ := ha.1
          have h₂ := ha.2
          change -(m : ℤ) < a * 2 at h₁
          change a * 2 ≤ (m : ℤ) at h₂
          change |a| ≤ z
          rw [abs_le]
          omega
        exact hz.trans (le_abs_self _)
      · have hmk : (m : ℤ) ≤ m * (-k) :=
          le_mul_of_one_le_right hm.le (by omega)
        have hz : |a| ≤ -z := by
          rw [abs_le]
          have h₁ := ha.1
          have h₂ := ha.2
          change -(m : ℤ) < a * 2 at h₁
          change a * 2 ≤ (m : ℤ) at h₂
          rw [mul_neg] at hmk
          omega
        exact hz.trans (neg_le_abs _)
  exact_mod_cast habs

/-- A centered lift of a square period has minimal Euclidean length. -/
theorem square_dist_eq_lift {m : ℕ} [NeZero m] (x y : Site m m) :
    (Periods.square m m).dist x y = euclNorm ((Periods.square m m).lift (y - x)) := by
  let T := Periods.square m m
  let v := T.lift (y - x)
  obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest T x y
  have hv : T.proj v = y - x := T.proj_lift _
  apply le_antisymm (ObsTorus.dist_le _ hv)
  rw [← he]
  have h (i : Fin 2) : |(v i : ℝ)| ≤ |(z i : ℝ)| := by
    have hZ : v = T.lift (T.proj z) := congrArg T.lift hz.symm
    rw [hZ]
    fin_cases i
    · exact abs_valMinAbs_intCast_le m (z 0)
    · exact abs_valMinAbs_intCast_le m (z 1)
  unfold euclNorm
  apply Real.sqrt_le_sqrt
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  rw [sq_abs, sq_abs] at h₀ h₁
  exact add_le_add h₀ h₁

end SigmaModel.SpinContraction
