module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact exchange parameter after deleting block vertices

GPPS Remark 4.5, p. 42, considers a block of size `m` with the exchange
of a larger `N`-vertex block. Reparametrizing by the effective quadratic
coefficient gives literal equality of the exchanges at positive sizes.
-/

namespace Phi44.Proofs.GPPSSupport

open GPPS

@[expose] public noncomputable def restrictedMass (g lam : ℝ) (N m : ℕ) : ℝ :=
  (3 * g) ^ (1 / 2 : ℝ) * Real.sqrt m * (1 - (m : ℝ) * blockExchange g lam N) - 8

public theorem exchange_restrictedMass {g : ℝ} (hg : 0 < g) (lam : ℝ) (N m : ℕ) (hm : 0 < m) :
    blockExchange g (restrictedMass g lam N m) m = blockExchange g lam N := by
  have hc : (3 * g) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm').ne'
  unfold restrictedMass
  unfold blockExchange at *
  field_simp [hc, hs, hm'.ne']
  ring

/-- Deleting at most `C √N` vertices keeps the effective mass in a
compact interval whose endpoints depend on the original mass and `C`. -/
public theorem abs_restrictedMass_add_eight_le {g : ℝ} (hg : 0 < g) (lam C : ℝ)
    {N m : ℕ} (hmN : m ≤ N) (hN : 0 < N)
    (hdelete : (N : ℝ) - m ≤ C * Real.sqrt N) :
    |restrictedMass g lam N m + 8| ≤
      (3 * g) ^ (1 / 2 : ℝ) * C + |8 + lam| := by
  let c := (3 * g) ^ (1 / 2 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hsc : Real.sqrt m ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hmN)
  have hmn : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have h₁ : 0 ≤ (N : ℝ) - m := sub_nonneg.mpr hmn
  have h₂ : (Real.sqrt m / Real.sqrt N) ≤ 1 :=
    (div_le_iff₀ hs).mpr (by simpa only [one_mul] using hsc)
  have h₃ : (m : ℝ) / N ≤ 1 :=
    (div_le_iff₀ hn).mpr (by simpa only [one_mul] using hmn)
  have h₄ : ((N : ℝ) - m) / Real.sqrt N ≤ C := (div_le_iff₀ hs).mpr hdelete
  have he : restrictedMass g lam N m + 8 =
      c * (((N : ℝ) - m) / Real.sqrt N) * (Real.sqrt m / Real.sqrt N) +
        (8 + lam) * ((m : ℝ) / N) * (Real.sqrt m / Real.sqrt N) := by
    change c * Real.sqrt m * (1 - (m : ℝ) * blockExchange g lam N) - 8 + 8 = _
    rw [sub_add_cancel]
    unfold blockExchange
    change c * Real.sqrt m * (1 - (m : ℝ) * ((1 - (8 + lam) / (c * Real.sqrt N)) / N)) = _
    field_simp [hc.ne', hn.ne', hs.ne']
    calc
      _ = Real.sqrt m * (c * Real.sqrt (N : ℝ) ^ 2 * ((N : ℝ) - m) +
          (m : ℝ) * (8 + lam) * Real.sqrt N) := by ring
      _ = _ := by rw [Real.sq_sqrt hn.le]
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ c * (((N : ℝ) - m) / Real.sqrt N) *
    (Real.sqrt m / Real.sqrt N))]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / N),
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt m / Real.sqrt N)]
  apply add_le_add
  · calc
      _ ≤ c * (((N : ℝ) - m) / Real.sqrt N) * 1 := by gcongr
      _ ≤ c * C := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h₄ hc.le
  · calc
      _ ≤ |8 + lam| * ((m : ℝ) / N) * 1 := by gcongr
      _ ≤ |8 + lam| := by
        rw [mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) h₃

end Phi44.Proofs.GPPSSupport
