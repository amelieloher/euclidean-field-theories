module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Proofs.S7b.Ord5.Polynomials
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Jets of a mode increment

The second and fourth jets of the even increment are the differences
of the jets at the mode and at zero. The third jet of the odd increment
is the third derivative at the mode (paper lines 1437–1441).
-/

open Filter
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

private theorem ordFive_linear_jet_zero (L : TorusField N →L[ℝ] ℝ) {k : ℕ} (hk : 2 ≤ k)
    (x : TorusField N) : iteratedFDeriv ℝ k L x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + j = (j + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, ContinuousLinearMap.fderiv, iteratedFDeriv_succ_const, Pi.zero_apply]
  exact LinearIsometryEquiv.map_zero _

private theorem ordFive_reflected_jet (hH : ContDiff ℝ ∞ H) (φ : TorusField N) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => H (φ - z)) 0 = (-1 : ℝ) ^ k • iteratedFDeriv ℝ k H φ := by
  let G := fun z : TorusField N => H (φ + z)
  have he : (fun z => H (φ - z)) = fun z => G ((-1 : ℝ) • z) :=
    funext fun z => by simp only [G, neg_one_smul, sub_eq_add_neg]
  have hG : ContDiff ℝ k G := (hH.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  rw [he, iteratedFDeriv_comp_const_smul (-1 : ℝ) hG]
  simp only [smul_zero, G, iteratedFDeriv_comp_add_left, add_zero]

/-- At every order at least two the odd Taylor jets are the odd part
of the shifted tensor. -/
public theorem ordFive_odd_jet (hH : ContDiff ℝ ∞ H) (φ : TorusField N) {k : ℕ} (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k (oddIncrement H φ) 0 =
      ((1 - (-1 : ℝ) ^ k) / 2) • iteratedFDeriv ℝ k H φ := by
  let P := fun z : TorusField N => H (φ + z)
  let M := fun z : TorusField N => H (φ - z)
  have hP : ContDiff ℝ k P := (hH.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have hM : ContDiff ℝ k M := (hH.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hL : ContDiff ℝ k (fderiv ℝ H φ) := ContinuousLinearMap.contDiff _
  have he : oddIncrement H φ =
      fun z => (1 / 2 : ℝ) • (P z - M z) - fderiv ℝ H φ z := by
    funext z
    unfold oddIncrement P M
    rw [smul_eq_mul]
    ring
  rw [he, fun_iteratedFDeriv_sub_apply ((hP.sub hM).const_smul _).contDiffAt hL.contDiffAt,
    iteratedFDeriv_const_smul_apply' (hP.sub hM).contDiffAt,
    fun_iteratedFDeriv_sub_apply hP.contDiffAt hM.contDiffAt,
    ordFive_linear_jet_zero _ hk, sub_zero]
  dsimp only [P, M]
  rw [ordFive_reflected_jet hH, iteratedFDeriv_comp_add_left, add_zero]
  calc
    _ = (1 / 2 : ℝ) • ((1 - (-1 : ℝ) ^ k) • iteratedFDeriv ℝ k H φ) := by
      rw [sub_smul, one_smul]
    _ = _ := by rw [smul_smul]; congr 1; ring

/-- At every positive order the even Taylor jets are the even part
of the shifted tensor minus the base tensor. -/
public theorem ordFive_even_jet (hH : ContDiff ℝ ∞ H) (φ : TorusField N) {k : ℕ} (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (evenIncrement H φ) 0 =
      ((1 + (-1 : ℝ) ^ k) / 2) • iteratedFDeriv ℝ k H φ - iteratedFDeriv ℝ k H 0 := by
  let P := fun z : TorusField N => H (φ + z)
  let M := fun z : TorusField N => H (φ - z)
  have hP : ContDiff ℝ k P := (hH.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have hM : ContDiff ℝ k M := (hH.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have h₀ : ContDiff ℝ k H := hH.of_le (by simp)
  have hs : ContDiff ℝ k (fun z => (1 / 2 : ℝ) • (P z + M z)) := (hP.add hM).const_smul _
  have he : evenIncrement H φ =
      fun z => ((1 / 2 : ℝ) • (P z + M z) - H z) + (H 0 - H φ) := by
    funext z
    unfold evenIncrement P M
    rw [smul_eq_mul]
    ring
  rw [he, fun_iteratedFDeriv_add_apply (hs.sub h₀).contDiffAt contDiffAt_const,
    fun_iteratedFDeriv_sub_apply hs.contDiffAt h₀.contDiffAt,
    iteratedFDeriv_const_smul_apply' (hP.add hM).contDiffAt,
    fun_iteratedFDeriv_add_apply hP.contDiffAt hM.contDiffAt]
  have hconst : iteratedFDeriv ℝ k (fun _ : TorusField N => H 0 - H φ) 0 = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 j, iteratedFDeriv_succ_const]
    rfl
  rw [hconst, add_zero]
  dsimp only [P, M]
  rw [ordFive_reflected_jet hH, iteratedFDeriv_comp_add_left, add_zero]
  congr 1
  calc
    _ = (1 / 2 : ℝ) • ((1 + (-1 : ℝ) ^ k) • iteratedFDeriv ℝ k H φ) := by rw [add_smul, one_smul]
    _ = _ := by rw [smul_smul]; congr 1; ring

/-- At odd orders the base jet of the even energy vanishes. -/
public theorem ordFive_base_odd (hH : ContDiff ℝ ∞ H) (hEven : ∀ z, H (-z) = H z)
    {k : ℕ} (hk : Odd k) : iteratedFDeriv ℝ k H 0 = 0 := by
  have he : (fun z => H ((-1 : ℝ) • z)) = H := by
    funext z
    simpa only [neg_one_smul] using hEven z
  have h := congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) (hH.of_le (by simp) : ContDiff ℝ k H)) 0
  rw [he, smul_zero, hk.neg_one_pow, neg_one_smul] at h
  ext v
  have hv := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin k => TorusField N) ℝ => A v) h
  simp only [neg_apply] at hv
  change _ = (0 : ℝ)
  linarith

end Phi44.Proofs
