module

public import SigmaModel.Proofs.Obs.Isometry.RootSymbol
public import SigmaModel.Proofs.Step.Symmetry.Square
import Mathlib.Tactic.Ring

/-!
# Quarter-turn and mirror covariance of the analytic positive roots (L946,
L996–L1006, L6699–L6704).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift
open scoped Matrix

noncomputable section

def swapMomentum (p : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => p (1 - i)
def turnMomentum (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![-p 1, p 0]

theorem wave_swap (p : Fin 2 → ℝ) (z : Lattice) :
    latticeWave (realMomentum (swapMomentum p)) (swapAxes z) =
      latticeWave (realMomentum p) z := by
  unfold latticeWave realMomentum swapMomentum
  simp [Fin.sum_univ_two, swapAxes, add_comm]

theorem wave_turn (p : Fin 2 → ℝ) (z : Lattice) :
    latticeWave (realMomentum (turnMomentum p)) (quarterTurn z) =
      latticeWave (realMomentum p) z := by
  unfold latticeWave realMomentum turnMomentum
  simp [Fin.sum_univ_two, quarterTurn, add_comm]

theorem edgeSymbol_swap (β : EdgeCoef) (p : Fin 2 → ℝ) (i j : Fin 2) :
    edgeSymbol β.swap (realMomentum p) i j =
      edgeSymbol β (realMomentum (swapMomentum p)) (1 - i) (1 - j) := by
  simp only [edgeSymbol, Matrix.of_apply, waveSymbol, EdgeCoef.swap]
  rw [← swapEquiv.tsum_eq (fun z =>
    (β z (1 - i) (1 - j) : ℂ) * latticeWave (realMomentum (swapMomentum p)) z)]
  apply tsum_congr
  intro z
  change (β (swapAxes z) (1 - i) (1 - j) : ℂ) * latticeWave (realMomentum p) z =
    (β (swapAxes z) (1 - i) (1 - j) : ℂ) *
      latticeWave (realMomentum (swapMomentum p)) (swapAxes z)
  rw [wave_swap]

def turnFactor (p : Fin 2 → ℝ) (i j : Fin 2) : ℂ :=
  (turnSign i * turnSign j : ℝ) *
    latticeWave (realMomentum (turnMomentum p)) (shift i - shift j)

theorem edgeSymbol_rotate (β : EdgeCoef) (p : Fin 2 → ℝ) (i j : Fin 2) :
    edgeSymbol (rotate β) (realMomentum p) i j =
      turnFactor p i j * edgeSymbol β (realMomentum (turnMomentum p)) (1 - i) (1 - j) := by
  let E := StepSymmetry.quarterEquiv.trans (Equiv.addRight (shift j - shift i))
  simp only [edgeSymbol, Matrix.of_apply, waveSymbol, rotate, Complex.ofReal_mul]
  rw [← E.tsum_eq (fun z => (β z (1 - i) (1 - j) : ℂ) *
    latticeWave (realMomentum (turnMomentum p)) z), ← tsum_mul_left]
  apply tsum_congr
  intro z
  change (turnSign i : ℂ) * (turnSign j : ℂ) *
      (β (quarterTurn z + shift j - shift i) (1 - i) (1 - j) : ℂ) *
      latticeWave (realMomentum p) z =
    turnFactor p i j *
      ((β (quarterTurn z + (shift j - shift i)) (1 - i) (1 - j) : ℂ) *
        latticeWave (realMomentum (turnMomentum p)) (quarterTurn z + (shift j - shift i)))
  rw [turnFactor, Complex.ofReal_mul,
    show quarterTurn z + shift j - shift i = quarterTurn z + (shift j - shift i) by abel,
    ← wave_turn p z]
  have h := wave_add (realMomentum (turnMomentum p)) (shift i - shift j)
    (quarterTurn z + (shift j - shift i))
  rw [show shift i - shift j + (quarterTurn z + (shift j - shift i)) =
    quarterTurn z by abel] at h
  rw [h]
  ring

private theorem turnFactor_diag (p : Fin 2 → ℝ) (i : Fin 2) : turnFactor p i i = 1 := by
  unfold turnFactor
  rw [sub_self, wave_at_zero, mul_one]
  fin_cases i <;> norm_num [turnSign]

private theorem turnFactor_product (p : Fin 2 → ℝ) : turnFactor p 0 1 * turnFactor p 1 0 = 1 := by
  unfold turnFactor
  have h := wave_add (realMomentum (turnMomentum p)) (shift 0 - shift 1) (shift 1 - shift 0)
  rw [show shift 0 - shift 1 + (shift 1 - shift 0) = 0 by abel, wave_at_zero] at h
  have he : (turnSign 0 : ℝ) = 1 := rfl
  have he' : (turnSign 1 : ℝ) = -1 := rfl
  rw [he, he']
  push_cast
  calc
    _ = latticeWave (realMomentum (turnMomentum p)) (shift 0 - shift 1) *
        latticeWave (realMomentum (turnMomentum p)) (shift 1 - shift 0) := by ring
    _ = 1 := h.symm

/-- The explicit two-by-two root formula commutes with swapping both indices,
and multiplying entries by reciprocal phase factors. -/
theorem sqrt_flip {A B : EdgeMatrix} (k : Fin 2 → Fin 2 → ℂ)
    (hd : ∀ i, k i i = 1) (hk : k 0 1 * k 1 0 = 1)
    (h : ∀ i j, A i j = k i j * B (1 - i) (1 - j)) (i j : Fin 2) :
    sqrtMatrixTwo A i j = k i j * sqrtMatrixTwo B (1 - i) (1 - j) := by
  have h₀ : (1 : Fin 2) - 0 = 1 := by decide
  have h₁ : (1 : Fin 2) - 1 = 0 := by decide
  have htrace : A.trace = B.trace := by
    simp only [Matrix.trace_fin_two, h, hd, one_mul, h₀, h₁, add_comm]
  have hdet : A.det = B.det := by
    simp only [Matrix.det_fin_two, h, hd, one_mul, h₀, h₁]
    rw [show k 0 1 * B 1 0 * (k 1 0 * B 0 1) =
      (k 0 1 * k 1 0) * (B 1 0 * B 0 1) by ring, hk, one_mul]
    ring
  simp only [sqrtMatrixTwo, htrace, hdet, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h]
  by_cases hij : i = j
  · subst j
    simp [hd]
  · have hn : 1 - i ≠ 1 - j := by
      intro he
      have he' := congrArg (fun t : Fin 2 => 1 - t) he
      exact hij (by simpa using he')
    simp only [Matrix.one_apply, hij, hn, ite_false, mul_zero, add_zero]
    ring

theorem root_symbol_realization {β : EdgeCoef} {a B γ : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hγ : 0 < γ) (hβ : β.DistLe 0 a B)
    (hs : ∀ z i j, β (-z) j i = β z i j)
    (hpos : ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β (realMomentum p)) γ) :
    ∀ p : Fin 2 → ℝ, edgeSymbol (positiveRoot β) (realMomentum p) =
      sqrtMatrixTwo (edgeSymbol β (realMomentum p)) := by
  obtain ⟨r, M, hr, _, hM, hroot⟩ := StripSquareRoot.proof (a / 2) B γ (half_pos ha) hB hγ
  have hA : IsPositiveStripTwo (a / 2) B γ (edgeSymbol β) :=
    ⟨edgeSymbol_strip ha hβ, fun p => ⟨edgeSymbol_hermitian hs p, hpos p⟩⟩
  exact edgeSymbol_realization hr hM.le (fun i j => ((hroot _ hA).2.1 i j).1)
    (root_reality hA hγ (edgeSymbol_reality β))

theorem edgeSymbol_unique {β γ : EdgeCoef} {a b B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : β.DistLe 0 a B) (hγ : γ.DistLe 0 b C)
    (h : ∀ p : Fin 2 → ℝ, edgeSymbol β (realMomentum p) = edgeSymbol γ (realMomentum p)) :
    β = γ := calc
  β = matrixCoefficient (edgeSymbol β) := (edgeSymbol_coeff ha hβ).symm
  _ = matrixCoefficient (edgeSymbol γ) := by
    funext z i j
    change (planeCoeff (fun p => edgeSymbol β (realMomentum p) i j) z).re = _
    rw [show (fun p => edgeSymbol β (realMomentum p) i j) =
      (fun p => edgeSymbol γ (realMomentum p) i j) from
      funext fun p => congrFun (congrFun (h p) i) j]
    rfl
  _ = γ := edgeSymbol_coeff hb hγ

theorem positiveRoot_turn {β : EdgeCoef} {a B γ b C : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hb : 0 < b)
    (hβ : β.DistLe 0 a B) (hR : (positiveRoot β).DistLe 0 b C)
    (hs : ∀ z i j, β (-z) j i = β z i j)
    (hpos : ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β (realMomentum p)) γ)
    (ht : β.IsTurnInvariant) : (positiveRoot β).IsTurnInvariant := by
  rw [← fixed_iff_turn] at ht ⊢
  have hr : EdgeCoef.DistLe (rotate (positiveRoot β)) 0 b (4 * Real.exp (b * 2) * C) := by
    simpa only [show rotate (0 : EdgeCoef) = 0 from by funext z i j; simp [rotate]]
      using dist_rotate hb.le hR
  apply edgeSymbol_unique hb hb hr hR
  intro p
  ext i j
  rw [edgeSymbol_rotate, root_symbol_realization ha hB hγ hβ hs hpos,
    root_symbol_realization ha hB hγ hβ hs hpos]
  symm
  apply sqrt_flip (turnFactor p) (turnFactor_diag p) (turnFactor_product p)
  intro u v
  rw [← edgeSymbol_rotate, ht]

theorem positiveRoot_swap {β β' : EdgeCoef} {a B γ b C : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hb : 0 < b)
    (hβ : β.DistLe 0 a B) (hβ' : β'.DistLe 0 a B)
    (hR : (positiveRoot β).DistLe 0 b C) (hR' : (positiveRoot β').DistLe 0 b C)
    (hs : ∀ z i j, β (-z) j i = β z i j)
    (hs' : ∀ z i j, β' (-z) j i = β' z i j)
    (hpos : ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β (realMomentum p)) γ)
    (hpos' : ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β' (realMomentum p)) γ)
    (hh : β' = β.swap) : positiveRoot β' = (positiveRoot β).swap := by
  have hr : ((positiveRoot β).swap).DistLe 0 b C := by
    simpa only [show EdgeCoef.swap 0 = 0 from rfl] using dist_swap hR
  apply edgeSymbol_unique hb hb hR' hr
  intro p
  ext i j
  rw [root_symbol_realization ha hB hγ hβ' hs' hpos',
    edgeSymbol_swap, root_symbol_realization ha hB hγ hβ hs hpos]
  have he := sqrt_flip (A := edgeSymbol β' (realMomentum p))
    (B := edgeSymbol β (realMomentum (swapMomentum p))) (fun _ _ => 1)
    (fun _ => rfl) (by norm_num) (fun i j => by rw [hh, edgeSymbol_swap, one_mul]) i j
  simpa only [one_mul] using he

end

end SigmaModel.ObsIsometry
