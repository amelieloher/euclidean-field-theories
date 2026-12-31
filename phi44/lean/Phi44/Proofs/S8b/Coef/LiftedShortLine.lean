module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lifting the conditioned covariance

The covariance of one conditional link is invariant under simultaneous
translations by whole blocks. Consequently its torus periodization can be
read at arbitrary representatives of either endpoint (paper line 2164).
-/

open Finset MeasureTheory Real

namespace Phi44.Proofs

/-- The conditioned covariance is invariant under simultaneous translation
by a block shift. -/
public theorem coef_refGammaZ4_shift (b : ℕ) [NeZero b] (m : ℕ)
    (ν t : ℝ) (x y v : Site) :
    refGammaZ4 b m ν t (x + (b : ℤ) • v) (y + (b : ℤ) • v) =
      refGammaZ4 b m ν t x y := by
  unfold refGammaZ4
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  congr 1
  let n : ℤ := ∑ j : Fin 4, ((k j : ℕ) - (k' j : ℕ) : ℤ) * v j
  have he :
      ∑ j, (aliasMomentum b q k j * (((x + (b : ℤ) • v) j : ℤ) : ℝ) -
        aliasMomentum b q k' j * (((y + (b : ℤ) • v) j : ℤ) : ℝ)) =
      (∑ j, (aliasMomentum b q k j * (x j : ℝ) -
        aliasMomentum b q k' j * (y j : ℝ))) + (n : ℝ) * (2 * Real.pi) := by
    dsimp only [n]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    simp only [aliasMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    field_simp [hb]
    ring
  rw [he, Real.cos_add_int_mul_two_pi]

private theorem coef_exists_reduced_shift (N : ℕ) [NeZero N] (x : Site) :
    ∃ v : Site, x = torusLift (coef_reduce N x) + (N : ℤ) • v := by
  let r := coef_reduce N x
  have h (i : Fin 4) : (N : ℤ) ∣ x i - torusLift r i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    change r i - (torusLift r i : ZMod N) = 0
    simp [torusLift]
  choose v hv using h
  refine ⟨v, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hv i]

/-- At positive mass the periodization identity for the short line is valid
at arbitrary representatives, using the translational invariance of the
lattice kernel under whole blocks. -/
public theorem coef_refGammaZ4_periodize_lift
    (hv : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site) :
    HasSum (fun v : Site => refGammaZ4 b m ν t (x + ((b * N : ℕ) : ℤ) • v) y)
      (refGamma b m N ν t (coef_reduce (b * N) x) (coef_reduce (b * N) y)) := by
  let x₀ := torusLift (coef_reduce (b * N) x)
  let y₀ := torusLift (coef_reduce (b * N) y)
  obtain ⟨u, hu⟩ := coef_exists_reduced_shift (b * N) x
  obtain ⟨w, hw⟩ := coef_exists_reduced_shift (b * N) y
  let e := Equiv.addLeft (u - w)
  have he v : e v = u - w + v := rfl
  have hh := ((hv b hb ho m ν hν).2.1 N hN t ht).2.2.1 (coef_reduce (b * N) x) (coef_reduce (b * N) y)
  refine (e.hasSum_iff.mpr hh).congr_fun fun v => ?_
  change refGammaZ4 b m ν t (x + ((b * N : ℕ) : ℤ) • v) y =
    refGammaZ4 b m ν t (x₀ + ((b * N : ℕ) : ℤ) • e v) y₀
  have he₁ : x + ((b * N : ℕ) : ℤ) • v =
      (x₀ + ((b * N : ℕ) : ℤ) • e v) + (b : ℤ) • ((N : ℤ) • w) := by
    rw [hu, he, ← mul_smul, ← Nat.cast_mul]
    simp only [x₀, smul_add, smul_sub]
    abel
  have he₂ : y = y₀ + (b : ℤ) • ((N : ℤ) • w) := by
    rw [hw, ← mul_smul, ← Nat.cast_mul]
  rw [he₁, he₂, coef_refGammaZ4_shift]

end Phi44.Proofs
