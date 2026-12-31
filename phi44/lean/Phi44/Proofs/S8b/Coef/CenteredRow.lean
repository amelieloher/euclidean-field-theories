module

public import Phi44.Proofs.S8b.Coef.RowFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Displacement Fourier series of the conditional mean

Moving the phase origin from the coarse coordinate to the position of the
fine site leaves only the residue phases of the aliases (paper lines
2150–2154).
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

open RefZ4Fourier

/-- The residue phase of an alias relative to the central phase. -/
@[expose] public noncomputable def coef_aliasResiduePhase (s : ℕ) (k : Fin 4 → Fin s) (x : Site) : ℂ :=
  phase (aliasMomentum s 0 k) x

private theorem coef_phase_fold_center {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) (x : Site) :
    phase (aliasMomentum s q k) x =
      phase (fun j => q j / (s : ℝ)) x * coef_aliasResiduePhase s k x := by
  have he (j : Fin 4) : aliasMomentum s q k j = q j / (s : ℝ) + aliasMomentum s 0 k j := by
    simp only [aliasMomentum, Pi.zero_apply, zero_add]
    rw [add_div]
  unfold coef_aliasResiduePhase phase momentumDot
  rw [← Complex.exp_add, ← add_mul, ← ofReal_add, ← Finset.sum_add_distrib]
  congr 3
  exact Finset.sum_congr rfl fun j _ => by rw [he, add_mul]

private theorem coef_phase_cast_neg (q : Fin 4 → ℝ) (x : Site) :
    star (phase (-q) x) = phase q x := by
  unfold phase momentumDot
  change (starRingEnd ℂ) (exp _) = _
  rw [← Complex.exp_conj]
  simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.conj_I]

private theorem coef_clearedMeanMultiplier_phase (b : ℕ) [NeZero b] (m : ℕ)
    (ν t : ℝ) (x : Site) (q : Fin 4 → ℝ) :
    coef_clearedMeanMultiplier b m ν t x q =
      phase (fun j => q j / ((b : ℝ) ^ m)) x *
        (((b : ℂ) ^ m)⁻¹ * ∑ k : Fin 4 → Fin (b ^ m),
          (jhatSymbol b m ν t q k : ℂ) * coef_aliasResiduePhase (b ^ m) k x) := by
  unfold coef_clearedMeanMultiplier
  simp only [coef_phase_fold_center, Nat.cast_pow]
  rw [← mul_assoc, mul_comm (phase _ _), mul_assoc]
  apply congrArg (fun z : ℂ => ((b : ℂ) ^ m)⁻¹ * z)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The centered row on the first coordinate, at mass zero. The only phases
in its Fourier representation are constant in the momentum. -/
public theorem coef_condMean_centered_fourier_zero
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) {u : ℝ} (hu : |u| ≤ Real.pi) :
    let s := (b : ℝ) ^ m
    let j (p : ℝ) (k : Fin 4 → Fin (b ^ m)) := jhatSymbol b m ν 0 (fun i => if i = 0 then p else 0) k
    HasSum (fun y : Site => (condMeanZ4 b 0 m ν 0 x y : ℂ) *
      exp (((u * ((y 0 : ℝ) - (x 0 : ℝ) / s) : ℝ) : ℂ) * I))
      ((s : ℂ)⁻¹ * (∑ k : Fin 4 → Fin (b ^ m),
        ((j u k : ℂ) * coef_aliasResiduePhase (b ^ m) k x +
          (j (-u) k : ℂ) * star (coef_aliasResiduePhase (b ^ m) k x))) / 2) := by
  intro s j
  let q (u : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then u else 0
  let P := phase (fun i => q u i / s) x
  let Q := phase (fun i => q (-u) i / s) x
  have hq : q u ∈ momentumBox := by
    intro i _
    by_cases hi : i = 0
    · simpa only [q, hi, ite_true, Set.mem_Icc] using abs_le.mp hu
    · simp [q, hi, Real.pi_pos.le]
  have hQ : Q = phase (-(fun i => q u i / s)) x := by
    dsimp only [Q]
    apply congrArg (fun p => phase p x)
    funext i
    by_cases hi : i = 0 <;> simp [q, hi, neg_div]
  have hneg : -q u = q (-u) := by
    funext i
    by_cases hi : i = 0 <;> simp [q, hi]
  have hP : P⁻¹ * P = 1 := by
    apply inv_mul_cancel₀
    exact Complex.exp_ne_zero _
  have he : (b : ℂ) ^ m = (s : ℂ) := by simp [s]
  have hh := (coef_condMean_row_fourier_zero hs hv hg b hb ho m hν x hq).mul_left (P⁻¹)
  have heq : P⁻¹ * ((coef_clearedMeanMultiplier b m ν 0 x (q u) +
        star (coef_clearedMeanMultiplier b m ν 0 x (-q u))) / 2) =
      (s : ℂ)⁻¹ * (∑ k : Fin 4 → Fin (b ^ m),
        ((j u k : ℂ) * coef_aliasResiduePhase (b ^ m) k x +
          (j (-u) k : ℂ) * star (coef_aliasResiduePhase (b ^ m) k x))) / 2 := by
    rw [hneg, coef_clearedMeanMultiplier_phase, coef_clearedMeanMultiplier_phase, he]
    rw [← mul_div_assoc]
    change P⁻¹ * ((P * _) + star (Q * _)) / 2 = _
    rw [star_mul, hQ, coef_phase_cast_neg]
    change P⁻¹ * (P * _ + _ * P) / 2 = _
    rw [mul_add, ← mul_assoc, hP, one_mul, mul_left_comm _ _ P, hP, mul_one,
      star_mul, star_inv₀]
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm _ ((s : ℂ)⁻¹), ← mul_add]
    apply congrArg (fun v : ℂ => (s : ℂ)⁻¹ * v / 2)
    simp only [Finset.sum_add_distrib]
    apply congrArg (fun v : ℂ => (∑ k, (j u k : ℂ) * coef_aliasResiduePhase (b ^ m) k x) + v)
    exact Finset.sum_congr rfl fun k _ => by dsimp [j, q]; ring
  rw [heq] at hh
  refine hh.congr_fun fun y => ?_
  rw [mul_left_comm]
  congr 1
  dsimp only [P]
  unfold phase momentumDot
  rw [← Complex.exp_neg, ← Complex.exp_add, ← neg_mul, ← add_mul, ← ofReal_neg, ← ofReal_add]
  congr 2
  have he₁ : ∑ i, q u i / s * (x i : ℝ) = (u / s) * (x 0 : ℝ) := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [q]
    · intro i _ hi
      simp [q, hi]
    · simp
  have he₂ : ∑ i, q u i * (y i : ℝ) = u * (y 0 : ℝ) := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [q]
    · intro i _ hi
      simp [q, hi]
    · simp
  rw [he₁, he₂]
  push_cast
  ring

end Phi44.Proofs
