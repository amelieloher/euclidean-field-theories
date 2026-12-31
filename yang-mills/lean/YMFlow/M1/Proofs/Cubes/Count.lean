module

public import YMFlow.M1.Proofs.Cubes.Depth
public import Mathlib.Algebra.BigOperators.Ring.Finset
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Cubes: counting

Sums over the points of the torus of functions of the coordinates (`Finset.prod_univ_sum`), the sum of
the weights `(1 + depth)^{-2}` (at most `96 L⁴/R`), the number of external links (at most `36 L⁴/R`)
and the number of face links of `Y₀` (at most `32 R³`), for `R ≥ 2` and `R² ≤ L`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {L : ℕ+}

theorem sum_zmod (φ : ℕ → ℝ) : ∑ z : Torus L, φ z.val = ∑ v ∈ Finset.range (L : ℕ), φ v :=
  Finset.sum_nbij' (fun z => z.val) (fun v => (v : Torus L)) (by simp [ZMod.val_lt])
    (by simp) (fun z _ => ZMod.natCast_zmod_val z)
    (fun v hv => ZMod.val_cast_of_lt (Finset.mem_range.1 hv)) (fun _ _ => rfl)

/-- `Σ_x Π_δ ψ_δ(x_δ) = Π_δ Σ_v ψ_δ(v)`. -/
theorem sum_prod_coord (ψ : Dir → ℕ → ℝ) :
    ∑ x : Pt (Torus L), ∏ δ, ψ δ (x δ).val = ∏ δ, ∑ v ∈ Finset.range (L : ℕ), ψ δ v := by
  have h := Finset.prod_univ_sum (fun _ : Dir => (Finset.univ : Finset (Torus L)))
    (fun δ z => ψ δ z.val)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl fun δ _ => sum_zmod (ψ δ)

/-- `Σ_x φ(x_γ) = L³ Σ_v φ(v)`. -/
theorem sum_coord (γ : Dir) (φ : ℕ → ℝ) :
    ∑ x : Pt (Torus L), φ (x γ).val = ((L : ℕ) : ℝ) ^ 3 * ∑ v ∈ Finset.range (L : ℕ), φ v := by
  have h := sum_prod_coord (L := L) (fun δ v => if δ = γ then φ v else 1)
  have e1 : ∀ x : Pt (Torus L), ∏ δ, (if δ = γ then φ (x δ).val else 1) = φ (x γ).val := by
    intro x
    rw [Finset.prod_ite_eq' Finset.univ γ (fun δ => φ (x δ).val)]
    simp
  simp only [e1] at h
  rw [h]
  have e2 : ∀ δ, ∑ v ∈ Finset.range (L : ℕ), (if δ = γ then φ v else 1) =
      if δ = γ then ∑ v ∈ Finset.range (L : ℕ), φ v else ((L : ℕ) : ℝ) := by
    intro δ; split_ifs <;> simp
  simp only [e2]
  rw [Fin.prod_univ_four]
  fin_cases γ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, if_true,
    if_false, Fin.reduceEq] <;> ring

theorem sum_range_mul_mod (ψ : ℕ → ℝ) (R : ℕ) :
    ∀ M : ℕ, ∑ v ∈ Finset.range (M * R), ψ (v % R) = M * ∑ j ∈ Finset.range R, ψ j
  | 0 => by simp
  | M + 1 => by
      rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_mod ψ R M]
      have : ∑ x ∈ Finset.range R, ψ ((M * R + x) % R) = ∑ j ∈ Finset.range R, ψ j :=
        Finset.sum_congr rfl fun x hx => by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
      rw [this]; push_cast; ring

theorem sum_inv_sq_le (R : ℕ) : ∑ j ∈ Finset.range R, 1 / ((1 : ℝ) + j) ^ 2 ≤ 2 - 2 / ((R : ℝ) + 1) := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have key : 1 / ((1 : ℝ) + R) ^ 2 ≤ 2 / ((R : ℝ) + 1) - 2 / (((R + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The weights of one axis: `Σ_v (1 + dep v)^{-2} ≤ 4M + (L - MR)`. -/
theorem sum_weight1 (R : ℕ) (hR : 0 < R) :
    ∑ v ∈ Finset.range (L : ℕ), 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R v) ^ 2 ≤
      4 * (cubeCount (L : ℕ) R : ℝ) + (((L : ℕ) - cubeCount (L : ℕ) R * R : ℕ) : ℝ) := by
  set M := cubeCount (L : ℕ) R
  have hMR : M * R ≤ (L : ℕ) := Lib.Resolvent.cubeCount_mul_le (L := L) R
  have e : Finset.range (L : ℕ) = Finset.range (M * R + ((L : ℕ) - M * R)) := by
    congr 1; omega
  rw [e, Finset.sum_range_add]
  have h1 : ∑ v ∈ Finset.range (M * R), 1 / ((1 : ℝ) + dep1 M R v) ^ 2 =
      ∑ v ∈ Finset.range (M * R),
        (fun j : ℕ => 1 / ((1 : ℝ) + ((min j (R - 1 - j) : ℕ) : ℝ)) ^ 2) (v % R) :=
    Finset.sum_congr rfl fun v hv => by
      simp only [dep1, if_pos (Finset.mem_range.1 hv)]
  rw [h1, sum_range_mul_mod (fun j : ℕ => 1 / ((1 : ℝ) + ((min j (R - 1 - j) : ℕ) : ℝ)) ^ 2) R M]
  have h2 : ∑ j ∈ Finset.range R, 1 / ((1 : ℝ) + ((min j (R - 1 - j) : ℕ) : ℝ)) ^ 2 ≤ 4 := by
    have hle : ∀ j ∈ Finset.range R, 1 / ((1 : ℝ) + ((min j (R - 1 - j) : ℕ) : ℝ)) ^ 2 ≤
        1 / ((1 : ℝ) + j) ^ 2 + 1 / ((1 : ℝ) + ((R - 1 - j : ℕ) : ℝ)) ^ 2 := by
      intro j _
      rcases min_choice j (R - 1 - j) with h | h <;> rw [h]
      · have : 0 ≤ 1 / ((1 : ℝ) + ((R - 1 - j : ℕ) : ℝ)) ^ 2 := by positivity
        linarith
      · have : 0 ≤ 1 / ((1 : ℝ) + j) ^ 2 := by positivity
        linarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib]
    have hrefl : ∑ j ∈ Finset.range R, 1 / ((1 : ℝ) + ((R - 1 - j : ℕ) : ℝ)) ^ 2 =
        ∑ j ∈ Finset.range R, 1 / ((1 : ℝ) + j) ^ 2 :=
      Finset.sum_range_reflect (fun j => 1 / ((1 : ℝ) + j) ^ 2) R
    rw [hrefl]
    have := sum_inv_sq_le R
    have : 0 ≤ 2 / ((R : ℝ) + 1) := by positivity
    linarith
  have h3 : ∑ x ∈ Finset.range ((L : ℕ) - M * R), 1 / ((1 : ℝ) + dep1 M R (M * R + x)) ^ 2 ≤
      (((L : ℕ) - M * R : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
    show 1 / ((1 : ℝ) + dep1 M R (M * R + x)) ^ 2 ≤ 1
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 1 + dep1 M R (M * R + x) := by simp
    nlinarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc _ ≤ (M : ℝ) * 4 + (((L : ℕ) - M * R : ℕ) : ℝ) := add_le_add (mul_le_mul_of_nonneg_left h2 hM) h3
    _ = _ := by ring

/-- `4M + (L - MR) ≤ 6L/R` when `R² ≤ L`. -/
theorem weight1_le (R : ℕ) (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) :
    (4 * (cubeCount (L : ℕ) R : ℝ) + (((L : ℕ) - cubeCount (L : ℕ) R * R : ℕ) : ℝ)) * R ≤
      6 * (L : ℕ) := by
  have hMR := Lib.Resolvent.cubeCount_mul_le (L := L) R
  have hlt := lt_cubeCount_mul (L := L) R (by omega)
  have h1 : (((L : ℕ) - cubeCount (L : ℕ) R * R : ℕ) : ℝ) ≤ 2 * R := by
    have : (L : ℕ) - cubeCount (L : ℕ) R * R ≤ 2 * R := by omega
    exact_mod_cast this
  have h2 : (cubeCount (L : ℕ) R : ℝ) * R ≤ (L : ℕ) := by exact_mod_cast hMR
  have h3 : (R : ℝ) ^ 2 ≤ (L : ℕ) := by exact_mod_cast hRL
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

end YMFlow.M1.Cubes
