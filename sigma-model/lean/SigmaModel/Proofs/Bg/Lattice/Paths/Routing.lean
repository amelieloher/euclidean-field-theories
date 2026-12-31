module

public import SigmaModel.Proofs.Bg.Lattice.Paths.RoutingSums
public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# TorusPathRouting

The polynomial tail and edge row obtained by routing along shortest paths at
L4044–L4048 and L4151–L4156.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

open PathGeometry PathRouting

private noncomputable def cubicTail (r : ℕ) : ℝ := 1 / (1 + (r : ℝ)) ^ 3

private theorem cubicTail_nonneg (r : ℕ) : 0 ≤ cubicTail r := by
  unfold cubicTail
  positivity

private theorem cubic_shell_summable :
    Summable (fun r : ℕ => ((r : ℝ) + 1) * cubicTail r) := by
  have hs : Summable (fun r : ℕ => 1 / (r : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  convert (summable_nat_add_iff 1).mpr hs using 1
  funext r
  simp only [Nat.cast_add, Nat.cast_one, cubicTail]
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  field_simp
  ring

private theorem cubic_shell_positive :
    0 < 4 * ∑' r : ℕ, ((r : ℝ) + 1) * cubicTail r := by
  have hn (r : ℕ) : 0 ≤ ((r : ℝ) + 1) * cubicTail r :=
    mul_nonneg (by positivity) (cubicTail_nonneg r)
  have h := cubic_shell_summable.le_tsum 0 (fun r _ => hn r)
  have h0 : 0 < ((0 : ℕ) : ℝ) + 1 := by norm_num
  have h1 : 0 < cubicTail 0 := by norm_num [cubicTail]
  exact mul_pos (by norm_num) ((mul_pos h0 h1).trans_le h)

private theorem load_bound {A : ℝ} (hA : 0 ≤ A) (k : ℕ) {h r : ℕ} (hr : h ≤ r) :
    A / (1 + (r : ℝ)) ^ (k + 3) ≤ A / (1 + (h : ℝ)) ^ k * cubicTail r := by
  unfold cubicTail
  rw [div_mul_div_comm, mul_one, pow_add]
  apply div_le_div_of_nonneg_left hA (by positivity)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_left hr 1) k)
    (by positivity)

private theorem length_load_bound {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : 3 ≤ k) (r : ℕ) :
    A / (1 + (r : ℝ)) ^ (k + 3) * r ≤ A * cubicTail r := by
  have hr : (r : ℝ) ≤ (1 + (r : ℝ)) ^ k :=
    (by linarith : (r : ℝ) ≤ 1 + (r : ℝ)).trans (le_self_pow₀ (by linarith) (by omega))
  calc
    _ ≤ A / (1 + (r : ℝ)) ^ (k + 3) * (1 + (r : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by
      have h : (1 + (r : ℝ)) ^ k ≠ 0 := by positivity
      unfold cubicTail
      rw [pow_add]
      field_simp

variable {t w : ℕ}

private theorem weighted_path_summable (x : Site t w) (W : Site t w → ℝ)
    (hW : ∀ y, 0 ≤ W y) (G : Site t w × Fin 2 → ℝ) (M : ℝ)
    (hG : ∀ e, 0 ≤ G e) (hM : ∀ e, G e ≤ M)
    (hL : Summable (fun y => W y * (siteDist x y : ℝ))) :
    Summable (fun y => W y * ∑ j, G (pathBond x y j)) := by
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hW y) (Finset.sum_nonneg fun j _ => hG _))
    ?_ (hL.mul_right M)
  intro y
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hW y)
  calc
    (∑ j, G (pathBond x y j)) ≤ ∑ _j : Fin (coordinatePath (centeredSite (y - x))).length, M :=
      Finset.sum_le_sum (fun j _ => hM _)
    _ = (siteDist x y : ℝ) * M := by simp [path_length, nsmul_eq_mul]

theorem TorusPathRouting.proof : TorusPathRouting.Stmt := by
  intro k hk
  let C := 4 * ∑' r : ℕ, ((r : ℝ) + 1) * cubicTail r
  refine ⟨C, cubic_shell_positive, ?_⟩
  intro t w x A W hA hW J
  have hW0 (y : Site t w) := (hW y).1
  obtain ⟨hs, hc⟩ := TorusShellSum.proof t w x cubicTail cubicTail_nonneg cubic_shell_summable
  have hL0 (y : Site t w) : 0 ≤ W y * (siteDist x y : ℝ) :=
    mul_nonneg (hW0 y) (Nat.cast_nonneg _)
  have hLle (y : Site t w) : W y * (siteDist x y : ℝ) ≤ A * cubicTail (siteDist x y) :=
    (mul_le_mul_of_nonneg_right (hW y).2 (Nat.cast_nonneg _)).trans
      (length_load_bound hA hk _)
  have hL := Summable.of_nonneg_of_le hL0 hLle (hs.mul_left A)
  have hrow (e : Site t w × Fin 2) :
      Summable (fun y => W y * (pathMultiplicity x y e : ℝ)) ∧
        J e ≤ C * A / (1 + (siteDist x e.1 : ℝ)) ^ k := by
    let b := A / (1 + (siteDist x e.1 : ℝ)) ^ k
    have hb : 0 ≤ b := by
      dsimp [b]
      positivity
    have h0 (y : Site t w) : 0 ≤ W y * (pathMultiplicity x y e : ℝ) :=
      mul_nonneg (hW0 y) (Nat.cast_nonneg _)
    have hle (y : Site t w) : W y * (pathMultiplicity x y e : ℝ) ≤
        b * cubicTail (siteDist x y) := by
      by_cases hm : pathMultiplicity x y e = 0
      · simpa [hm] using mul_nonneg hb (cubicTail_nonneg (siteDist x y))
      · have hm1 : (pathMultiplicity x y e : ℝ) ≤ 1 := by
          exact_mod_cast multiplicity_le_one x y e
        calc
          _ ≤ W y * 1 := mul_le_mul_of_nonneg_left hm1 (hW0 y)
          _ ≤ _ := by
            rw [mul_one]
            exact (hW y).2.trans (load_bound hA k (base_dist_le_of_multiplicity x y e hm))
    have hsum := Summable.of_nonneg_of_le h0 hle (hs.mul_left b)
    refine ⟨hsum, ?_⟩
    calc
      J e ≤ ∑' y, b * cubicTail (siteDist x y) := hsum.tsum_le_tsum hle (hs.mul_left b)
      _ ≤ b * C := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hc hb
      _ = _ := by
        dsimp [b]
        ring
  have htot := route_totals x W (fun _ => 1) hW0 (fun _ => zero_le_one)
    (by simpa [path_length] using hL)
  have hmass : Summable J ∧ (∑' e, J e) = ∑' y, W y * (siteDist x y : ℝ) := by
    simpa [J, path_length] using htot
  refine ⟨hrow, hmass.1, ?_, ?_⟩
  · rw [hmass.2]
    calc
      _ ≤ ∑' y, A * cubicTail (siteDist x y) := hL.tsum_le_tsum hLle (hs.mul_left A)
      _ ≤ A * C := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hc hA
      _ = C * A := mul_comm _ _
  · intro E _ f M hM
    let G := fun e : Site t w × Fin 2 => ‖f (e.1 + step t w e.2) - f e.1‖
    have hG (e : Site t w × Fin 2) : 0 ≤ G e := norm_nonneg _
    have hS := weighted_path_summable x W hW0 G M hG hM hL
    obtain ⟨hJG, htsum⟩ := route_totals x W G hW0 hG hS
    have hD (y : Site t w) : W y * ‖f y - f x‖ ≤ W y * ∑ j, G (pathBond x y j) := by
      refine mul_le_mul_of_nonneg_left ?_ (hW0 y)
      have h := (((TorusPaths.proof t w x y).2.2.2.2.2.2.2.2.2 E f).2.1)
      refine h.trans (Finset.sum_le_sum fun j _ => ?_)
      simp only [pathIncrement, G]
      split
      · exact le_rfl
      · rw [norm_neg]
    have hDsum := Summable.of_nonneg_of_le (fun y => mul_nonneg (hW0 y) (norm_nonneg _)) hD hS
    refine ⟨hDsum, hJG, ?_⟩
    exact (hDsum.tsum_le_tsum hD hS).trans_eq htsum.symm

end SigmaModel.Bg
