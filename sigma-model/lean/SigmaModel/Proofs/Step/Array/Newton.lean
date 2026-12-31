module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Obs.Loads.Distance
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Discrete Taylor remainder estimates (L1787–L1794)

Integrate forward differences along signed coordinate paths in a seminorm.
-/

public section

namespace SigmaModel.PredictionArray

open Bg.PathGeometry ObsLoads

private theorem offset_bound (r : Lattice) (j : ℕ)
    (hj : j ≤ (Bg.coordinatePath r).length) : stepNorm (Bg.pathOffset r j) ≤ j := by
  induction j with
  | zero => simp [offset_zero, stepNorm_zero]
  | succ j ih =>
    have hj' : j < (Bg.coordinatePath r).length := hj
    rw [offset_succ r ⟨j, hj'⟩]
    apply (stepNorm_add_le _ _).trans
    have hstep : stepNorm (Bg.signedStep ((Bg.coordinatePath r).get ⟨j, hj'⟩)) = 1 := by
      unfold Bg.signedStep
      change stepNorm (if _ then unitStep _ else -unitStep _) = 1
      split <;> simp [stepNorm_neg, stepNorm_unit]
    rw [hstep]
    exact Nat.add_le_add_right (ih hj'.le) 1

/-- A seminorm bound for a difference, from bounds on the forward bonds in a graph ball. -/
theorem path_difference {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (F : Lattice → E) (N : ℕ) (M : ℝ)
    (h : ∀ x, stepNorm x ≤ N → ∀ μ, p (F (x + unitStep μ) - F x) ≤ M)
    (r : Lattice) (hr : stepNorm r ≤ N) :
    p (F r - F 0) ≤ (stepNorm r : ℝ) * M := by
  have hlen : (Bg.coordinatePath r).length = stepNorm r := length_coordinatePath r
  have H (j : ℕ) (hj : j ≤ (Bg.coordinatePath r).length) :
      p (F (Bg.pathOffset r j) - F 0) ≤ (j : ℝ) * M := by
    induction j with
    | zero => simp [offset_zero]
    | succ j ih =>
      have hj' : j < (Bg.coordinatePath r).length := hj
      let a := Bg.pathOffset r j
      let b := Bg.pathOffset r (j + 1)
      let u := (Bg.coordinatePath r).get ⟨j, hj'⟩
      have ha : stepNorm a ≤ N := (offset_bound r j hj'.le).trans (by
        rw [hlen] at hj'
        exact hj'.le.trans hr)
      have hb : stepNorm b ≤ N := (offset_bound r (j + 1) hj).trans (by
        rw [hlen] at hj
        exact hj.trans hr)
      have he : b = a + (if u.2 then unitStep u.1 else -unitStep u.1) :=
        offset_succ r ⟨j, hj'⟩
      have hinc : p (F b - F a) ≤ M := by
        split at he
        · rw [he]
          exact h a ha u.1
        · have he' : a = b + unitStep u.1 := by rw [he]; abel
          rw [← neg_sub, map_neg_eq_map p, he']
          exact h b hb u.1
      calc
        p (F b - F 0) = p ((F b - F a) + (F a - F 0)) := by rw [sub_add_sub_cancel]
        _ ≤ p (F b - F a) + p (F a - F 0) := map_add_le_add p _ _
        _ ≤ M + (j : ℝ) * M := add_le_add hinc (ih hj'.le)
        _ = ((j + 1 : ℕ) : ℝ) * M := by push_cast; ring
  have hh := H (Bg.coordinatePath r).length le_rfl
  rw [offset_end, hlen] at hh
  exact hh

/-- Appending a direction takes the forward difference of the iterated difference. -/
theorem latticeDiff_append_single {E : Type*} [AddCommGroup E]
    (ds : List (Fin 2)) (F : Lattice → E) (μ : Fin 2) (x : Lattice) :
    latticeDiff (ds ++ [μ]) F x =
      latticeDiff ds F (x + unitStep μ) - latticeDiff ds F x := by
  induction ds generalizing F with
  | nil => rfl
  | cons d ds ih =>
    exact ih (fun y => F (y + unitStep d) - F y)

/-- Three integrations of the third differences, with vanishing initial differences. -/
theorem cubic_remainder {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (F : Lattice → E) (N : ℕ) (M : ℝ)
    (hzero : ∀ ds : List (Fin 2), ds.length ≤ 2 → latticeDiff ds F 0 = 0)
    (hthird : ∀ ds : List (Fin 2), ds.length = 3 →
      ∀ x, stepNorm x ≤ N → p (latticeDiff ds F x) ≤ M)
    (r : Lattice) (hr : stepNorm r ≤ N) :
    p (F r) ≤ (N : ℝ) ^ 3 * M := by
  have hM : 0 ≤ M := (apply_nonneg p _).trans
    (hthird [0, 0, 0] rfl 0 (by simp [stepNorm_zero]))
  have H (k : ℕ) (hk : k ≤ 3) : ∀ ds : List (Fin 2), ds.length = 3 - k →
      ∀ x, stepNorm x ≤ N → p (latticeDiff ds F x) ≤ (N : ℝ) ^ k * M := by
    induction k with
    | zero =>
      intro ds hd x hx
      simpa using hthird ds (by simpa using hd) x hx
    | succ k ih =>
      intro ds hd x hx
      have hd' : ds.length ≤ 2 := by omega
      have h := path_difference p (latticeDiff ds F) N ((N : ℝ) ^ k * M)
        (fun y hy μ => by
          rw [← latticeDiff_append_single]
          apply ih (by omega) (ds ++ [μ]) _ y hy
          simp only [List.length_append, List.length_singleton]
          omega) x hx
      rw [hzero ds hd', sub_zero] at h
      calc
        _ ≤ (stepNorm x : ℝ) * ((N : ℝ) ^ k * M) := h
        _ ≤ (N : ℝ) * ((N : ℝ) ^ k * M) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)
        _ = (N : ℝ) ^ (k + 1) * M := by ring
  exact H 3 le_rfl [] rfl r hr

end SigmaModel.PredictionArray
