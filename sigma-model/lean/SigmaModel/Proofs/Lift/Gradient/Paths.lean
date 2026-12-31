module

public import SigmaModel.Defs.Obs.Edges
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Translation-covariant path weights (L4151–L4157)

Shortest coordinate paths in an arbitrary finite lattice quotient give deterministic
edge weights for telescoping a normed-group-valued array.
-/

public section

namespace SigmaModel.LiftGradientPaths

open Bg Bg.PathGeometry Classical

noncomputable section

variable {G : Type} [AddCommGroup G]

private def pathEdge (T : Periods G) (x : G) (a : Fin 2 × Bool) : EdgeOf G :=
  (if a.2 then x else x - T.step a.1, a.1)

private def count (T : Periods G) : G → List (Fin 2 × Bool) → EdgeOf G → ℝ
  | _, [], _ => 0
  | x, a :: l, f => (if f = pathEdge T x a then 1 else 0) +
      count T (x + T.proj (signedStep a)) l f

private theorem count_nonneg (T : Periods G) (x : G) (l : List (Fin 2 × Bool))
    (f : EdgeOf G) : 0 ≤ count T x l f := by
  classical
  induction l generalizing x with
  | nil => simp [count]
  | cons a l ih =>
    rw [count]
    exact add_nonneg (by split <;> norm_num) (ih _)


private theorem count_mass [Fintype G] (T : Periods G) (x : G)
    (l : List (Fin 2 × Bool)) : ∑ f, count T x l f = (l.length : ℝ) := by
  induction l generalizing x with
  | nil => simp [count]
  | cons a l ih =>
    simp only [count, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ih, List.length_cons, Nat.cast_succ]
    ring

private theorem edge_shift (T : Periods G) (x z : G) (a : Fin 2 × Bool) :
    pathEdge T (x + z) a = ((pathEdge T x a).1 + z, (pathEdge T x a).2) := by
  rcases a with ⟨i, b⟩
  cases b with
  | false => simp [pathEdge]; abel
  | true => rfl

private theorem count_shift (T : Periods G) (x z : G) (l : List (Fin 2 × Bool))
    (f : EdgeOf G) : count T (x + z) l (f.1 + z, f.2) = count T x l f := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [count, count, edge_shift]
    have he : (f.1 + z, f.2) =
        ((pathEdge T x a).1 + z, (pathEdge T x a).2) ↔ f = pathEdge T x a := by
      simp [Prod.ext_iff]
    rw [if_congr he rfl rfl, show x + z + T.proj (signedStep a) =
      x + T.proj (signedStep a) + z by abel, ih]

private theorem count_bound [Fintype G] {E : Type*} [SeminormedAddCommGroup E]
    (T : Periods G) (F : G → E) (x : G) (l : List (Fin 2 × Bool)) :
    ‖F (x + T.proj (l.map signedStep).sum) - F x‖ ≤
      ∑ f, count T x l f * ‖F (f.1 + T.step f.2) - F f.1‖ := by
  induction l generalizing x with
  | nil => simp [count]
  | cons a l ih =>
    let y := x + T.proj (signedStep a)
    let z := y + T.proj (l.map signedStep).sum
    have hxy : ‖F y - F x‖ =
        ‖F ((pathEdge T x a).1 + T.step (pathEdge T x a).2) -
          F (pathEdge T x a).1‖ := by
      rcases a with ⟨j,b⟩
      cases b with
      | false =>
        simp [y, pathEdge, signedStep, latticeStep, Periods.step, unitStep]
        rw [show x - T.proj (Pi.single j 1) = x + -T.proj (Pi.single j 1) by abel]
        exact norm_sub_rev (F (x + -T.proj (Pi.single j 1))) (F x)
      | true => simp [y, pathEdge, signedStep, latticeStep, Periods.step, unitStep]
    change ‖F (x + T.proj ((a :: l).map signedStep).sum) - F x‖ ≤ _
    have hz : x + T.proj ((a :: l).map signedStep).sum = z := by
      simp [z, y, add_assoc]
    rw [hz]
    calc
      _ ≤ ‖F z - F y‖ + ‖F y - F x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (∑ f, count T y l f * ‖F (f.1 + T.step f.2) - F f.1‖) +
          ‖F y - F x‖ := add_le_add (ih y) le_rfl
      _ = _ := by
        rw [hxy]
        simp only [count, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [add_comm]

/-- A single translated shortest path per displacement bounds every array difference. -/
theorem exists_path_weights [Fintype G] {E : Type*} [SeminormedAddCommGroup E]
    (T : Periods G) :
    ∃ W : G → G → EdgeOf G → ℝ,
      (∀ x y f, 0 ≤ W x y f) ∧
      (∀ x y, ∑ f, W x y f = (T.graphDist x y : ℝ)) ∧
      (∀ x y f z, W (x + z) (y + z) (f.1 + z, f.2) = W x y f) ∧
      ∀ (F : G → E) x y,
        ‖F y - F x‖ ≤ ∑ f, W x y f * ‖F (f.1 + T.step f.2) - F f.1‖ := by
  choose v hv hd using ObsLoads.graphDist_witness T 0
  let l (d : G) := coordinatePath (v d)
  let W (x y : G) := count T x (l (y - x))
  refine ⟨W, fun x y f => count_nonneg _ _ _ _, ?_, ?_, ?_⟩
  · intro x y
    change ∑ f, count T x (l (y - x)) f = _
    rw [count_mass]
    dsimp only [l]
    rw [length_coordinatePath]
    change (stepNorm (v (y - x)) : ℝ) = _
    rw [hd]
    simp [Periods.graphDist]
  · intro x y f z
    simp only [W, add_sub_add_right_eq_sub]
    exact count_shift _ _ _ _ _
  · intro F x y
    have he : ((l (y - x)).map signedStep).sum = v (y - x) := by
      simpa only [l, pathOffset, List.take_length] using offset_end (v (y - x))
    have hp : x + T.proj ((l (y - x)).map signedStep).sum = y := by
      rw [he, hv, sub_zero]
      abel
    have h := count_bound T F x (l (y - x))
    rwa [hp] at h

end

end SigmaModel.LiftGradientPaths
