module

public import SigmaModel.Defs.Obs.Edges
public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
Signed coordinate paths on finite lattice quotients, for the edge factorization
of LiftPredMatrices at L4194.
-/

public section

namespace SigmaModel.LiftPredMatricesAux

open Bg Bg.PathGeometry Classical
open scoped Matrix

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

private def edge (T : Periods G) (x : G) (a : Fin 2 × Bool) : EdgeOf G :=
  (if a.2 then x else x - T.step a.1, a.1)

private def charge (T : Periods G) : G → List (Fin 2 × Bool) → EdgeOf G → ℝ
  | _, [], _ => 0
  | x, a :: l, f => (if f = edge T x a then if a.2 then 1 else -1 else 0) +
      charge T (x + T.proj (signedStep a)) l f

private theorem charge_bound (T : Periods G) (x : G) (l : List (Fin 2 × Bool)) :
    ∑ f, |charge T x l f| ≤ (l.length : ℝ) := by
  classical
  induction l generalizing x with
  | nil => simp [charge]
  | cons a l ih =>
    simp only [charge, List.length_cons, Nat.cast_succ]
    calc
      _ ≤ ∑ f, (|if f = edge T x a then if a.2 then (1 : ℝ) else -1 else 0| +
          |charge T (x + T.proj (signedStep a)) l f|) :=
        Finset.sum_le_sum fun f _ => abs_add_le _ _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        have h : (∑ f, |if f = edge T x a then if a.2 then (1 : ℝ) else -1 else 0|) = 1 := by
          cases a.2 <;> simp [apply_ite abs]
        rw [h]
        linarith [ih (x + T.proj (signedStep a))]

omit [Fintype G] in
private theorem edge_shift (T : Periods G) (x z : G) (a : Fin 2 × Bool) :
    edge T (x + z) a = ((edge T x a).1 + z, (edge T x a).2) := by
  rcases a with ⟨i, b⟩
  cases b with
  | false => simp [edge]; abel
  | true => rfl

omit [Fintype G] in
private theorem charge_shift (T : Periods G) (x z : G) (l : List (Fin 2 × Bool))
    (f : EdgeOf G) : charge T (x + z) l (f.1 + z, f.2) = charge T x l f := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [charge, charge, edge_shift]
    have he : (f.1 + z, f.2) =
        ((edge T x a).1 + z, (edge T x a).2) ↔ f = edge T x a := by
      simp [Prod.ext_iff]
    rw [if_congr he rfl rfl, show x + z + T.proj (signedStep a) =
      x + T.proj (signedStep a) + z by abel, ih]

private theorem charge_div (T : Periods G) (x : G) (l : List (Fin 2 × Bool)) (y : G) :
    ∑ f, charge T x l f * gradKer T.step f y =
      (if y = x + T.proj (l.map signedStep).sum then 1 else 0) -
        (if y = x then 1 else 0) := by
  classical
  induction l generalizing x with
  | nil => simp [charge]
  | cons a l ih =>
    simp only [charge, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih, List.map_cons, List.sum_cons,
      map_add, ← add_assoc]
    have h : (if a.2 then (1 : ℝ) else -1) * gradKer T.step (edge T x a) y =
        (if y = x + T.proj (signedStep a) then 1 else 0) - (if y = x then 1 else 0) := by
      rcases a with ⟨j,b⟩
      cases b <;> simp [edge, gradKer, signedStep, latticeStep, Periods.step, unitStep,
        sub_eq_add_neg]
    rw [← ite_mul, h]
    ring

/-- Signed translated shortest paths give endpoint charges, with absolute mass at most
their graph distance. -/
theorem exists_signed_paths (T : Periods G) :
    ∃ W : G → G → EdgeOf G → ℝ,
      (∀ x y, ∑ f, |W x y f| ≤ (T.graphDist x y : ℝ)) ∧
      (∀ x y f z, W (x + z) (y + z) (f.1 + z, f.2) = W x y f) ∧
      ∀ x y u, ∑ f, W x y f * gradKer T.step f u =
        (if u = y then 1 else 0) - (if u = x then 1 else 0) := by
  choose v hv hd using ObsLoads.graphDist_witness T 0
  let l (d : G) := coordinatePath (v d)
  let W (x y : G) := charge T x (l (y - x))
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x y
    have h := charge_bound T x (l (y - x))
    have he : (l (y - x)).length = T.graphDist x y := by
      dsimp only [l]
      rw [length_coordinatePath]
      change stepNorm (v (y - x)) = _
      rw [hd]
      simp [Periods.graphDist]
    simpa only [W, he] using h
  · intro x y f z
    simp only [W, add_sub_add_right_eq_sub]
    exact charge_shift _ _ _ _ _
  · intro x y u
    have he : ((l (y - x)).map signedStep).sum = v (y - x) := by
      simpa only [l, pathOffset, List.take_length] using offset_end (v (y - x))
    have hp : x + T.proj ((l (y - x)).map signedStep).sum = y := by
      rw [he, hv, sub_zero]
      abel
    simpa only [W, hp] using charge_div T x (l (y - x)) u

/-- A zero-mass row factors through differences, and its edge mass is bounded by the
first absolute graph-distance moment. -/
theorem path_factor_row (T : Periods G) (W : G → G → EdgeOf G → ℝ)
    (hW : ∀ x y, ∑ f, |W x y f| ≤ (T.graphDist x y : ℝ))
    (hd : ∀ x y u, ∑ f, W x y f * gradKer T.step f u =
      (if u = y then 1 else 0) - (if u = x then 1 else 0))
    (z : G) (q : G → ℝ) (hq : ∑ y, q y = 0) :
    (∀ u, ∑ f, (∑ y, q y * W z y f) * gradKer T.step f u = q u) ∧
      (∑ f, |∑ y, q y * W z y f|) ≤
        ∑ y, |q y| * (T.graphDist z y : ℝ) := by
  classical
  constructor
  · intro u
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hd, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split <;> simp [hq]
  · calc
      _ ≤ ∑ f, ∑ y, |q y * W z y f| :=
        Finset.sum_le_sum fun f _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, |q y| * ∑ f, |W z y f| := by
        rw [Finset.sum_comm]
        simp only [abs_mul, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hW z y) (abs_nonneg _)

end

end SigmaModel.LiftPredMatricesAux
