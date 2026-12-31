module

public import Phi44.Proofs.S8a.Wick.Contracts
public import Phi44.Defs.S7b.JointCumulant
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-! Summed Wick vertices and their covariance polynomials for Lemma 8.7. -/

open Finset Matrix MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal

namespace Phi44.Proofs.StepWick

variable {X I K : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype K]

@[expose] public noncomputable def vertex (n : ℕ) (J : Matrix X I ℝ) (A : Matrix X X ℝ) (z : I → ℝ) : ℝ :=
  ∑ x, hermite (A x x) n (row (J x) z)

@[expose] public noncomputable def vertexDrop (n m : ℕ) (J : Matrix X K ℝ)
    (A B D : Matrix X X ℝ) (z : K → ℝ) : ℝ :=
  ∑ x, ∑ y, drop n m (A x x) (A y y) (B x y) (D x y) (row (J x) z) (row (J y) z)

@[expose] public noncomputable def vertexDropPoly (n m : ℕ) (J : Matrix X K ℝ)
    (A B D : Matrix X X ℝ) : MvPolynomial K ℝ :=
  ∑ x, ∑ y, drop n m (C (A x x)) (C (A y y)) (C (B x y)) (C (D x y)) (linearPoly (J x)) (linearPoly (J y))

public theorem eval_vertexDropPoly (n m : ℕ) (J : Matrix X K ℝ) (A B D : Matrix X X ℝ) (z : K → ℝ) :
    eval z (vertexDropPoly n m J A B D) = vertexDrop n m J A B D z := by
  simp only [vertexDropPoly, vertexDrop, map_sum, drop_map, eval_C, eval_linearPoly]

public theorem degree_vertexDropPoly (J : Matrix X K ℝ) (A B D : Matrix X X ℝ) :
    (vertexDropPoly 4 4 J A B D).totalDegree ≤ 6 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun y _ => degree_drop44 ..)

omit [Fintype X] [DecidableEq I] in
public theorem pairing_entry (G : Matrix I I ℝ) (U : Matrix X I ℝ) (x y : X) :
    pairing G (U x) (U y) = (U * G * Uᵀ) x y := by
  rw [pairing, dotProduct_mulVec]
  rfl

omit [Fintype X] [DecidableEq I] in
public theorem row_mulVec (U : Matrix X I ℝ) (M : Matrix I K ℝ) (z : K → ℝ) (x : X) :
    row (U x) (M *ᵥ z) = row ((U * M) x) z := by
  rw [row_apply, row_apply, dotProduct_mulVec]
  rfl

private theorem vertex_shift_memLp (G : Matrix I I ℝ) (J : Matrix X I ℝ)
    (A : Matrix X X ℝ) (n : ℕ) (h : I → ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z => vertex n J A (h + z)) p (centered G) := by
  simp only [vertex, map_add]
  exact memLp_finsetSum _ fun x _ => shifted_hermite_memLp G (J x) _ _ _ p hp

public theorem vertex_mean (G : Matrix I I ℝ) (hG : G.PosDef)
    (U : Matrix X I ℝ) (M : Matrix I K ℝ) (A : Matrix X X ℝ)
    (n : ℕ) (hn : n ≤ 4) (h : K → ℝ) :
    (∫ z, vertex n U (A + U * G * Uᵀ) (M *ᵥ h + z) ∂centered G) =
      vertex n (U * M) A h := by
  simp only [vertex, Matrix.add_apply, ← pairing_entry, map_add, row_mulVec]
  rw [integral_finsetSum _ (fun x _ => memLp_one_iff_integrable.mp
    (shifted_hermite_memLp G (U x) _ _ _ 1 (by simp)))]
  exact sum_congr rfl fun x _ => integral_hermite_shift G hG _ n hn _ _

public theorem vertex_covariance (G : Matrix I I ℝ) (hG : G.PosDef) (U : Matrix X I ℝ)
    (M : Matrix I K ℝ) (A : Matrix X X ℝ) (n m : ℕ) (hn : n ≤ 4) (hm : m ≤ 4) (h : K → ℝ) :
    let B := U * G * Uᵀ
    covariance (fun z => vertex n U (A + B) (M *ᵥ h + z))
      (fun z => vertex m U (A + B) (M *ᵥ h + z)) (centered G) =
      vertexDrop n m (U * M) A B 0 h := by
  intro B
  simp only [vertex, Matrix.add_apply, B, ← pairing_entry, map_add, row_mulVec, vertexDrop, Matrix.zero_apply]
  rw [covariance_fun_sum_fun_sum
    (fun x => shifted_hermite_memLp G (U x) _ _ _ 2 (by simp))
    (fun y => shifted_hermite_memLp G (U y) _ _ _ 2 (by simp))]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    covariance_shifted_hermite G hG (U x) (U y) n m hn hm _ _ _ _

omit [DecidableEq I] in
public theorem all_moments_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Fin 2 → Ω → ℝ)
    (hF : ∀ i p, p ≠ ⊤ → MemLp (F i) p μ) : Phi44.HasJointMoments μ F := by
  intro S
  suffices hh : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (fun z => ∏ i ∈ S, F i z) p μ from
    memLp_one_iff_integrable.mp (hh 1 (by simp))
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => by simpa only [prod_empty] using (memLp_const (μ := μ) (1 : ℝ))
  | insert i S hi ih =>
    exact fun p hp => by simpa only [prod_insert hi] using memLp_mul_all (hF i) ih p hp

omit [DecidableEq I] in
public theorem cumulant_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Phi44.jointCumulant μ ![F, G] = covariance F G μ := by
  rw [Phi44.jointCumulant_fin_two, covariance_eq_sub hF hG]
  rfl

public theorem vertex_law_moments (G : Matrix I I ℝ) (J : Matrix X I ℝ) (A : Matrix X X ℝ)
    (n : ℕ) (h : I → ℝ) (c d : ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z => c * vertex n J A z + d) p ((centered G).map (fun z => h + z)) := by
  have hc : Continuous (fun z => c * vertex n J A z + d) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_) |>.add continuous_const
    exact (hermite_contDiff (row (J x)).contDiff (A x x) n).continuous
  rw [memLp_map_measure_iff hc.measurable.aestronglyMeasurable (by fun_prop : Measurable (fun z => h + z)).aemeasurable]
  exact ((vertex_shift_memLp G J A n h p hp).const_mul c).add (memLp_const d)

variable [DecidableEq K]

public theorem averaged_vertexDrop (G : Matrix K K ℝ) (hG : G.PosDef) (J : Matrix X K ℝ)
    (B D : Matrix X X ℝ) (n : ℕ) (hn : n = 2 ∨ n = 4) (h : K → ℝ) :
    let A := J * G * Jᵀ
    (∫ z, vertexDrop n 4 J A B D (h + z) ∂centered G) =
      vertexDrop n 4 J 0 (B + A) (D + A) h := by
  intro A
  have hi (x y : X) :
      Integrable (fun z => drop n 4 (A x x) (A y y) (B x y) (D x y) (row (J x) (h + z))
        (row (J y) (h + z))) (centered G) := by
    let P := drop n 4 (C (A x x)) (C (A y y)) (C (B x y)) (C (D x y))
      (linearPoly (J x) + C (row (J x) h)) (linearPoly (J y) + C (row (J y) h))
    have ev (z : K → ℝ) : eval z P =
        drop n 4 (A x x) (A y y) (B x y) (D x y) (row (J x) (h + z)) (row (J y) (h + z)) := by
      simp only [P, drop_map, map_add, eval_C, eval_linearPoly, add_comm]
    simpa only [ev] using polynomial_integrable (centered G) P
  simp only [vertexDrop]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  refine sum_congr rfl fun y _ => ?_
  simp only [A, ← pairing_entry, map_add, Matrix.add_apply, Matrix.zero_apply]
  exact average_drop G hG (J x) (J y) _ _ _ _ n hn

end Phi44.Proofs.StepWick
