module

public import KPZ.Proofs.Sec05.Grid.Mesh
public import KPZ.Proofs.Sec05.Grid.Density
public import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cyclic labels for square meshes

The finite cyclic labels permit translating a cell index by a fixed offset
without changing the sum of squared masses.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace KPZ

/-- The mesh label reduced modulo the number of subdivisions. -/
@[expose] public noncomputable def gridCyclic (l : ℝ≥0∞) (N : ℕ) (x : Plane) :
    Fin 2 → ZMod N := fun i => gridIndex l N x i

/-- The cell carrying a particular cyclic label. -/
@[expose] public noncomputable def gridCell (l : ℝ≥0∞) (N : ℕ) (i : Fin 2 → ZMod N) :
    Set Plane := {x | gridCyclic l N x = i}

public theorem gridCyclic_eq_index {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {N : ℕ} [NeZero N] {x y : Plane} (he : gridCyclic l N x = gridCyclic l N y) :
    gridIndex l N x = gridIndex l N y := by
  ext i
  have hi := congrArg (fun f : Fin 2 → ZMod N => (f i).val) he
  have hz : (0 : ℕ) < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hx := gridIndex_range hl hz x i
  have hy := gridIndex_range hl hz y i
  have hh : (↑((gridIndex l N x i : ZMod N).val) : ℤ) =
      ↑((gridIndex l N y i : ZMod N).val) := congrArg Int.ofNat hi
  rwa [ZMod.val_intCast, ZMod.val_intCast, Int.emod_eq_of_lt hx.1 hx.2,
    Int.emod_eq_of_lt hy.1 hy.2] at hh

public theorem gridCell_measurable (l : ℝ≥0∞) (N : ℕ) (i : Fin 2 → ZMod N) :
    MeasurableSet (gridCell l N i) := by
  have he : gridCell l N i =
      ⋃ k : Fin 2 → ℤ, ⋃ (_ : (fun j => (k j : ZMod N)) = i),
        {x : Plane | gridIndex l N x = k} := by
    ext x
    simp only [gridCell, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · exact fun h => ⟨gridIndex l N x, h, rfl⟩
    · rintro ⟨k, hk, hx⟩
      change (fun j => (gridIndex l N x j : ZMod N)) = i
      rw [hx, hk]
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    gridIndex_fiber_measurable l N k

public theorem grid_cyclic_energy {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) {N : ℕ} [NeZero N]
    (η : Mollifier) (A : Measure Plane) [IsFiniteMeasure A] {r k : ℝ}
    (hs : 2 * (l.toReal / N) ≤ r * h)
    (hk : ∀ x : Plane, torusNorm l x < r * h → k ≤
      periodize l (rescale h η.autocorr) x) :
    k * (∑ i : Fin 2 → ZMod N, (A.real (gridCell l N i)) ^ 2) ≤ pairDensity η l h A := by
  refine grid_sum_sq_mass_le Finset.univ (gridCell l N) (fun i _ => gridCell_measurable l N i)
    ?_ η hh hl hh₁ A ?_
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  · intro i _ x hx y hy
    have hl₀ : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
    change gridCyclic l N x = i at hx
    change gridCyclic l N y = i at hy
    have he := gridCyclic_eq_index hl₀ (hx.trans hy.symm)
    exact hk _ ((grid_same_index_dist hl₀ (Nat.pos_of_ne_zero (NeZero.ne N)) he).trans_le hs)

/-- For each allowed offset, Cauchy–Schwarz bounds the sum of products of
cell masses by the product of their square-sum norms. -/
public theorem grid_close_real_le {l : ℝ≥0∞} (hl : 0 < l.toReal) {N : ℕ} [NeZero N]
    (A D : Measure Plane) [IsFiniteMeasure A] [IsFiniteMeasure D]
    {R : ℝ} (K : ℤ) (hK : R / (l.toReal / N) + 1 ≤ K) :
    (A.prod D).real {p | torusNorm l (p.1 - p.2) < R} ≤
      ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-K) K).card : ℝ) *
      Real.sqrt ((∑ i : Fin 2 → ZMod N, (A.real (gridCell l N i)) ^ 2) *
        ∑ i : Fin 2 → ZMod N, (D.real (gridCell l N i)) ^ 2) := by
  let T := Fin 2 → ZMod N
  let E := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-K) K
  let e (v : Fin 2 → ℤ) : T := fun i => v i
  let S (v : Fin 2 → ℤ) := ⋃ i : T, gridCell l N (i + e v) ×ˢ gridCell l N i
  have hsub : {p : Plane × Plane | torusNorm l (p.1 - p.2) < R} ⊆ ⋃ v ∈ E, S v := by
    intro p hp
    obtain ⟨m, hm⟩ := gridIndex_near hl (Nat.pos_of_ne_zero (NeZero.ne N)) hp
    let v : Fin 2 → ℤ := fun i => gridIndex l N p.1 i - gridIndex l N p.2 i - (N : ℤ) * m i
    have hv : v ∈ E := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (by
      have ha : |(v i : ℝ)| < K := (hm i).trans_le hK
      obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
      exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩)
    refine Set.mem_iUnion₂.mpr ⟨v, hv, Set.mem_iUnion.mpr ⟨gridCyclic l N p.2, ?_⟩⟩
    refine ⟨?_, rfl⟩
    change gridCyclic l N p.1 = gridCyclic l N p.2 + e v
    ext i
    change (gridIndex l N p.1 i : ZMod N) =
      (gridIndex l N p.2 i : ZMod N) + (v i : ZMod N)
    push_cast [v]
    rw [ZMod.natCast_self, zero_mul, sub_zero]
    abel
  let a (i : T) := A.real (gridCell l N i)
  let d (i : T) := D.real (gridCell l N i)
  have hterm (v : Fin 2 → ℤ) :
      (A.prod D).real (S v) ≤ Real.sqrt ((∑ i, a i ^ 2) * ∑ i, d i ^ 2) := by
    have heq : (∑ i : T, a (i + e v) ^ 2) = ∑ i : T, a i ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (e v)) (fun i => a i ^ 2)
    calc
      _ ≤ ∑ i : T, (A.prod D).real (gridCell l N (i + e v) ×ˢ gridCell l N i) := by
        simpa only [S, Finset.mem_univ, Set.iUnion_true] using
          measureReal_biUnion_finset_le (μ := A.prod D) (Finset.univ : Finset T)
            (fun i => gridCell l N (i + e v) ×ˢ gridCell l N i)
      _ = ∑ i : T, a (i + e v) * d i := by simp only [measureReal_prod_prod, a, d]
      _ ≤ _ := by
        apply Real.le_sqrt_of_sq_le
        rw [← heq]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  calc
    _ ≤ (A.prod D).real (⋃ v ∈ E, S v) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ E, (A.prod D).real (S v) := measureReal_biUnion_finset_le E S
    _ ≤ ∑ _v ∈ E, Real.sqrt ((∑ i, a i ^ 2) * ∑ i, d i ^ 2) :=
      Finset.sum_le_sum fun v _ => hterm v
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, E, a, d]; rfl

end KPZ
