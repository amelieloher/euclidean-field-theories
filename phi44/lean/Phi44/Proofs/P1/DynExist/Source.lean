module

public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Proofs.P1.DynExist.CoreBound
import Mathlib.Algebra.Order.Chebyshev

/-!
# The source `q_y` of (e.iterate) and its second moment

`q_y = |λ − λ'| |φ'(y)| + ∑_{z ∼ y, z ∉ S} (|φ(z)| + |φ'(z)|)` (line 4457). Its second moment is bounded by the second moments
of the fields, and it vanishes except at the sites `y` of `S` that have a neighbour outside `S`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.DynExist

/-- The `8` neighbours of `y`, indexed by a direction and a sign. -/
def nbr (y : Site) (p : Fin 4 × Bool) : Site := if p.2 then y + unitVec p.1 else y - unitVec p.1

/-- The number of neighbours of `y` outside `S`. -/
noncomputable def bdry (S : Finset Site) (y : Site) : ℝ :=
  ∑ p : Fin 4 × Bool, if nbr y p ∈ S then 0 else 1

theorem bdry_nonneg (S : Finset Site) (y : Site) : 0 ≤ bdry S y :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem bdry_le (S : Finset Site) (y : Site) : bdry S y ≤ 8 := by
  unfold bdry
  calc ∑ p : Fin 4 × Bool, (if nbr y p ∈ S then (0 : ℝ) else 1) ≤ ∑ _p : Fin 4 × Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = 8 := by simp

/-- The source of (e.iterate) in terms of the neighbours. -/
theorem comparisonSource_eq (S : Finset Site) (lam lam' : ℝ) (φ φ' : ℝ → Field) (t : ℝ) (y : Site) :
    comparisonSource S lam lam' φ φ' t y = |lam - lam'| * |φ' t y| +
      ∑ p : Fin 4 × Bool, (if nbr y p ∈ S then 0 else |φ t (nbr y p)| + |φ' t (nbr y p)|) := by
  unfold comparisonSource
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, nbr, ite_true, Bool.false_eq_true, ite_false]

/-- The source as a random variable, from the fields `X`, `X'` at one time. -/
noncomputable def srcFn {Ω : Type*} (S : Finset Site) (Δ : ℝ) (X X' : Site → Ω → ℝ) (y : Site) (ω : Ω) : ℝ :=
  |Δ| * |X' y ω| + ∑ p : Fin 4 × Bool, (if nbr y p ∈ S then 0 else |X (nbr y p) ω| + |X' (nbr y p) ω|)

theorem srcFn_sq_le {Ω : Type*} (S : Finset Site) (Δ : ℝ) (X X' : Site → Ω → ℝ) (y : Site) (ω : Ω) :
    srcFn S Δ X X' y ω ^ 2 ≤ 2 * (Δ ^ 2 * X' y ω ^ 2) +
      32 * ∑ p : Fin 4 × Bool, (if nbr y p ∈ S then 0 else (X (nbr y p) ω ^ 2 + X' (nbr y p) ω ^ 2)) := by
  unfold srcFn
  set u0 := |Δ| * |X' y ω|
  set T : Fin 4 × Bool → ℝ := fun p => if nbr y p ∈ S then 0 else |X (nbr y p) ω| + |X' (nbr y p) ω|
  have h1 : (u0 + ∑ p, T p) ^ 2 ≤ 2 * u0 ^ 2 + 2 * (∑ p, T p) ^ 2 := by nlinarith [sq_nonneg (u0 - ∑ p, T p)]
  have h2 : (∑ p, T p) ^ 2 ≤ 8 * ∑ p, T p ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 × Bool))) (f := T)
    simpa using this
  have h3 : ∀ p, T p ^ 2 ≤ 2 * (if nbr y p ∈ S then 0 else (X (nbr y p) ω ^ 2 + X' (nbr y p) ω ^ 2)) := by
    intro p
    simp only [T]
    split_ifs
    · norm_num
    · nlinarith [sq_abs (X (nbr y p) ω), sq_abs (X' (nbr y p) ω), sq_nonneg (|X (nbr y p) ω| - |X' (nbr y p) ω|)]
  have h4 : u0 ^ 2 = Δ ^ 2 * X' y ω ^ 2 := by
    simp only [u0, mul_pow, sq_abs]
  have h5 : ∑ p, T p ^ 2 ≤ 2 * ∑ p : Fin 4 × Bool,
      (if nbr y p ∈ S then 0 else (X (nbr y p) ω ^ 2 + X' (nbr y p) ω ^ 2)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ => h3 p
  nlinarith [h1, h2, h4, h5]

theorem lintegral_srcFn_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset Site) (Δ : ℝ)
    {X X' : Site → Ω → ℝ} (hX : ∀ z, AEMeasurable (X z) P) (hX' : ∀ z, AEMeasurable (X' z) P) {C : ℝ}
    (hC : 0 ≤ C) (hXC : ∀ z, ∫⁻ ω, ENNReal.ofReal (X z ω ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hX'C : ∀ z, ∫⁻ ω, ENNReal.ofReal (X' z ω ^ 2) ∂P ≤ ENNReal.ofReal C) (y : Site) :
    ∫⁻ ω, ENNReal.ofReal (srcFn S Δ X X' y ω ^ 2) ∂P ≤
      ENNReal.ofReal (2 * Δ ^ 2 * C + 64 * C * bdry S y) := by
  set G : Fin 4 × Bool → Ω → ℝ := fun p ω => if nbr y p ∈ S then 0 else (X (nbr y p) ω ^ 2 + X' (nbr y p) ω ^ 2)
    with hG
  have hG0 : ∀ p ω, 0 ≤ G p ω := fun p ω => by
    simp only [hG]; split_ifs
    · exact le_rfl
    · positivity
  have hGm : ∀ p, AEMeasurable (G p) P := fun p => by
    simp only [hG]
    split_ifs
    · exact aemeasurable_const
    · exact ((hX _).pow_const 2).add ((hX' _).pow_const 2)
  have hGb : ∀ p, ∫⁻ ω, ENNReal.ofReal (G p ω) ∂P ≤
      ENNReal.ofReal (2 * C * (if nbr y p ∈ S then 0 else 1)) := by
    intro p
    by_cases hp : nbr y p ∈ S
    · simp [hG, hp]
    · simp only [hG, hp, ite_false, mul_one]
      rw [lintegral_ofReal_add (fun ω => by positivity) (fun ω => by positivity)
        ((hX _).pow_const 2)]
      calc _ ≤ ENNReal.ofReal C + ENNReal.ofReal C := add_le_add (hXC _) (hX'C _)
        _ = ENNReal.ofReal (2 * C) := by
          rw [← ENNReal.ofReal_add hC hC]; ring_nf
  have hmain : ∫⁻ ω, ENNReal.ofReal (2 * (Δ ^ 2 * X' y ω ^ 2) + 32 * ∑ p, G p ω) ∂P ≤
      ENNReal.ofReal (2 * Δ ^ 2 * C + 64 * C * bdry S y) := by
    rw [lintegral_ofReal_add (fun ω => by positivity)
      (fun ω => mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => hG0 p ω))
      (((hX' y).pow_const 2).const_mul _ |>.const_mul _)]
    have e1 : ∀ ω, 2 * (Δ ^ 2 * X' y ω ^ 2) = (2 * Δ ^ 2) * X' y ω ^ 2 := fun ω => by ring
    simp_rw [e1]
    rw [lintegral_ofReal_const_mul (by positivity),
      lintegral_ofReal_const_mul (by norm_num), lintegral_ofReal_sum hG0 (fun p _ => hGm p),
      ENNReal.ofReal_add (by positivity) (by unfold bdry; have := bdry_nonneg S y; positivity)]
    refine add_le_add ?_ ?_
    · calc ENNReal.ofReal (2 * Δ ^ 2) * ∫⁻ ω, ENNReal.ofReal (X' y ω ^ 2) ∂P
          ≤ ENNReal.ofReal (2 * Δ ^ 2) * ENNReal.ofReal C := mul_le_mul' le_rfl (hX'C y)
        _ = ENNReal.ofReal (2 * Δ ^ 2 * C) := (ENNReal.ofReal_mul (by positivity)).symm
    · calc ENNReal.ofReal 32 * ∑ p, ∫⁻ ω, ENNReal.ofReal (G p ω) ∂P
          ≤ ENNReal.ofReal 32 * ∑ p : Fin 4 × Bool, ENNReal.ofReal (2 * C * (if nbr y p ∈ S then 0 else 1)) :=
            mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ => hGb p)
        _ = ENNReal.ofReal (64 * C * bdry S y) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by split_ifs <;> positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            unfold bdry
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
  refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) hmain
  have := srcFn_sq_le S Δ X X' y ω
  simpa [hG] using this

theorem aemeasurable_srcFn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset Site) (Δ : ℝ)
    {X X' : Site → Ω → ℝ} (hX : ∀ z, AEMeasurable (X z) P) (hX' : ∀ z, AEMeasurable (X' z) P) (y : Site) :
    AEMeasurable (srcFn S Δ X X' y) P := by
  unfold srcFn
  refine ((hX' y).norm.const_mul _).add (Finset.aemeasurable_fun_sum _ fun p _ => ?_)
  by_cases h : nbr y p ∈ S
  · simp only [h, ite_true]; exact aemeasurable_const
  · simp only [h, ite_false]; exact (hX _).norm.add (hX' _).norm

end Phi44.Proofs.DynExist
