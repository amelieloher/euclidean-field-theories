module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A telescoping bound for differences of products of nonnegative densities. -/

namespace KPZ.Contraction

public theorem abs_prod_sub_le {ι : Type*} (S : Finset ι) (a b e d : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ e i) (hb : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ e i)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ |a i - b i| ≤ d i * e i) :
    |(∏ i ∈ S, a i) - ∏ i ∈ S, b i| ≤ (∑ i ∈ S, d i) * ∏ i ∈ S, e i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hmem {j : ι} (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert_of_mem hj
    have H := ih (fun _ hj => ha _ (hmem hj)) (fun _ hj => hb _ (hmem hj))
      (fun _ hj => hd _ (hmem hj))
    have hai := ha i (Finset.mem_insert_self _ _)
    have hdi := hd i (Finset.mem_insert_self _ _)
    have hPA : 0 ≤ ∏ j ∈ S, a j := Finset.prod_nonneg fun j hj => (ha j (hmem hj)).1
    have hEP : (∏ j ∈ S, a j) ≤ ∏ j ∈ S, e j :=
      Finset.prod_le_prod₀ (fun j hj => (ha j (hmem hj)).1) (fun j hj => (ha j (hmem hj)).2)
    have hbi := hb i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show a i * (∏ j ∈ S, a j) - b i * (∏ j ∈ S, b j) =
      (a i-b i)*(∏ j ∈ S, a j) + b i*((∏ j ∈ S, a j) - ∏ j ∈ S, b j) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hPA, abs_of_nonneg hbi.1]
    have hei := hai.1.trans hai.2
    have hsum : 0 ≤ ∑ j ∈ S, d j := Finset.sum_nonneg fun j hj => (hd j (hmem hj)).1
    have hE : 0 ≤ ∏ j ∈ S, e j := hPA.trans hEP
    calc
      _ ≤ (d i*e i)*(∏ j ∈ S, e j) + e i*((∑ j ∈ S, d j)*(∏ j ∈ S, e j)) :=
        add_le_add (mul_le_mul hdi.2 hEP hPA (mul_nonneg hdi.1 hei))
          (mul_le_mul hbi.2 H (abs_nonneg _) hei)
      _ = _ := by ring

end KPZ.Contraction
