module

public import KPZ.Proofs.Sec06.Expansion.CenteredScaling
public import KPZ.Proofs.Sec06.Futures.Blocks

/-! The centred orders add over disjoint blocks of positions, Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set

namespace KPZ.Expansion
open Futures

private def inclusion {m n o : ℕ} (h : o+n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨o+i,by omega⟩,fun i j he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩

private theorem disjoint_weight {m n q : ℕ} (μ : Measure Plane) (e : Fin n ↪ Fin m)
    {f : (Fin n → Plane) → ℝ} (hf : BoundedCentered (fun _ => μ) q f)
    {g : (Fin m → Plane) → ℝ} (hg : Measurable g) {U : ℝ} (hU : ∀ X, |g X| ≤ U)
    (hdep : ∀ X Y : Fin m → Plane, (∀ i ∉ range e, X i = Y i) → g X = g Y)
    (S : Finset (Fin m)) (hS : (S.filter (· ∈ range e)).card < q)
    (ν : Fin m → Measure Plane) [∀ i, IsProbabilityMeasure (ν i)] (he : ∀ i ∉ S, ν i = μ) :
    ∫ X, g X * f (X ∘ e) ∂Measure.pi ν = 0 := by
  classical
  let L := Finset.univ.filter (· ∉ range e)
  obtain ⟨V,hV⟩ := hf.2.1
  apply weighted_coordinate_integral_zero ν L _ _ (hf.1.comp
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (e i))) hg (fun X => hV (X ∘ e)) hU
    (fun X Y h => hdep X Y fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  intro x
  let ρ (i : Fin m) := if h : i ∈ L then Measure.dirac (x ⟨i,h⟩) else ν i
  have hρ (i : Fin m) : IsProbabilityMeasure (ρ i) := by dsimp only [ρ]; split <;> infer_instance
  have hm : Measurable (fun X : Fin m → Plane => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  change (∫ X, f (X ∘ e) ∂Measure.pi ρ) = 0
  rw [← integral_map hm.aemeasurable hf.1.aestronglyMeasurable,product_coordinate_marginal ρ e]
  let R := Finset.univ.filter (fun i => e i ∈ S)
  have hc : R.card ≤ (S.filter (· ∈ range e)).card :=
    Finset.card_le_card_of_injOn e (fun i hi =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,⟨i,rfl⟩⟩) e.injective.injOn
  refine hf.2.2 R (hc.trans_lt hS) _ fun i hi => ?_
  have hn : e i ∉ L := fun h => (Finset.mem_filter.mp h).2 ⟨i,rfl⟩
  exact (dite_eq_right hn).trans (he _ fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

private theorem two_blocks {a b m q r : ℕ} (μ : Measure Plane)
    (e : Fin a ↪ Fin m) (u : Fin b ↪ Fin m) (hd : ∀ i j, e i ≠ u j)
    {f : (Fin a → Plane) → ℝ} {g : (Fin b → Plane) → ℝ}
    (hf : BoundedCentered (fun _ => μ) q f) (hg : BoundedCentered (fun _ => μ) r g) :
    BoundedCentered (fun _ => μ) (q+r) (fun X => f (X ∘ e)*g (X ∘ u)) := by
  classical
  have h := hf.select (μ := fun _ => μ) e
  have k := hg.select (μ := fun _ => μ) u
  obtain ⟨U,hU⟩ := h.2.1
  obtain ⟨V,hV⟩ := k.2.1
  refine ⟨h.1.mul k.1,⟨U*V,fun X => ?_⟩,?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hU X) (hV X) (abs_nonneg _) ((abs_nonneg _).trans (hU X))
  intro S hS ν hν he
  let A := S.filter (· ∈ range e)
  let B := S.filter (· ∈ range u)
  have hab : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hj).2
    exact hd x y (hx.trans hy.symm)
  have hc : A.card+B.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hab]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  by_cases ha : A.card < q
  · simp_rw [mul_comm (f _)]
    exact disjoint_weight μ e hf k.1 hV (fun X Y hXY => congrArg g
      (funext fun i => hXY (u i) (by rintro ⟨j,hj⟩; exact hd j i hj))) S ha ν he
  · exact disjoint_weight μ u hg h.1 hU (fun X Y hXY => congrArg f
      (funext fun i => hXY (e i) (by rintro ⟨j,hj⟩; exact hd i j hj.symm))) S
      (show B.card < r by omega) ν he

public theorem centered_blocks {a b c m q r s : ℕ} (μ : Measure Plane)
    (hm : a+b+c ≤ m) {f : (Fin a → Plane) → ℝ} {g : (Fin b → Plane) → ℝ}
    {h : (Fin c → Plane) → ℝ}
    (hf : BoundedCentered (fun _ => μ) q f) (hg : BoundedCentered (fun _ => μ) r g)
    (hh : BoundedCentered (fun _ => μ) s h) :
    BoundedCentered (fun _ => μ) (q+r+s) (fun X : Fin m → Plane =>
      f (block (o := 0) (by omega) X)*g (block (o := a) (by omega) X)*
        h (block (o := a+b) hm X)) := by
  let e : Fin a ↪ Fin (a+b) := inclusion (o := 0) (by omega)
  let u : Fin b ↪ Fin (a+b) := inclusion (o := a) le_rfl
  let v : Fin (a+b) ↪ Fin m := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  let w : Fin c ↪ Fin m := inclusion (o := a+b) hm
  have h₁ : ∀ i j, e i ≠ u j := by
    intro i j he
    have H : 0+i.val = a+j.val := congrArg Fin.val he
    omega
  have h₂ : ∀ i j, v i ≠ w j := by
    intro i j he
    have H : i.val = a+b+j.val := congrArg Fin.val he
    omega
  exact two_blocks μ v w h₂ (two_blocks μ e u h₁ hf hg) hh

end KPZ.Expansion
