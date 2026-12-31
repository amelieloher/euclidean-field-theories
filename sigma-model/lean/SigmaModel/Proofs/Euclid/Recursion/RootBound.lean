module

public import SigmaModel.Proofs.Euclid.Recursion.ChainRule
public import SigmaModel.Proofs.Euclid.Recursion.Source

/-!
# Root moment estimates and contraction of scalar component sums
P2:L2625–2641. The edged root terms use the child response estimates
and a single additional jet factor.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {m d : ℕ}

@[expose] def rootWeight (label : Fin (m+1) → κ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) {J : Finset (Fin (m+1))}
    (a : DecoratedData J (EuclidCoord ι d)) : ℝ :=
  A (label (Fin.last m) :: a.1.1.toList.map label)
      (a.2.1.parts.attach.toList.map (fun B => (a.2.2 B).1)) *
    ∏ B : a.2.1.parts, euclidResponseMajorant d label K A m B.1 (a.2.2 B).1

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem response_nonnegative (label : Fin (m+1) → κ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hA : ∀ D C, 0 ≤ A D C)
    (r : ℕ) (J : Finset (Fin (m+1))) (x : ι) :
    0 ≤ euclidResponseMajorant d label K A r J x := by
  induction r generalizing J x with
  | zero => simp [euclidResponseMajorant]
  | succ r ih =>
    rw [euclidResponseMajorant]
    apply sum_nonneg
    intro D _
    apply sum_nonneg
    intro π _
    split_ifs
    · exact le_rfl
    · apply sum_nonneg
      intro y _
      apply sum_nonneg
      intro site _
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hK _ _)) (hA _ _))
        (prod_nonneg fun B _ => mul_nonneg (by positivity) (ih _ _))

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem rootWeight_nonnegative (label : Fin (m+1) → κ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hA : ∀ D C, 0 ≤ A D C)
    {J : Finset (Fin (m+1))} (a : DecoratedData J (EuclidCoord ι d)) :
    0 ≤ rootWeight label K A a := by
  unfold rootWeight
  exact mul_nonneg (hA _ _) (prod_nonneg fun B _ => response_nonnegative label K A hK hA _ _ _)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem root_majorant_sum (label : Fin (m+1) → κ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) :
    euclidRootMajorant d label K A =
      ∑ a : DecoratedData (univ.erase (Fin.last m)) (EuclidCoord ι d),
        if a.2.1.parts.Nonempty then rootWeight label K A a else 0 := by
  classical
  rw [euclidRootMajorant, Fintype.sum_sigma]
  rw [← sum_attach]
  apply sum_congr rfl
  intro D _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro π _
  split_ifs with hp
  · simp only [rootWeight]
    exact (sum_components d
      (fun site : π.parts → ι =>
        A (label (Fin.last m) :: D.1.toList.map label) (π.parts.attach.toList.map site))
      (fun B y => euclidResponseMajorant d label K A m B.1 y)).symm
  · simp

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (θ : κ → ℝ)
variable (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ)
variable (P : Ω → (κ → ℝ) → EuclidCoords ι d) (K : ι → ι → ℝ)

/-- The root has one further label and no incoming propagator. -/
theorem root_term_bound (J : Finset (Fin (m+1))) (hm : J.card ≤ m)
    (a : DecoratedData J (EuclidCoord ι d))
    (hjet : ∀ (D : List κ) (C : List (EuclidCoord ι d)),
      1 ≤ D.length + C.length → D.length + C.length ≤ m+1 →
      MemLp (fun z => euclidJet W D C θ (P z θ)) (↑(2 * ((m+1 : ℕ) : ℝ≥0))) ν ∧
      euclidLp ν (2 * ((m+1 : ℕ) : ℝ≥0)) (fun z => euclidJet W D C θ (P z θ)) ≤
        A D (C.map Prod.fst))
    (hchild : ∀ E : Finset (Fin (m+1)), E ⊆ J → E.Nonempty →
      ∀ c : EuclidCoord ι d,
      MemLp (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ)
        (↑(responseP m E)) ν ∧
      euclidLp ν (responseP m E)
        (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ) ≤
        euclidResponseMajorant d label K A m E c.1) :
    MemLp (fun z => rootTerm W (P z) θ (label (Fin.last m)) label a) 1 ν ∧
      euclidLp ν 1 (fun z => rootTerm W (P z) θ (label (Fin.last m)) label a) ≤
        rootWeight label K A a := by
  rcases a with ⟨⟨D,hD⟩,π,C⟩
  have hDs := mem_powerset.mp hD
  have hv := vertex_order hDs π
  have hb := part_budget π
  change (∑ B : π.parts, (2*B.1.card-1 : ℕ)) + π.parts.card = 2*(J \ D).card at hb
  have hcard := card_le_card (sdiff_subset : J \ D ⊆ J)
  have hbudget : 1 + (∑ B : π.parts, (2*B.1.card-1 : ℕ)) ≤ 2*(m+1) := by omega
  unfold rootTerm rootWeight
  have h := budget_vertex (μ := ν) (2 * ((m+1 : ℕ) : ℝ≥0)) 1
    (fun B : π.parts => ((2*B.1.card-1 : ℕ) : ℝ≥0))
    (fun z => euclidJet W (label (Fin.last m) :: D.toList.map label)
      (π.parts.attach.toList.map C) θ (P z θ))
    (fun B z => euclidParamPartial (fun u => P z u (C B)) (B.1.toList.map label) θ)
    (A (label (Fin.last m) :: D.toList.map label)
      (π.parts.attach.toList.map (fun B => (C B).1)))
    (fun B => euclidResponseMajorant d label K A m B.1 (C B).1)
    (by positivity) zero_lt_one (fun B => by
      have := (part_nonempty π B).card_pos
      exact_mod_cast (show 0 < 2*B.1.card-1 by omega))
    (by rw [div_one]; exact_mod_cast hbudget)
    (by
      have h := hjet (label (Fin.last m) :: D.toList.map label) (π.parts.attach.toList.map C)
        (by simp; omega) (by simpa using (show D.card + 1 + π.parts.card ≤ m+1 by omega))
      simpa only [List.map_map, Function.comp_def] using h)
    (fun B => hchild B.1 ((π.le B.2).trans sdiff_subset) (part_nonempty π B) (C B))
  simpa only [ENNReal.coe_one] using h

end

end SigmaModel.EuclidRecursion

