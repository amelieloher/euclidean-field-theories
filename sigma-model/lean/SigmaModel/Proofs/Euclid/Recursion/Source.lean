module

public import SigmaModel.Proofs.Euclid.Recursion.MomentTools
public import SigmaModel.Proofs.Euclid.Recursion.Partitions
public import SigmaModel.Defs.Euclid.Response

/-!
# Moment bound for a differentiated force
P2:L2627–2633. The source omits the linearized force, so every child has
strictly smaller label set. The scalar-component sum accounts for the
outgoing factors of d.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {d m : ℕ}

@[expose] def responseP (m : ℕ) (J : Finset (Fin (m+1))) : ℝ≥0 :=
  (2 * ((m+1 : ℕ) : ℝ≥0)) / ((2*J.card-1 : ℕ) : ℝ≥0)

theorem responseP_gt_one {J : Finset (Fin (m+1))}
    (hJ : J.Nonempty) (hm : J.card ≤ m) : 1 < responseP m J := by
  have h0 := hJ.card_pos
  unfold responseP
  rw [lt_div_iff₀ (by exact_mod_cast (show 0 < 2*J.card-1 by omega)), one_mul]
  exact_mod_cast (show 2*J.card-1 < 2*(m+1) by omega)

private theorem response_budget_nnreal {J D : Finset (Fin (m+1))}
    (hJ : J.Nonempty) (hD : D ⊆ J) (hm : J.card ≤ m)
    (P : Finpartition (J \ D)) (he : ¬ (D = ∅ ∧ P.parts = {J})) :
    1 + (∑ E : P.parts, ((2 * E.1.card - 1 : ℕ) : ℝ≥0)) ≤
      (2 * ((m+1 : ℕ) : ℝ≥0)) / responseP m J := by
  have hn := response_budget hJ hD P he
  have h0 : (2*J.card-1 : ℕ) ≠ 0 := by have := hJ.card_pos; omega
  have hp := responseP_gt_one hJ hm
  rw [responseP, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]
  exact_mod_cast hn

/-- A majorant for one scalar component of the nonlinear source, before
integrating against the incoming propagator. -/
def forceMajorant (d : ℕ) (label : Fin (m+1) → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (r : ℕ) (J : Finset (Fin (m+1))) (y : ι) : ℝ := by
  classical
  exact ∑ D ∈ J.powerset, ∑ P : Finpartition (J \ D),
    if D = ∅ ∧ P.parts = {J} then 0 else
      ∑ site : P.parts → ι, A (D.toList.map label) (y :: P.parts.attach.toList.map site) *
        ∏ E : P.parts, (d : ℝ) * euclidResponseMajorant d label K A r E.1 (site E)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Reorder the incoming component and source sums. -/
theorem response_eq_force (label : Fin (m+1) → κ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) (r : ℕ) (J : Finset (Fin (m+1))) (x : ι) :
    euclidResponseMajorant d label K A (r+1) J x =
      ∑ e : EuclidCoord ι d, K x e.1 * forceMajorant d label K A r J e.1 := by
  classical
  rw [euclidResponseMajorant, Fintype.sum_prod_type]
  simp only [forceMajorant]
  simp_rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  split_ifs with he
  · simp
  · simp_rw [mul_sum]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro site _
    ring

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (θ : κ → ℝ)
variable (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ)
variable (P : Ω → (κ → ℝ) → EuclidCoords ι d)
variable (K : ι → ι → ℝ) (r : ℕ) (J : Finset (Fin (m+1)))

/-- Transfer a stationary jet moment and the previously established child
moments to one partition summand. -/
private theorem source_product (hJ : J.Nonempty) (hm : J.card ≤ m)
    (D : Finset (Fin (m+1))) (hD : D ⊆ J) (π : Finpartition (J \ D))
    (he : ¬ (D = ∅ ∧ π.parts = {J}))
    (e : EuclidCoord ι d) (C : π.parts → EuclidCoord ι d)
    (hjet : ∀ (D' : List κ) (C' : List (EuclidCoord ι d)),
      1 ≤ D'.length + C'.length → D'.length + C'.length ≤ m+1 →
      MemLp (fun z => euclidJet W D' C' θ (P z θ)) (↑(2 * ((m+1 : ℕ) : ℝ≥0))) ν ∧
      euclidLp ν (2 * ((m+1 : ℕ) : ℝ≥0)) (fun z => euclidJet W D' C' θ (P z θ)) ≤
        A D' (C'.map Prod.fst))
    (hchild : ∀ E : Finset (Fin (m+1)), E ⊆ J → E.Nonempty → E.card < J.card →
      ∀ c : EuclidCoord ι d,
      MemLp (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ)
        (↑(responseP m E)) ν ∧
      euclidLp ν (responseP m E)
        (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ) ≤
        euclidResponseMajorant d label K A r E c.1) :
    MemLp (fun z => euclidJet W (D.toList.map label)
      (e :: π.parts.attach.toList.map C) θ (P z θ) *
      ∏ E : π.parts, euclidParamPartial (fun u => P z u (C E)) (E.1.toList.map label) θ)
      (↑(responseP m J)) ν ∧
    euclidLp ν (responseP m J) (fun z => euclidJet W (D.toList.map label)
      (e :: π.parts.attach.toList.map C) θ (P z θ) *
      ∏ E : π.parts, euclidParamPartial (fun u => P z u (C E)) (E.1.toList.map label) θ) ≤
      A (D.toList.map label) (e.1 :: π.parts.attach.toList.map (fun E => (C E).1)) *
      ∏ E : π.parts, euclidResponseMajorant d label K A r E.1 (C E).1 := by
  have hp := responseP_gt_one hJ hm
  have hv := vertex_order hD π
  apply budget_vertex (w := fun E : π.parts => ((2*E.1.card-1 : ℕ) : ℝ≥0))
    (q := 2 * ((m+1 : ℕ) : ℝ≥0)) <;> try positivity
  · intro E
    have := (part_nonempty π E).card_pos
    exact_mod_cast (show 0 < 2*E.1.card-1 by omega)
  · exact response_budget_nnreal hJ hD hm π he
  · have h := hjet (D.toList.map label) (e :: π.parts.attach.toList.map C) (by simp; omega)
      (by simpa using (show D.card + (π.parts.card + 1) ≤ m+1 by omega))
    simpa only [List.map_cons, List.map_map, Function.comp_def] using h
  · intro E
    exact hchild E.1 ((π.le E.2).trans sdiff_subset) (part_nonempty π E)
      (part_card_lt hD π he E) (C E)

theorem source_moment (hJ : J.Nonempty) (hm : J.card ≤ m)
    (e : EuclidCoord ι d)
    (hjet : ∀ (D' : List κ) (C' : List (EuclidCoord ι d)),
      1 ≤ D'.length + C'.length → D'.length + C'.length ≤ m+1 →
      MemLp (fun z => euclidJet W D' C' θ (P z θ)) (↑(2 * ((m+1 : ℕ) : ℝ≥0))) ν ∧
      euclidLp ν (2 * ((m+1 : ℕ) : ℝ≥0)) (fun z => euclidJet W D' C' θ (P z θ)) ≤
        A D' (C'.map Prod.fst))
    (hchild : ∀ E : Finset (Fin (m+1)), E ⊆ J → E.Nonempty → E.card < J.card →
      ∀ c : EuclidCoord ι d,
      MemLp (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ)
        (↑(responseP m E)) ν ∧
      euclidLp ν (responseP m E)
        (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ) ≤
        euclidResponseMajorant d label K A r E c.1) :
    MemLp (fun z => euclidResponseSource W (P z) label J θ e) (↑(responseP m J)) ν ∧
      euclidLp ν (responseP m J) (fun z => euclidResponseSource W (P z) label J θ e) ≤
      forceMajorant d label K A r J e.1 := by
  classical
  have hp := (responseP_gt_one hJ hm).le
  unfold euclidResponseSource forceMajorant
  apply moment_sum _ _ _ _ hp
  intro D hD
  have hDs := mem_powerset.mp hD
  apply moment_sum _ _ _ _ hp
  intro π _
  split_ifs with he
  · simp [euclidLp]
  · rw [← sum_components]
    exact moment_sum _ _ _ _ hp fun C _ =>
      source_product W θ label A P K r J hJ hm D hDs π he e C hjet hchild

end

end SigmaModel.EuclidRecursion
