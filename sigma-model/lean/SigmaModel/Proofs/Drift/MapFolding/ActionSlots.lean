module

public import SigmaModel.Proofs.Drift.MapFolding.TensorSlots
public import SigmaModel.Proofs.Drift.MapFolding.BlockChartSlots

/-!
# Labelled action monomials for L2260–L2261

The tensor vertices, block observation vertices, and area vertices have
separate coefficients and labelled fine or coarse slots.
-/

public section

namespace SigmaModel.DriftMapFold

/-- A monomial in the fine and coarse tangent coordinates. -/
structure ActionMonomial (d : ℕ) (X Y : Type) where
  degree : ℕ
  site : Fin degree → (X ⊕ Y) × Fin d
  coefficient : ℝ

@[expose] noncomputable def ActionMonomial.eval {d : ℕ} {X Y : Type}
    (a : ActionMonomial d X Y) (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  a.coefficient * ∏ i, Sum.elim u v (a.site i).1 (a.site i).2

abbrev TensorSlotIndex (n d : ℕ) (X : Type) :=
  (Fin n → X) × (Fin n → Fin d)

abbrev BlockSlotIndex (n d : ℕ) (J Y : Type) :=
  Y × (Fin n → (J ⊕ Unit) × Fin d)

noncomputable def tensorMonomial {d m : ℕ} {X Y : Type}
    (T : DriftTensor d X m) (b : ℝ) (i : TensorSlotIndex m d X) :
    ActionMonomial d X Y :=
  ⟨m, fun j => (.inl (i.1 j), i.2 j), T i.1 (fun j => EuclideanSpace.single (i.2 j) 1) * b⟩

noncomputable def blockMonomial {d m : ℕ} {J X Y : Type}
    (a : (Fin m → (J ⊕ Unit) × Fin d) → ℝ) (site : Y → J → X)
    (i : BlockSlotIndex m d J Y) : ActionMonomial d X Y :=
  ⟨m, fun j => (Sum.elim (fun k => .inl (site i.1 k)) (fun _ => .inr i.1) (i.2 j).1,
    (i.2 j).2), a i.2⟩

noncomputable def areaQuadratic {d : ℕ} {X Y : Type} (a : X × Fin d) :
    ActionMonomial d X Y :=
  ⟨2, fun _ => (.inl a.1, a.2), -(1 / 2)⟩

noncomputable def areaQuartic {d : ℕ} {X Y : Type} (a : X × Fin d × Fin d) :
    ActionMonomial d X Y :=
  ⟨4, fun j => (.inl a.1, if j.val < 2 then a.2.1 else a.2.2), -(1 / 4)⟩

theorem tensorMonomial_sum {d m : ℕ} {X Y : Type} [Fintype X]
    (T : DriftTensor d X m) (b : ℝ) (u : X → Amb d) (v : Y → Amb d)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) :
    (∑ i : TensorSlotIndex m d X, (tensorMonomial T b i).eval u v) = b * T.diag u := by
  rw [tensor_diag_eq_slot_sum T u hT, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tensorMonomial, ActionMonomial.eval, Sum.elim_inl]
  rw [mul_comm (T I _) b, mul_assoc]
  rfl

theorem blockMonomial_sum {d m : ℕ} {J X Y : Type} [Fintype J] [Fintype X]
    [Fintype Y] [DecidableEq X]
    (weight : J → ℝ) (hw : (∑ j, weight j) ≠ 0) (site : Y → J → X) :
    ∃ a : (Fin m → (J ⊕ Unit) × Fin d) → ℝ,
      ∀ (u : X → Amb d) (v : Y → Amb d),
        (∑ i : BlockSlotIndex m d J Y, (blockMonomial a site i).eval u v) =
          driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v := by
  obtain ⟨A, hA⟩ := chart_term_by_fixed_block (d := d) weight hw site m
  obtain ⟨a, ha⟩ := chart_block_slot_sum A
  refine ⟨a, fun u v => ?_⟩
  rw [hA, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ha]
  simp only [ActionMonomial.eval, blockMonomial]
  refine Finset.sum_congr rfl fun k _ => congrArg (a k * ·) ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  cases (k j).1 <;> rfl

theorem areaQuadratic_sum {d : ℕ} {X Y : Type} [Fintype X]
    (u : X → Amb d) (v : Y → Amb d) :
    (∑ i : X × Fin d, (areaQuadratic i).eval u v) = -(∑ x, ‖u x‖ ^ 2) / 2 := by
  rw [area_quadratic_eq_slot_sum, Fintype.sum_prod_type]
  change (∑ x : X, ∑ j : Fin d, -(1 / 2) * ∏ _ : Fin 2, u x j) = _
  simp only [Fin.prod_univ_two, ← Finset.mul_sum]
  ring

theorem areaQuartic_sum {d : ℕ} {X Y : Type} [Fintype X]
    (u : X → Amb d) (v : Y → Amb d) :
    (∑ i : X × Fin d × Fin d, (areaQuartic i).eval u v) = -(∑ x, ‖u x‖ ^ 4) / 4 := by
  rw [area_quartic_eq_slot_sum]
  simp only [Fintype.sum_prod_type]
  change (∑ x, ∑ i, ∑ j, -(1 / 4) * ∏ k : Fin 4, u x (if k.val < 2 then i else j)) = _
  have h (x : X) (i j : Fin d) :
      (∏ k : Fin 4, u x (if k.val < 2 then i else j)) = (u x i * u x i) * (u x j * u x j) := by
    have h₀ : (0 : Fin 4).val < 2 := by decide
    have h₁ : (1 : Fin 4).val < 2 := by decide
    have h₂ : ¬ (2 : Fin 4).val < 2 := by decide
    have h₃ : ¬ (3 : Fin 4).val < 2 := by decide
    simp only [Fin.prod_univ_four, h₀, h₁, h₂, h₃, ite_true, ite_false]
    ring
  simp only [h, ← Finset.mul_sum]
  ring

abbrev FirstActionIndex (d : ℕ) (J X Y : Type) :=
  TensorSlotIndex 4 d X ⊕ (BlockSlotIndex 4 d J Y ⊕ (X × Fin d))

abbrev SecondActionIndex (d : ℕ) (J X Y : Type) :=
  TensorSlotIndex 6 d X ⊕ (BlockSlotIndex 6 d J Y ⊕ (X × Fin d × Fin d))

noncomputable def firstActionMonomial {d : ℕ} {J X Y : Type} (T : DriftTensors d X)
    (a : (Fin 4 → (J ⊕ Unit) × Fin d) → ℝ) (site : Y → J → X) :
    FirstActionIndex d J X Y → ActionMonomial d X Y :=
  Sum.elim (tensorMonomial T.F (1 / 24)) (Sum.elim (blockMonomial a site) areaQuadratic)

noncomputable def secondActionMonomial {d : ℕ} {J X Y : Type} (T : DriftTensors d X)
    (a : (Fin 6 → (J ⊕ Unit) × Fin d) → ℝ) (site : Y → J → X) :
    SecondActionIndex d J X Y → ActionMonomial d X Y :=
  Sum.elim (tensorMonomial T.G (1 / 720)) (Sum.elim (blockMonomial a site) areaQuartic)

/-- The two actions use the same labelled tensor, observation and area
vertices for every assignment of the fine and coarse fields. -/
theorem actionTerms_slot_sum {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X]
    [Fintype Y] [DecidableEq X] (weight : J → ℝ) (hw : (∑ j, weight j) ≠ 0)
    (site : Y → J → X) (T : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, T.G I w = A w) :
    ∃ a₁ a₂, ∀ (u : X → Amb d) (v : Y → Amb d),
      driftActionTerms (fun y x => ∑ k, if site y k = x then weight k else 0) T u v =
        (∑ i, (firstActionMonomial T a₁ site i).eval u v,
          ∑ i, (secondActionMonomial T a₂ site i).eval u v) := by
  obtain ⟨a₁, ha₁⟩ := blockMonomial_sum (d := d) (m := 4) weight hw site
  obtain ⟨a₂, ha₂⟩ := blockMonomial_sum (d := d) (m := 6) weight hw site
  refine ⟨a₁, a₂, fun u v => Prod.ext ?_ ?_⟩
  · simp only [driftActionTerms, Fintype.sum_sum_type, firstActionMonomial, Sum.elim_inl,
      Sum.elim_inr, tensorMonomial_sum T.F _ u v hF, ha₁, areaQuadratic_sum]
    ring
  · simp only [driftActionTerms, Fintype.sum_sum_type, secondActionMonomial, Sum.elim_inl,
      Sum.elim_inr, tensorMonomial_sum T.G _ u v hG, ha₂, areaQuartic_sum]
    ring

end SigmaModel.DriftMapFold
