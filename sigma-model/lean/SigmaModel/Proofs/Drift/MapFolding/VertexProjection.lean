module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Drift.MapFolding.FiniteVertexFibers
public import SigmaModel.Proofs.Drift.MapFolding.ActionSlots

/-!
# Projection of anchored vertex coefficients at L2435

For a fixed period, the first position and projected slot tuple form
a finite index for the Gaussian polynomial. Absolute summability
permits grouping the coefficients by their projected tuple.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

@[expose] def projectedSlot {d : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y) (a : Y) :
    DriftVertexSlot d → (X ⊕ Y) × Fin d :=
  Sum.elim (fun x => (.inl (P.proj (g.mat *ᵥ Q.lift a + x.1)), x.2))
    (fun y => (.inr (a + Q.proj y.1), y.2))

@[expose] noncomputable def projectedCoefficient {d n : ℕ} {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (a : Y)
    (J : Fin n → (X ⊕ Y) × Fin d) : ℝ :=
  ∑' x : {x : Fin n → DriftVertexSlot d // projectedSlot g P Q a ∘ x = J}, b x.val

@[expose] noncomputable def projectedVertex {d n : ℕ} {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (x : Y × (Fin n → (X ⊕ Y) × Fin d)) :
    ActionMonomial d X Y :=
  ⟨n, x.2, projectedCoefficient g P Q b x.1 x.2⟩

theorem vertex_sum_projected {d n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (hb : Summable fun x => |b x|)
    (u : X → Amb d) (v : Y → Amb d) :
    (∑ a : Y, ∑' J, b J * ∏ i, (J i).elim
        (fun x => u (P.proj (g.mat *ᵥ Q.lift a + x.1)) x.2)
        (fun y => v (a + Q.proj y.1) y.2)) =
      ∑ x, (projectedVertex g P Q b x).eval u v := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  let p (J : Fin n → DriftVertexSlot d) := projectedSlot g P Q a ∘ J
  let H (J : Fin n → (X ⊕ Y) × Fin d) := ∏ i, Sum.elim u v (J i).1 (J i).2
  have h := sum_projected_coefficients p b hb H
  change _ = ∑ J, (∑' x : p ⁻¹' ({J} : Set (Fin n → (X ⊕ Y) × Fin d)), b x.val) * H J
  rw [h]
  refine tsum_congr fun J => congrArg (b J * ·) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hJ : J i <;> simp [p, projectedSlot, hJ]

end SigmaModel.DriftMapFold
