module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Proofs.Fe.Poly

public section

namespace YMFlow.M1.Fe

open YMFlow

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The coordinates `⟨t_a, A_e⟩` of a fine field at the links outside the tree. -/
@[expose] noncomputable def aco (A : Field (Torus Lf) (Lie N)) : FreeT b Lf × LieIdx N → ℝ :=
  fun p => inner ℝ (lieBasis N p.2) (A p.1.1)

/-- The coordinates `⟨t_a, B_f⟩` of a coarse field. -/
@[expose] noncomputable def bco (B : Field (Torus Lc) (Lie N)) : Link (Torus Lc) × LieIdx N → ℝ :=
  fun q => inner ℝ (lieBasis N q.2) (B q.1)

/-- The matrix of `J^Λ` on the coordinates. -/
@[expose] noncomputable def Jmat (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ) :
    FreeT b Lf × LieIdx N → Link (Torus Lc) × LieIdx N → ℝ :=
  fun p q => if p.2 = q.2 then jm p.1.1 q.1 else 0

theorem val_eq (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    (LocalVar.val A B : LocalVar b Lc Lf N → ℝ) = Sum.elim (aco A) (bco B) := by
  funext v; rcases v with p | q <;> rfl

theorem Jmat_sum (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ) (B : Field (Torus Lc) (Lie N))
    (p : FreeT b Lf × LieIdx N) :
    ∑ q, Jmat (b := b) (N := N) jm p q * bco B q =
      inner ℝ (lieBasis N p.2) (∑ f, jm p.1.1 f • B f) := by
  classical
  rw [Fintype.sum_prod_type, inner_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [inner_smul_right]
  simp [Jmat, bco, Finset.sum_ite_eq]

theorem aco_path (A JB Z : Field (Torus Lf) (Lie N)) (θ s : ℝ) (p : FreeT b Lf × LieIdx N) :
    aco (θ • A + (1 - θ) • JB + s • Z) p = θ * aco A p + (1 - θ) * aco JB p + s * aco Z p := by
  simp [aco, inner_add_right, inner_smul_right]

end YMFlow.M1.Fe
