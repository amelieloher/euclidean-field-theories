module

public import SigmaModel.Proofs.Drift.MapRegularity.Observation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block vertices for `DriftMapRegularity`

L2252–2262 and L2343. A shape records the block offsets and colours of
the numbered slots. Only the block positions are summed over the quotient.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

noncomputable section

/-- The coarse position and the fine offset of each numbered coordinate occurrence. -/
structure BlockVertex (J : Type) (d : ℕ) where
  sites : ℕ
  arity : ℕ
  position : Fin arity → Fin sites
  offset : Fin arity → J ⊕ Unit
  color : Fin arity → Fin d

def BlockVertex.coordinate {J X Y : Type} {d : ℕ} (A : BlockVertex J d)
    (site : Y × J → X) (z : Fin A.sites → Y) (i : Fin A.arity) : (X ⊕ Y) × Fin d :=
  ((A.offset i).elim (fun k => .inl (site (z (A.position i), k)))
    (fun _ => .inr (z (A.position i))), A.color i)

def BlockVertex.eval {J X Y : Type} {d : ℕ} (A : BlockVertex J d)
    (site : Y × J → X) (z : Fin A.sites → Y) (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  ∏ i, Sum.elim u v (A.coordinate site z i).1 (A.coordinate site z i).2

/-- Tensor, observation and area choices have no dependence on the period. -/
abbrev ActionChoice (J : Type) (d m k : ℕ) :=
  (Fin m → J × Fin d) ⊕ (Fin m → (J ⊕ Unit) × Fin d) ⊕ (J × (Fin k → Fin d))

def actionVertex {J : Type} {d m k : ℕ} : ActionChoice J d m k → BlockVertex J d
  | .inl b => ⟨m, m, id, fun i => .inl (b i).1, fun i => (b i).2⟩
  | .inr (.inl b) => ⟨1, m, fun _ => 0, fun i => (b i).1, fun i => (b i).2⟩
  | .inr (.inr b) => ⟨1, k * 2, fun _ => 0, fun _ => .inl b.1,
      fun i => b.2 (finProdFinEquiv.symm i).1⟩

def blockBasis {J : Type} [DecidableEq J] {d : ℕ} (b : J × Fin d) : J → Amb d :=
  Pi.single b.1 (EuclideanSpace.single b.2 1)

private theorem block_basis_expansion {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (u : J → Amb d) : (∑ b : J × Fin d, u b.1 b.2 • blockBasis b) = u := by
  classical
  funext j
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_apply, blockBasis, Pi.single_apply, smul_ite]
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u j)

/-- Coefficients of block vertices. Only the tensor term depends on the sites. -/
def actionVertexCoeff {J X Y : Type} [Fintype J] [DecidableEq J] {d m k : ℕ}
    (ω : J → ℝ) (site : Y × J → X) (T : DriftTensor d X m) (p q : ℝ) :
    (s : ActionChoice J d m k) → (Fin (actionVertex s).sites → Y) → ℝ
  | .inl b, z => p * T (fun i => site (z i, (b i).1))
      (fun i => EuclideanSpace.single (b i).2 1)
  | .inr (.inl b), _ => blockChartJet ω m (fun i => blockBasis (b i))
  | .inr (.inr _), _ => q

private theorem tensor_basis_sum {X : Type} [Fintype X] {d m : ℕ}
    (T : DriftTensor d X m) (u : X → Amb d)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) :
    T.diag u = ∑ I : Fin m → X, ∑ k : Fin m → Fin d,
      T I (fun i => EuclideanSpace.single (k i) 1) * ∏ i, u (I i) (k i) := by
  classical
  unfold DriftTensor.diag
  apply sum_congr rfl
  intro I _
  obtain ⟨A, hA⟩ := hT I
  simp only [hA]
  have hu (i : Fin m) : (∑ j, u (I i) j • EuclideanSpace.single j 1) = u (I i) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u (I i))
  conv_lhs => rw [← funext hu]
  rw [A.map_sum]
  exact sum_congr rfl fun k _ => by rw [A.map_smul_univ, smul_eq_mul, mul_comm]

private theorem block_jet_basis_sum {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (ω : J → ℝ) (m : ℕ) (u : J ⊕ Unit → Amb d) :
    blockChartJet ω m (fun _ => u) =
      ∑ b : Fin m → (J ⊕ Unit) × Fin d,
        blockChartJet ω m (fun i => blockBasis (b i)) * ∏ i, u (b i).1 (b i).2 := by
  classical
  conv_lhs => rw [← block_basis_expansion u]
  rw [(blockChartJet ω m).map_sum]
  exact sum_congr rfl fun k _ => by rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
    mul_comm]

private theorem area_basis_sum {X : Type} [Fintype X] {d : ℕ} (u : X → Amb d) (k : ℕ) :
    (∑ x, (‖u x‖ ^ 2) ^ k) = ∑ x, ∑ b : Fin k → Fin d,
      ∏ i : Fin (k * 2), u x (b (finProdFinEquiv.symm i).1) := by
  classical
  apply sum_congr rfl
  intro x _
  rw [EuclideanSpace.real_norm_sq_eq]
  have hprod (b : Fin k → Fin d) :
      (∏ i : Fin (k * 2), u x (b (finProdFinEquiv.symm i).1)) = ∏ i, (u x (b i)) ^ 2 := by
    rw [← Equiv.prod_comp finProdFinEquiv]
    simp [Fintype.prod_prod_type]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin k) j => (u x j) ^ 2)]
  simp


private theorem tensor_vertices {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]
    {d m k : ℕ} (ω : J → ℝ) (site : Y × J ≃ X) (T : DriftTensor d X m)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) (p q : ℝ) (u : X → Amb d) (v : Y → Amb d) :
    (∑ b : Fin m → J × Fin d, ∑ z,
        actionVertexCoeff ω site T p q (Sum.inl b : ActionChoice J d m k) z *
          (actionVertex (Sum.inl b : ActionChoice J d m k)).eval site z u v) = p * T.diag u := by
  classical
  let e : ((Fin m → J × Fin d) × (Fin m → Y)) ≃ ((Fin m → X) × (Fin m → Fin d)) :=
    { toFun := fun b => (fun i => site (b.2 i, (b.1 i).1), fun i => (b.1 i).2)
      invFun := fun c => (fun i => ((site.symm (c.1 i)).2, c.2 i), fun i => (site.symm (c.1 i)).1)
      left_inv := fun b => Prod.ext (funext fun i => by simp) (funext fun i => by simp)
      right_inv := fun b => Prod.ext (funext fun i => by simp) rfl }
  rw [tensor_basis_sum T u hT, mul_sum]
  simp_rw [mul_sum, ← mul_assoc]
  have he := e.sum_comp (fun b =>
    (p * T b.1 (fun i => EuclideanSpace.single (b.2 i) 1)) * ∏ i, u (b.1 i) (b.2 i))
  simp only [Fintype.sum_prod_type] at he
  exact he

private theorem observation_vertices {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [Fintype Y] [DecidableEq X]
    {d m k : ℕ} (ω : J → ℝ) (hω : ∑ j, ω j = 1) (site : Y × J ≃ X)
    (T : DriftTensor d X m) (p q : ℝ) (u : X → Amb d) (v : Y → Amb d) :
    (∑ b : Fin m → (J ⊕ Unit) × Fin d, ∑ z,
        actionVertexCoeff ω site T p q (Sum.inr (Sum.inl b) : ActionChoice J d m k) z *
          (actionVertex (Sum.inr (Sum.inl b) : ActionChoice J d m k)).eval site z u v) =
      driftChartTerm m (fun y x => ∑ k, if site (y, k) = x then ω k else 0) u v := by
  classical
  rw [chart_term_eq_block_jets ω hω (fun y j => site (y, j))]
  simp_rw [block_jet_basis_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  let W (y : Y) := blockChartJet ω m (fun i => blockBasis (b i)) *
    ∏ i, (Sum.elim (fun j => u (site (y, j))) (fun _ => v y) (b i).1) (b i).2
  have he (z : Fin 1 → Y) :
      actionVertexCoeff ω site T p q (Sum.inr (Sum.inl b) : ActionChoice J d m k) z *
        (actionVertex (Sum.inr (Sum.inl b) : ActionChoice J d m k)).eval site z u v = W (z 0) := by
    unfold BlockVertex.eval BlockVertex.coordinate W
    congr 1
    apply prod_congr rfl
    intro i _
    cases h : (b i).1 <;> simp [actionVertex, h]
  calc
    _ = ∑ z : Fin 1 → Y, W (z 0) := sum_congr rfl fun z _ => he z
    _ = _ := (Equiv.funUnique (Fin 1) Y).sum_comp W

private theorem area_vertices {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]
    {d m k : ℕ} (ω : J → ℝ) (site : Y × J ≃ X) (T : DriftTensor d X m)
    (p q : ℝ) (u : X → Amb d) (v : Y → Amb d) :
    (∑ b : J × (Fin k → Fin d), ∑ z,
        actionVertexCoeff ω site T p q (Sum.inr (Sum.inr b) : ActionChoice J d m k) z *
          (actionVertex (Sum.inr (Sum.inr b) : ActionChoice J d m k)).eval site z u v) =
      q * ∑ x, (‖u x‖ ^ 2) ^ k := by
  classical
  let e : ((J × (Fin k → Fin d)) × (Fin 1 → Y)) ≃ X × (Fin k → Fin d) :=
    { toFun := fun b => (site (b.2 0, b.1.1), b.1.2)
      invFun := fun c => (((site.symm c.1).2, c.2), fun _ => (site.symm c.1).1)
      left_inv := fun b => Prod.ext (by simp) (funext fun i => by
        rw [Subsingleton.elim i 0]
        simp)
      right_inv := fun b => Prod.ext (by simp) rfl }
  rw [area_basis_sum u k, mul_sum]
  simp_rw [mul_sum]
  have he := e.sum_comp (fun b =>
    q * ∏ i : Fin (k * 2), u b.1 (b.2 (finProdFinEquiv.symm i).1))
  simp only [Fintype.sum_prod_type] at he ⊢
  exact he

/-- The common decomposition of the order-four and order-six action vertex sums. -/
theorem action_vertices {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [Fintype Y] [DecidableEq X]
    {d m k : ℕ} (ω : J → ℝ) (hω : ∑ j, ω j = 1) (site : Y × J ≃ X)
    (T : DriftTensor d X m) (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) (p q : ℝ) (u : X → Amb d) (v : Y → Amb d) :
    (∑ s : ActionChoice J d m k, ∑ z, actionVertexCoeff ω site T p q s z *
      (actionVertex s).eval site z u v) =
        p * T.diag u + driftChartTerm m (fun y x => ∑ j, if site (y, j) = x then ω j else 0) u v +
          q * ∑ x, (‖u x‖ ^ 2) ^ k := by
  simp only [Fintype.sum_sum_type]
  rw [tensor_vertices ω site T hT p q u v, observation_vertices ω hω site T p q u v,
    area_vertices ω site T p q u v, add_assoc]

end

end SigmaModel.DriftMapRegularity

