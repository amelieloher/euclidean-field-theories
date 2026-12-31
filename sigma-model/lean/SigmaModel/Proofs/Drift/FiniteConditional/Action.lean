module

public import SigmaModel.Proofs.Drift.FiniteConditional.Moments
public import SigmaModel.Proofs.Drift.FiniteConditional.Chart
public import SigmaModel.Proofs.Drift.FiniteConditional.Matrix

/-! # DriftFiniteConditional, L2248–2263.
The quadratic, chart, tensor, and area terms are polynomial paths. -/

public section

open MeasureTheory Filter Finset MvPolynomial
open scoped Topology Matrix Kronecker

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

private def coordBasis {d : ℕ} {X : Type} [DecidableEq X] (i : X × Fin d) : X → Amb d :=
  Pi.single i.1 (EuclideanSpace.single i.2 1)

private theorem coordExpansion {d : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (u : X → Amb d) : (∑ i : X × Fin d, u i.1 i.2 • coordBasis i) = u := by
  classical
  funext x
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_apply, coordBasis, Pi.single_apply, smul_ite]
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u x)

private theorem tensor_expansion {d m : ℕ} {X : Type} [Fintype X]
    (F : DriftTensor d X m)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, F I w = A w) (u : X → Amb d) :
    F.diag u = ∑ I : Fin m → X, ∑ k : Fin m → Fin d,
      F I (fun a => EuclideanSpace.single (k a) 1) * ∏ a, u (I a) (k a) := by
  classical
  unfold DriftTensor.diag
  refine sum_congr rfl fun I _ => ?_
  obtain ⟨A, hA⟩ := hF I
  simp only [hA]
  have hu (a : Fin m) : (∑ i, u (I a) i • EuclideanSpace.single i 1) = u (I a) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u (I a))
  conv_lhs => rw [← funext hu]
  rw [A.map_sum]
  exact sum_congr rfl fun k _ => (A.map_smul_univ _ _).trans (mul_comm _ _)

theorem tensor_path {d m n : ℕ} {X ι : Type} [Fintype X]
    (F : ℝ → DriftTensor d X m) (u : ℝ → (ι → ℝ) → X → Amb d)
    (hF : ∀ I w, ContDiffAt ℝ n (fun t => F t I w) 0)
    (hm : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, F t I w = A w)
    (hu : ∀ x i, PolyPath n (fun t z => u t z x i)) :
    PolyPath n (fun t z => (F t).diag (u t z)) := by
  classical
  simp_rw [tensor_expansion _ (hm _) (u _ _)]
  apply PolyPath.sum
  intro I _
  apply PolyPath.sum
  intro k _
  exact (PolyPath.scalar _ (hF I _)).mul (PolyPath.prod _ _ fun a _ => hu (I a) (k a))

theorem chart_path {d m n : ℕ} {X Y ι : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : ℝ → (ι → ℝ) → X → Amb d) (v : ℝ → (ι → ℝ) → Y → Amb d)
    (hu : ∀ x i, PolyPath n (fun t z => u t z x i))
    (hv : ∀ y i, PolyPath n (fun t z => v t z y i)) :
    PolyPath n (fun t z => driftChartTerm m Q (u t z) (v t z)) := by
  let B : (X × Fin d) ⊕ (Y × Fin d) → (X → Amb d) × (Y → Amb d) :=
    Sum.elim (fun i => (coordBasis i, 0)) (fun i => (0, coordBasis i))
  obtain ⟨p, _, hp⟩ := chartTerm_polynomial m Q hQ B
  let a (t : ℝ) (z : ι → ℝ) :=
    Sum.elim (coordinates (u t z)) (coordinates (v t z))
  have he (t : ℝ) (z : ι → ℝ) :
      (∑ i, a t z i • B i) = (u t z, v t z) := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext
    · simp [a, B, coordinates, Prod.fst_sum, coordExpansion]
    · simp [a, B, coordinates, Prod.snd_sum, coordExpansion]
  have hval (t : ℝ) (z : ι → ℝ) :
      driftChartTerm m Q (u t z) (v t z) = p.eval (a t z) := by
    simpa only [he] using hp (a t z)
  simp_rw [hval]
  apply PolyPath.eval
  rintro (⟨x, i⟩ | ⟨y, i⟩)
  · exact hu x i
  · exact hv y i

theorem norm_sq_path {d n : ℕ} {ι : Type} (u : ℝ → (ι → ℝ) → Amb d)
    (hu : ∀ i, PolyPath n (fun t z => u t z i)) :
    PolyPath n (fun t z => ‖u t z‖ ^ 2) := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact PolyPath.sum _ _ fun i _ => (hu i).pow 2

theorem quadratic_path {d n : ℕ} {X ι : Type} [Fintype X]
    (K : ℝ → Matrix X X ℝ) (u : ℝ → (ι → ℝ) → X → Amb d)
    (hK : ∀ x y, ContDiffAt ℝ n (fun t => K t x y) 0)
    (hu : ∀ x i, PolyPath n (fun t z => u t z x i)) :
    PolyPath n (fun t z => driftFiniteQuadratic (K t) (u t z)) := by
  simp only [driftFiniteQuadratic, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial]
  apply PolyPath.div_const
  apply PolyPath.sum
  intro x _
  apply PolyPath.sum
  intro y _
  exact (PolyPath.scalar _ (hK x y)).mul
    (PolyPath.sum _ _ fun i _ => (hu y i).mul (hu x i))

theorem area_path {d n : ℕ} {X ι : Type} [Fintype X]
    (u : ℝ → (ι → ℝ) → X → Amb d) (hu : ∀ x i, PolyPath n (fun t z => u t z x i)) :
    PolyPath n (fun t z => driftFiniteAreaAction t (u t z)) := by
  unfold driftFiniteAreaAction
  have h₁ := PolyPath.sum Finset.univ (fun x t z => ‖u t z x‖ ^ 2)
    (fun x _ => norm_sq_path (fun t z => u t z x) (hu x))
  have h₂ : PolyPath n (fun t z => ∑ x, ‖u t z x‖ ^ 4) := by
    simpa only [← pow_mul] using
      PolyPath.sum Finset.univ (fun x t z => (‖u t z x‖ ^ 2) ^ 2)
        (fun x _ => (norm_sq_path (fun t z => u t z x) (hu x)).pow 2)
  exact (((PolyPath.scalar (fun t => t) contDiffAt_id).neg.mul h₁).div_const 2).sub
    (((PolyPath.scalar (fun t => t) contDiffAt_id).pow 2).mul h₂ |>.div_const 4)

theorem action_terms_path {d n : ℕ} {X Y ι : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (T : ℝ → DriftTensors d X)
    (hF : ∀ I w, ContDiffAt ℝ n (fun t => (T t).F I w) 0)
    (hG : ∀ I w, ContDiffAt ℝ n (fun t => (T t).G I w) 0)
    (hmF : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (T t).F I w = A w)
    (hmG : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (T t).G I w = A w)
    (u : ℝ → (ι → ℝ) → X → Amb d) (v : ℝ → (ι → ℝ) → Y → Amb d)
    (hu : ∀ x i, PolyPath n (fun t z => u t z x i))
    (hv : ∀ y i, PolyPath n (fun t z => v t z y i)) :
    PolyPath n (fun t z => (driftActionTerms Q (T t) (u t z) (v t z)).1) ∧
      PolyPath n (fun t z => (driftActionTerms Q (T t) (u t z) (v t z)).2) := by
  have h₁ := PolyPath.sum Finset.univ (fun x t z => ‖u t z x‖ ^ 2)
    (fun x _ => norm_sq_path (fun t z => u t z x) (hu x))
  have h₂ : PolyPath n (fun t z => ∑ x, ‖u t z x‖ ^ 4) := by
    simpa only [← pow_mul] using
      PolyPath.sum Finset.univ (fun x t z => (‖u t z x‖ ^ 2) ^ 2)
        (fun x _ => (norm_sq_path (fun t z => u t z x) (hu x)).pow 2)
  exact ⟨(((tensor_path _ u hF hmF hu).div_const 24).add
    (chart_path Q hQ u v hu hv)).sub (h₁.div_const 2),
    (((tensor_path _ u hG hmG hu).div_const 720).add
      (chart_path Q hQ u v hu hv)).sub (h₂.div_const 4)⟩

theorem prediction_path {d n : ℕ} {X Y ι : Type} [Fintype Y]
    (P : ℝ → Matrix X Y ℝ) (v : ℝ → (ι → ℝ) → Y → Amb d)
    (hP : ∀ x y, ContDiffAt ℝ n (fun t => P t x y) 0)
    (hv : ∀ y i, PolyPath n (fun t z => v t z y i)) (x : X) (i : Fin d) :
    PolyPath n (fun t z => prediction (P t) (v t z) x i) := by
  simp only [prediction_apply]
  exact PolyPath.sum _ _ fun y _ => (PolyPath.scalar _ (hP x y)).mul (hv y i)

end

end SigmaModel.DriftFiniteConditionalAux
