module

public import SigmaModel.Proofs.Step.Orbit.LinearArray
public import SigmaModel.Proofs.Step.Orbit.SquareHessian
public import SigmaModel.Proofs.Step.OrbitSupport.Rotation

/-! The square symmetry of the finite predictor arrays, in the old anchored coordinates
(L1864). -/

public section

namespace SigmaModel.Orbit

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted linear arrays in an arbitrary tangent direction. -/
@[expose] noncomputable def affineArray (I : Finset Lattice) (o : Lattice) (w : I → ℝ) (μ : Fin 2) :
    E →ₗ[ℝ] (I → E) where
  toFun v i := ((w i)⁻¹ * (((i : Lattice) μ - o μ : ℤ) : ℝ)) • v
  map_add' v v' := by ext i; simp [smul_add]
  map_smul' c v := by ext i; simp [smul_smul, mul_comm]

private theorem finite_linear_axes (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o d : Lattice) (S : Finset Lattice) (v : Lattice → E) :
    (∑ z ∈ S, predLinear g P o d z • v z) =
      (d 0 : ℝ) • (∑ z ∈ S, predLinear g P o ![1, 0] z • v z) +
        (d 1 : ℝ) • (∑ z ∈ S, predLinear g P o ![0, 1] z • v z) := by
  have hd (z : Lattice) : predLinear g P o d z =
      d 0 * predLinear g P o ![1, 0] z + d 1 * predLinear g P o ![0, 1] z := by
    simp [predLinear, Fin.sum_univ_two]
  simp_rw [hd, add_smul, mul_smul]
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

private theorem square_displacement (γ : Bool × Bool × Bool) (o y : Lattice) :
    turnAt γ o y - o =
      ![(if γ.2.1 then -1 else 1) * ((y - o) (if γ.1 then 1 else 0)),
        (if γ.2.2 then -1 else 1) * ((y - o) (if γ.1 then 0 else 1))] := by
  unfold turnAt
  rw [add_sub_cancel_left]
  rcases γ with ⟨a, b, c⟩
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [symMap, toLattice, toPlane, sqMap, coordInt] <;> norm_cast

theorem weighted_linear_arr (I S : Finset Lattice) (g : StepGrid)
    (P : Lattice → Lattice → ℝ) (o : Lattice) (w : I → ℝ) (v : Lattice → E)
    (γ : Bool × Bool × Bool) :
    let s₀ := ∑ z ∈ S, predLinear g P o ![1, 0] z • v z
    let s₁ := ∑ z ∈ S, predLinear g P o ![0, 1] z • v z
    (fun i : I => (w i)⁻¹ • ∑ z ∈ S, predLinear g P o (turnAt γ o i - o) z • v z) =
      affineArray I o w (if γ.1 then 1 else 0) (if γ.2.1 then -s₀ else s₀) +
      affineArray I o w (if γ.1 then 0 else 1) (if γ.2.2 then -s₁ else s₁) := by
  intro s₀ s₁
  funext i
  let d := turnAt γ o i - o
  let d₀ : ℝ := ((i : Lattice) (if γ.1 then 1 else 0) -
    o (if γ.1 then 1 else 0) : ℤ)
  let d₁ : ℝ := ((i : Lattice) (if γ.1 then 0 else 1) -
    o (if γ.1 then 0 else 1) : ℤ)
  have h₀ : (d 0 : ℝ) = if γ.2.1 then -d₀ else d₀ := by
    have he := congrArg (fun t : Lattice => (t 0 : ℝ)) (square_displacement γ o i)
    cases hγ : γ.2.1 <;> simpa [d, d₀, hγ] using he
  have h₁ : (d 1 : ℝ) = if γ.2.2 then -d₁ else d₁ := by
    have he := congrArg (fun t : Lattice => (t 1 : ℝ)) (square_displacement γ o i)
    cases hγ : γ.2.2 <;> simpa [d, d₁, hγ] using he
  have hsign (b : Bool) (k : ℝ) (s : E) :
      ((w i)⁻¹ * (if b then -k else k)) • s =
        ((w i)⁻¹ * k) • (if b then -s else s) := by
    cases b <;> simp
  change (w i)⁻¹ • (∑ z ∈ S, predLinear g P o d z • v z) =
    ((w i)⁻¹ * d₀) • (if γ.2.1 then -s₀ else s₀) +
      ((w i)⁻¹ * d₁) • (if γ.2.2 then -s₁ else s₁)
  rw [finite_linear_axes, smul_add, smul_smul, smul_smul, h₀, h₁]
  exact congrArg₂ (· + ·) (hsign γ.2.1 d₀ s₀) (hsign γ.2.2 d₁ s₁)

private theorem square_neg_displacement (γ : Bool × Bool × Bool) (o y : Lattice) :
    turnAt (γ.1, !γ.2.1, !γ.2.2) o y - o = -(turnAt γ o y - o) := by
  rw [square_displacement, square_displacement]
  rcases γ with ⟨a,b,c⟩
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp

/-- The finite linear and quadratic actions give the three Hessian cancellations for
an arbitrary common output field. -/
theorem array_hessian_cancellations {F : Type*} [AddCommGroup F] [Module ℝ F]
    (I S : Finset Lattice) (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o : Lattice) (w : I → ℝ) (v : Lattice → E)
    (B : (I → E) →ₗ[ℝ] (I → E) →ₗ[ℝ] F)
    (sym : Finset (Bool × Bool × Bool)) (hsym : sym = turnCodes ∨ sym = Finset.univ)
    (hs : ∀ a b, B a b = B b a)
    (hax : ∀ μ v, B (affineArray I o w μ v) (affineArray I o w μ v) = 0)
    (hcross : ∀ a b, B (affineArray I o w 0 a) (affineArray I o w 1 b) =
      B (affineArray I o w 0 b) (affineArray I o w 1 a)) :
    let l := fun γ (i : I) =>
      (w i)⁻¹ • ∑ z ∈ S, predLinear g P o (turnAt γ o i - o) z • v z
    let q := fun γ (i : I) =>
      (w i)⁻¹ • ∑ z ∈ S, predQuadratic g P o (turnAt γ o i - o) z • v z
    (∑ γ ∈ sym, B (l γ) (l γ)) = 0 ∧ (∑ γ ∈ sym, B (l γ) (q γ)) = 0 ∧
      (∑ γ ∈ sym, B (q γ) (l γ)) = 0 := by
  intro l q
  have hl (a b c : Bool) : l (a, !b, !c) = -l (a, b, c) := by
    funext i
    simp only [l, Pi.neg_apply]
    rw [show turnAt (a, !b, !c) o i - o = -(turnAt (a, b, c) o i - o) from
      square_neg_displacement (a, b, c) o i]
    simp only [predLinear_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]
  have hq (a b c : Bool) : q (a, !b, !c) = q (a, b, c) := by
    funext i
    simp only [q]
    rw [show turnAt (a, !b, !c) o i - o = -(turnAt (a, b, c) o i - o) from
      square_neg_displacement (a, b, c) o i]
    simp only [predQuadratic_neg]
  have hm := square_mixed_zero B l q sym hsym hl hq
  refine ⟨?_, hm, ?_⟩
  · simp only [l, weighted_linear_arr]
    exact square_linear_hessian_zero B (affineArray I o w) sym hsym hs hax hcross _ _ _ _
  · simpa only [hs (q _) (l _)] using hm

end SigmaModel.Orbit
