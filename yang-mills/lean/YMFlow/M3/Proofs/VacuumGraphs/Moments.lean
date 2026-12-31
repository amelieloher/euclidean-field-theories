module

public import YMFlow.M3.Proofs.VacuumGraphs.Wick
public import YMFlow.M3.Proofs.VacuumGraphs.GraphSum

/-!
# The graph sum is a Gaussian expectation

For the vertex polynomials `vpoly vx κ d z = Σ_is vx κ d is ∏_t z(is t)` and `Q₁ = Σ_{B1} vpoly/d!`,
`Q₂ = Σ_{B2} vpoly/d!`: under `N(0, S)`, `S` positive semidefinite, `E[vpoly] = mom1`, `E[vpoly·vpoly'] = mom2`
(Wick's rule `wick`), and `E[Q₂ - Q₁²/2] = absGraphSum vx S` (`expect_eq_absGraphSum`; the odd moments of `B1`
vanish, `pairSum_odd`, and `absGraphSum_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory ProbabilityTheory Finset YMFlow.Lib.Gaussian

variable {σ : Type} [Fintype σ] [DecidableEq σ] (vx : VKind → (d : ℕ) → (Fin d → σ) → ℝ)

/-- The vertex polynomial `Σ_is vx κ d is ∏_t z(is t)`. -/
def vpoly (κ : VKind) (d : ℕ) (z : EuclideanSpace ℝ σ) : ℝ := ∑ is : Fin d → σ, vx κ d is * ∏ t, z (is t)

/-- `Y₁ = Σ_{B1} vpoly/d!`. -/
def Q1 (z : EuclideanSpace ℝ σ) : ℝ := ∑ a : Fin 4, vpoly vx (B1 a).1 (B1 a).2 z / (B1 a).2.factorial

/-- `Y₂ = Σ_{B2} vpoly/d!`. -/
def Q2 (z : EuclideanSpace ℝ σ) : ℝ := ∑ a : Fin 5, vpoly vx (B2 a).1 (B2 a).2 z / (B2 a).2.factorial

variable (S : Matrix σ σ ℝ)

theorem integrable_mono {m : ℕ} (is : Fin m → σ) :
    Integrable (fun z : EuclideanSpace ℝ σ => ∏ t, z (is t)) (multivariateGaussian 0 S) := by
  have h := integrable_evA S 0 (monoP is)
  rwa [show evA 0 (monoP is) = fun z => ∏ t, z (is t) from funext (evA_monoP is)] at h

theorem integrable_vpoly (κ : VKind) (d : ℕ) : Integrable (vpoly vx κ d) (multivariateGaussian 0 S) :=
  integrable_finsetSum _ fun is _ => (integrable_mono S is).const_mul _

omit [DecidableEq σ] in
theorem vpoly_mul (κ : VKind) (d : ℕ) (κ' : VKind) (d' : ℕ) (z : EuclideanSpace ℝ σ) :
    vpoly vx κ d z * vpoly vx κ' d' z = ∑ is : Fin d → σ, ∑ js : Fin d' → σ,
      vx κ d is * vx κ' d' js * ∏ t, z (Fin.append is js t) := by
  unfold vpoly
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun is _ => Finset.sum_congr rfl fun js _ => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

theorem integrable_vpoly_mul (κ : VKind) (d : ℕ) (κ' : VKind) (d' : ℕ) :
    Integrable (fun z => vpoly vx κ d z * vpoly vx κ' d' z) (multivariateGaussian 0 S) := by
  simp_rw [vpoly_mul]
  exact integrable_finsetSum _ fun is _ => integrable_finsetSum _ fun js _ =>
    (integrable_mono S _).const_mul _

variable {S}

theorem integral_vpoly (hS : S.PosSemidef) (κ : VKind) (d : ℕ) :
    ∫ z, vpoly vx κ d z ∂(multivariateGaussian 0 S) = mom1 vx (fun a b => S a b) κ d := by
  unfold vpoly mom1
  rw [integral_finsetSum _ fun is _ => (integrable_mono S is).const_mul _]
  refine Finset.sum_congr rfl fun is _ => ?_
  rw [integral_const_mul, wick S hS is]

theorem integral_vpoly_mul (hS : S.PosSemidef) (κ : VKind) (d : ℕ) (κ' : VKind) (d' : ℕ) :
    ∫ z, vpoly vx κ d z * vpoly vx κ' d' z ∂(multivariateGaussian 0 S) =
      mom2 vx (fun a b => S a b) κ d κ' d' := by
  simp_rw [vpoly_mul]
  unfold mom2
  rw [integral_finsetSum _ fun is _ => integrable_finsetSum _ fun js _ => (integrable_mono S _).const_mul _]
  refine Finset.sum_congr rfl fun is _ => ?_
  rw [integral_finsetSum _ fun js _ => (integrable_mono S _).const_mul _]
  refine Finset.sum_congr rfl fun js _ => ?_
  rw [integral_const_mul, wick S hS]

omit [DecidableEq σ] in
theorem mom1_B1 (C : σ → σ → ℝ) (a : Fin 4) : mom1 vx C (B1 a).1 (B1 a).2 = 0 := by
  unfold mom1
  refine sum_eq_zero fun is _ => ?_
  rw [pairSum_odd ?_ C is, mul_zero]
  fin_cases a <;> simp [B1, Nat.even_iff]

omit [DecidableEq σ] in
theorem Q1_sq (z : EuclideanSpace ℝ σ) : Q1 vx z ^ 2 = ∑ a : Fin 4, ∑ b : Fin 4,
    vpoly vx (B1 a).1 (B1 a).2 z * vpoly vx (B1 b).1 (B1 b).2 z / ((B1 a).2.factorial * (B1 b).2.factorial) := by
  unfold Q1
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [div_mul_div_comm]

theorem integral_Q2 (hS : S.PosSemidef) :
    ∫ z, Q2 vx z ∂(multivariateGaussian 0 S) = ∑ a : Fin 5,
      mom1 vx (fun a b => S a b) (B2 a).1 (B2 a).2 / (B2 a).2.factorial := by
  unfold Q2
  rw [integral_finsetSum _ fun a _ => (integrable_vpoly vx S _ _).div_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_div, integral_vpoly vx hS]

theorem integral_Q1_sq (hS : S.PosSemidef) :
    ∫ z, Q1 vx z ^ 2 ∂(multivariateGaussian 0 S) = ∑ a : Fin 4, ∑ b : Fin 4,
      mom2 vx (fun a b => S a b) (B1 a).1 (B1 a).2 (B1 b).1 (B1 b).2 /
        ((B1 a).2.factorial * (B1 b).2.factorial) := by
  simp_rw [Q1_sq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_vpoly_mul vx S _ _ _ _).div_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (integrable_vpoly_mul vx S _ _ _ _).div_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_div, integral_vpoly_mul vx hS]

/-- **`E[Y₂ - Y₁²/2]` is the sum of the vacuum graphs** of order `β⁻¹` for the line `S`. -/
theorem expect_eq_absGraphSum (hS : S.PosSemidef) (hSym : ∀ i j, S i j = S j i) :
    ∫ z, (Q2 vx z - Q1 vx z ^ 2 / 2) ∂(multivariateGaussian 0 S) = absGraphSum vx (fun a b => S a b) := by
  have i2 : Integrable (Q2 vx) (multivariateGaussian 0 S) :=
    integrable_finsetSum _ fun a _ => (integrable_vpoly vx S _ _).div_const _
  have i1 : Integrable (fun z => Q1 vx z ^ 2) (multivariateGaussian 0 S) := by
    simp_rw [Q1_sq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_vpoly_mul vx S _ _ _ _).div_const _
  rw [integral_sub i2 (i1.div_const _), integral_div, integral_Q2 vx hS, integral_Q1_sq vx hS,
    absGraphSum_eq vx _ hSym]
  simp only [mom1_B1, mul_zero, sub_zero]
  rw [Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end YMFlow.M3.Proofs.VacuumGraphs
