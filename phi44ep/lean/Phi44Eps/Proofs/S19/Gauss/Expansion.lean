module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Mathlib.Tactic.Linarith

/-!
# The expansion of `u'`

Paper `paper/phi44eps.tex`, e.upper.vprime and e.upper.uprime (lines 8322–8335). For a matrix `S` on the values, `IsShiftedResolvent B μ S f w` says that `w = (S - 𝓛)⁻¹ f` in `L²(μ)`, in the form of
`SiteMatrixResolvent.Stmt`. If `v' = (1 - 𝓛)⁻¹ (S v̄ + v' - S v' - K q)`, with a vector `v̄` that is not random and a matrix `K` that commutes with `S`, then `v̄ - v' = K (S - 𝓛)⁻¹ q`; and if `G K = 1 - S`, then
`G v' - q = G v̄ - 𝒯 q`, `𝒯 = 1 + (1 - S)(S - 𝓛)⁻¹`.
-/

public section

open MeasureTheory
open scoped Matrix InnerProductSpace

namespace Phi44Eps.Proofs.GaussReduction

variable {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `w = (S - 𝓛)⁻¹ f`. -/
@[expose] def IsShiftedResolvent (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (S : Matrix Y Y ℝ) (f w : Y → Lp ℝ 2 μ) : Prop := ∀ x, w x = diffusionResolvent B μ 1 (f x + w x - ∑ y, S x y • w y)

variable {B : Matrix X X ℝ} {μ : Measure (X → ℝ)} {S : Matrix Y Y ℝ}

omit [DecidableEq Y] in
theorem IsShiftedResolvent.add {f g w z : Y → Lp ℝ 2 μ} (h1 : IsShiftedResolvent B μ S f w) (h2 : IsShiftedResolvent B μ S g z) : IsShiftedResolvent B μ S (fun x => f x + g x) fun x => w x + z x := by
  intro x
  have e : f x + g x + (w x + z x) - ∑ y, S x y • (w y + z y) = (f x + w x - ∑ y, S x y • w y) + (g x + z x - ∑ y, S x y • z y) := by
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  rw [e, ← Semigroup.resolventCLM_apply, map_add, Semigroup.resolventCLM_apply, Semigroup.resolventCLM_apply, ← h1 x, ← h2 x]

omit [DecidableEq Y] in
/-- `(S - 𝓛)⁻¹` commutes with the matrices that commute with `S`. -/
theorem IsShiftedResolvent.mul {K : Matrix Y Y ℝ} (hK : K * S = S * K) {f w : Y → Lp ℝ 2 μ} (h : IsShiftedResolvent B μ S f w) :
    IsShiftedResolvent B μ S (fun x => ∑ y, K x y • f y) fun x => ∑ y, K x y • w y := by
  intro x
  have e1 (A A' : Matrix Y Y ℝ) (g : Y → Lp ℝ 2 μ) (x : Y) : ∑ y, A x y • ∑ z, A' y z • g z = ∑ z, (A * A') x z • g z := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  have e : ∑ y, K x y • f y + ∑ y, K x y • w y - ∑ y, S x y • ∑ z, K y z • w z = ∑ y, K x y • (f y + w y - ∑ z, S y z • w z) := by
    rw [e1, ← hK, ← e1]
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e, ← Semigroup.resolventCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Semigroup.resolventCLM_apply, ← h y]

open Phi44Eps.Proofs.Semigroup (resolventCLM) in
open ResolventForm in
/-- The resolvent preserves the constants. (The private lemma of `Foundations/Resolvent/Contraction`.) -/
theorem resolvent_const [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) (c : ℝ) : diffusionResolvent B μ 1 (Lp.const 2 μ c) = Lp.const 2 μ c := by
  let g : Lp ℝ 2 μ := Lp.const 2 μ c
  have h₁ := Submodule.sub_mem _ (const_mem hμ B c) (flux_mem (B := B) one_pos g)
  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, zero_sub] at h₁
  have h₂ := flux_inner (B := B) (κ := 1) g h₁
  rw [inner_neg_right, one_mul] at h₂
  have h₃ : 0 ≤ ⟪flux B μ 1 g, flux B μ 1 g⟫_ℝ := real_inner_self_nonneg
  have h₄ : 0 ≤ ⟪g - resolventCLM B μ 1 g, g - resolventCLM B μ 1 g⟫_ℝ := real_inner_self_nonneg
  have h₅ : ⟪g - resolventCLM B μ 1 g, g - resolventCLM B μ 1 g⟫_ℝ = 0 := le_antisymm (by linarith only [h₂, h₃]) h₄
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h₅)).symm

/-- **The expansion of `v'` and `u'`** (e.upper.vprime, e.upper.uprime). -/
theorem expansion [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) {K G : Matrix Y Y ℝ} (hK : K * S = S * K) (hG : G * K = 1 - S)
    (huniq : ∀ f w w' : Y → Lp ℝ 2 μ, IsShiftedResolvent B μ S f w → IsShiftedResolvent B μ S f w' → w = w') {vb : Y → ℝ} {v' q w : Y → Lp ℝ 2 μ}
    (h : ∀ x, v' x = diffusionResolvent B μ 1 (Lp.const 2 μ ((S *ᵥ vb) x) + v' x - ∑ y, S x y • v' y - ∑ y, K x y • q y)) (hw : IsShiftedResolvent B μ S q w) :
    (∀ x, Lp.const 2 μ (vb x) - v' x = ∑ y, K x y • w y) ∧ ∀ x, ∑ y, G x y • v' y - q x = Lp.const 2 μ ((G *ᵥ vb) x) - (q x + w x - ∑ y, S x y • w y) := by
  have hc (A : Matrix Y Y ℝ) (x : Y) : Lp.const 2 μ ((A *ᵥ vb) x) = ∑ y, A x y • Lp.const 2 μ (vb y) := by
    let L : ℝ →ₗ[ℝ] Lp ℝ 2 μ := Lp.constₗ 2 μ ℝ
    change L (∑ y, A x y • vb y) = ∑ y, A x y • L (vb y)
    simp only [map_sum, map_smul]
  have h1 : (fun x => Lp.const 2 μ (vb x) - v' x) = fun x => ∑ y, K x y • w y := by
    refine huniq (fun x => ∑ y, K x y • q y) _ _ (fun x => ?_) (hw.mul hK)
    have e : ∑ y, K x y • q y + (Lp.const 2 μ (vb x) - v' x) - ∑ y, S x y • (Lp.const 2 μ (vb y) - v' y) =
        Lp.const 2 μ (vb x) - (Lp.const 2 μ ((S *ᵥ vb) x) + v' x - ∑ y, S x y • v' y - ∑ y, K x y • q y) := by
      rw [hc]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [e, ← Semigroup.resolventCLM_apply, map_sub, Semigroup.resolventCLM_apply, Semigroup.resolventCLM_apply, ← h x, resolvent_const hμ]
  have h2 (x : Y) : Lp.const 2 μ (vb x) - v' x = ∑ y, K x y • w y := congrFun h1 x
  refine ⟨h2, fun x => ?_⟩
  have h3 (y : Y) : v' y = Lp.const 2 μ (vb y) - ∑ z, K y z • w z := by rw [← h2, sub_sub_cancel]
  have e1 : ∑ y, G x y • ∑ z, K y z • w z = w x - ∑ y, S x y • w y := by
    calc _ = ∑ z, (G * K) x z • w z := by
          simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
          exact Finset.sum_comm
      _ = _ := by simp only [hG, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hc]
  simp only [h3, smul_sub, Finset.sum_sub_distrib]
  rw [e1]
  abel

end Phi44Eps.Proofs.GaussReduction
