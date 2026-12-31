module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S1314.Cubic.EnergyNorms
import Phi44.Proofs.S12.Average.Recurrence
public import Phi44.Proofs.S12.Average.ScaleIncrement
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-!
# Summing the conditioned increments

Step 8 (paper line 4295) combines the pointwise telescoping identity,
linearity of the conditional expectations and the geometric sum.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem fieldNorm_sum_le {I X U : Type} [Fintype U] {μ : Measure (X → ℝ)}
    (s : Finset I) (F : I → (X → ℝ) → U → ℂ)
    (hF : ∀ j ∈ s, ∀ u, MemLp (fun φ => F j φ u) 2 μ) :
    cubicFieldNorm μ (fun φ u => ∑ j ∈ s, F j φ u) ≤ ∑ j ∈ s, cubicFieldNorm μ (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cubicFieldNorm, sqNormField]
  | insert j s hj ih =>
    have hFj := hF j (Finset.mem_insert_self _ _)
    have hFs k hk := hF k (Finset.mem_insert_of_mem hk)
    have hsum (u : U) : MemLp (fun φ => ∑ k ∈ s, F k φ u) 2 μ :=
      memLp_finsetSum _ fun k hk => hFs k hk u
    simp only [Finset.sum_insert hj]
    exact (cubic_fieldNorm_add hFj hsum).trans (add_le_add_right (ih hFs) _)

private theorem fieldNorm_ae {X U : Type} [Fintype U] {μ : Measure (X → ℝ)}
    {A B : (X → ℝ) → U → ℂ} (h : ∀ u, (fun φ => A φ u) =ᵐ[μ] fun φ => B φ u) :
    cubicFieldNorm μ A = cubicFieldNorm μ B := by
  unfold cubicFieldNorm sqNormField
  congr 2
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with φ hφ
  exact Finset.sum_congr rfl fun u _ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (hφ u)

/-- Summation applies to a whole array or to a single site, by choosing
the corresponding row type. -/
public theorem conditioned_increment_sum_le (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (hb : 1 < (b : ℝ))
    {κ : ℝ} (hκ : 0 < κ) (m i n : ℕ) (hi : i ≤ m) (hn : n ≤ M)
    {U : Type} [Fintype U]
    (G : ℕ → TorusField (levelSide Q b M 0) → U → ℂ) (X : TorusField (levelSide Q b M 0) → U → ℂ)
    (δ : ℕ → ℝ) (hδ : ∀ j < m, δ j ≤ (b : ℝ) ^ κ * δ (j + 1)) (hδi : 0 ≤ δ i)
    (C : ℝ) (hC : 0 ≤ C) :
    let Ch := depthChain b Q M mass g
    let V := fun j => scaleIncrement G X j
    let μ := spinLaw b Q M mass g
    let ν := levelLaw b Q M mass g n
    (∀ j ≤ i, ∀ u, MemLp (fun φ => V j φ u) 2 μ) →
    (∀ j ≤ i, cubicFieldNorm ν (Ch.spinsToField n hn (V j)) ≤
      C * (δ j * (b : ℝ) ^ (-(4 * κ * ((n : ℝ) - j))))) →
    cubicFieldNorm ν (Ch.spinsToField n hn (G i - X)) ≤
      (C * (1 - (b : ℝ) ^ (-3 * κ))⁻¹) * (δ i * (b : ℝ) ^ (-(4 * κ * ((n : ℝ) - i)))) := by
  intro Ch V μ ν hv hrate
  let L j := Ch.spinsToField n hn (V j)
  have hl (j : ℕ) (hj : j ≤ i) (u : U) : MemLp (fun φ => L j φ u) 2 ν :=
    (cubic_spinsTo_contraction hCons b Q M mass g hg n hn _ (hv j hj u)).1
  have he (u : U) :
      (fun φ => Ch.spinsToField n hn (G i - X) φ u) =ᵐ[ν]
        fun φ => ∑ j ∈ Finset.range (i + 1), L j φ u := by
    have hh := cubic_spinsTo_sum_ae hCons b Q M mass g hg n hn (Finset.range (i + 1))
      (fun j φ => V j φ u) (fun j hj => hv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) u)
    have ht : (fun φ => ∑ j ∈ Finset.range (i + 1), V j φ u) = fun φ => G i φ u - X φ u := by
      funext φ
      change (∑ j ∈ Finset.range (i + 1), scaleIncrement G X j φ u) = _
      rw [← Finset.sum_apply, ← Finset.sum_apply]
      exact congrFun (congrFun (sum_range_gradient_increment G X i) φ) u
    exact (Filter.EventuallyEq.of_eq (congrArg (Ch.spinsTo n hn) ht.symm)).trans hh
  rw [fieldNorm_ae he]
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), cubicFieldNorm ν (L j) :=
      fieldNorm_sum_le _ L fun j hj => hl j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ ∑ j ∈ Finset.range (i + 1), C * (δ j * (b : ℝ) ^ (-(4 * κ * ((n : ℝ) - j)))) :=
      Finset.sum_le_sum fun j hj => hrate j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_increment_rates hb hκ δ m i n hi hδ hδi) hC

end Phi44.Proofs.Average
