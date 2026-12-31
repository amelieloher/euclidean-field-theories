module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Norms of the intermediate gradient terms

The block-matrix contractions and conditional Jensen inequality
yield the (L²) estimates for the two terms in line 5255.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

/-- Summing the integrated scalar squared norms gives the finite
field squared norm. -/
public theorem field_norm_sum {I J : Type*} [Fintype I] [Fintype J] {μ : Measure (I → ℝ)}
    {u : (I → ℝ) → J → ℂ} (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) :
    (sqNormField μ u).toReal = ∑ i, (sqNorm μ (fun φ => u φ i)).toReal := by
  rw [← integral_normsq_field hu,
    integral_finsetSum _ (fun i _ => OneForm.integrableNormSq (hu i))]
  exact Finset.sum_congr rfl fun i _ => (OneForm.sqNormReal (hu i)).symm

/-- A deterministic spatial operator has the same bound after
integrating in the field law. -/
public theorem field_matrix_norm_le {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq X]
    {μ : Measure (I → ℝ)} (B : Matrix Y X ℝ) (u : (I → ℝ) → X → ℂ)
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) {a : ℝ} (hB : ‖B‖ ≤ a) :
    let V (φ : I → ℝ) (y : Y) := ∑ x, (B y x : ℂ) * u φ x
    (∀ y, MemLp (fun φ => V φ y) 2 μ) ∧ (sqNormField μ V).toReal ≤ a ^ 2 * (sqNormField μ u).toReal := by
  intro V
  have hV (y : Y) : MemLp (fun φ => V φ y) 2 μ :=
    memLp_finsetSum _ fun x _ => (hu x).const_mul _
  refine ⟨hV, ?_⟩
  have hL : Integrable (fun φ => ∑ y, ‖V φ y‖ ^ 2) μ :=
    integrable_finsetSum _ fun y _ => OneForm.integrableNormSq (hV y)
  have hR : Integrable (fun φ => ∑ x, ‖u φ x‖ ^ 2) μ :=
    integrable_finsetSum _ fun x _ => OneForm.integrableNormSq (hu x)
  rw [← integral_normsq_field hV, ← integral_normsq_field hu, ← integral_const_mul]
  exact integral_mono hL (hR.const_mul (a ^ 2)) fun φ => matrix_complex_sq_le B (u φ) hB

/-- Iterated backward conditional expectation contracts the field
norm entry by entry. -/
public theorem condExpUpField_l2 (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) {X : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    ∀ (u : TorusField (C.extSide e) → X → ℂ),
      (∀ i, MemLp (fun φ => u φ i) 2 (C.extLaw e)) →
      let V := C.condExpUpField e d he u
      (∀ i, MemLp (fun φ => V φ i) 2 (C.extLaw (e + d))) ∧
        (sqNormField (C.extLaw (e + d)) V).toReal ≤ (sqNormField (C.extLaw e) u).toReal := by
  intro C u hu V
  have hV (i : X) : MemLp (fun φ => V φ i) 2 (C.extLaw (e + d)) := (condExpUp_memLp hD hCons b Q M mass g hg e d he _ (hu i)).1
  refine ⟨hV, ?_⟩
  rw [field_norm_sum hV, field_norm_sum hu]
  exact Finset.sum_le_sum fun i _ => ENNReal.toReal_mono (scalar_sqNorm_ne_top (hu i))
    (condExpUp_memLp hD hCons b Q M mass g hg e d he _ (hu i)).2

/-- The unscaled intermediate pair of Step 1 is controlled by its
input gradient norms. The first is multiplied by `ℓ_i⁻¹` in (5175). -/
public theorem transfer_input_norms (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b)
    (i d : ℕ) (hj : i + 1 + d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i + 1 + d
    1 < C.side j →
    ∀ (U : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (V : TorusField (C.side i) → TorusSite (C.side i) → ℂ),
      (∀ x, MemLp (fun φ => U φ x) 2 (C.extLaw 0)) →
      (∀ x, MemLp (fun φ => V φ x) 2 (C.extLaw (i + 1))) →
      let hj' : i + 1 + (d + 1) ≤ C.M + 1 := by change i + 1 + (d + 1) ≤ M + 1; omega
      let J₁ := C.condExpUpField (i + 1) (d + 1) hj'
        (fun ψ y => ∑ x, (C.blockSum (i + 1) (d + 1) hj' y x : ℂ) * V ψ x)
      let J₂ := C.spinsToField j hj
        (fun ψ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * U ψ x)
      (sqNormField (C.extLaw (j + 1)) J₁).toReal ≤ (sqNormField (C.extLaw (i + 1)) V).toReal ∧
      (sqNormField (C.extLaw (j + 1)) J₂).toReal ≤ (sqNormField (C.extLaw 0) U).toReal := by
  intro C j hN U V hU hV hj' J₁ J₂
  let B₁ := C.blockSum (i + 1) (d + 1) hj'
  let B₂ := C.spinBlockSum j hj
  have h₁ : ‖B₁‖ ≤ 1 := real_matrix_norm_le_one B₁ ((blockSum_gram_eq C hb i (d + 1) hj').le)
  have h₂ : ‖B₂‖ ≤ 1 := real_matrix_norm_le_one B₂ (spinBlockSum_gram_le C hb j hj hN)
  obtain ⟨hL₁, hE₁⟩ := field_matrix_norm_le B₁ V hV h₁
  obtain ⟨hL₂, hE₂⟩ := field_matrix_norm_le B₂ U hU h₂
  have hh₁ := (condExpUpField_l2 hD hCons b Q M mass g hg (i + 1) (d + 1) hj' _ hL₁).2
  have hh₂ := (condExpUpField_l2 hD hCons b Q M mass g hg 0 (j + 1) (by dsimp only [j]; omega) _ hL₂).2
  simp only [one_pow, one_mul] at hE₁ hE₂
  constructor
  · exact hh₁.trans hE₁
  · have hC {e : ℕ} (he : e = 0 + e)
        (K : TorusField (C.extSide (0 + e)) → TorusSite (C.side j) → ℂ) :
        sqNormField (C.extLaw e) (fun φ => K (castField (congrArg C.extSide he) φ)) =
          sqNormField (C.extLaw (0 + e)) K := by
      have ha : 0 + e = e := Nat.zero_add _
      generalize 0 + e = e' at he K ⊢
      subst e'
      rfl
    change (sqNormField (C.extLaw (j + 1))
      (fun φ => C.condExpUpField 0 (j + 1) _ _ (castField (C.extSide_spins j).symm φ))).toReal ≤ _
    let W := C.condExpUpField 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; dsimp only [j]; omega)
      (fun ψ y => ∑ x, (B₂ y x : ℂ) * U ψ x)
    calc
      _ = (sqNormField (C.extLaw (0 + (j + 1))) W).toReal := congrArg ENNReal.toReal (hC (Nat.zero_add _).symm W)
      _ ≤ _ := hh₂.trans hE₂

end Phi44.Proofs.TwoGrad
