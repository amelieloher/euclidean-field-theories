module

public import SigmaModel.Proofs.Exp.ResidualTerms.SupportAlgebra
public import SigmaModel.Proofs.Exp.ResidualTerms.Literal
import SigmaModel.Proofs.Exp.ResidualTerms.Neumann

/-!
# The connected-support property of the literal residual series (L1621–L1625)

All matrix products preserve the connected support of their coefficients.
After summation, an exponent with disconnected raw visited blocks is zero.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical MeasureTheory
open scoped Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (G : SimpleGraph I) (block : J → I) {n : ℕ}

theorem Supported.inverse_mul {U A : Finset I → Matrix J J ℝ}
    (hU : Supported G block U) (hA : Supported G block A)
    (hunit : ∀ R, IsUnit (1 + U R))
    (hs : ∀ R i j, Summable fun k : ℕ => ((-U R) ^ k * A R) i j) :
    Supported G block (fun R => (1 + U R)⁻¹ * A R) := by
  have h := Supported.tsum G block (fun k : ℕ => fun R => (-U R) ^ k * A R)
    hs (fun k => ((hU.neg G block).pow G block k).mul G block hA)
  have he (R : Finset I) := inverse_mul_series (U R) (A R) (hunit R) (hs R)
  have heq : (fun R => (1 + U R)⁻¹ * A R) =
      fun R i j => ∑' k : ℕ, ((-U R) ^ k * A R) i j := funext he
  rwa [heq]

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem Supported.integral {V : Type*} [MeasurableSpace V] (μ : Measure V)
    (F : V → Finset I → Matrix J J ℝ)
    (hf : ∀ R i j, Integrable (fun v => F v R i j) μ)
    (hF : ∀ᵐ v ∂μ, Supported G block (F v)) :
    Supported G block (fun R i j => ∫ v, F v R i j ∂μ) := by
  intro i j P hP
  unfold coefficient
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum P.powerset (fun R _ => (hf R i j).const_mul _)]
  apply integral_eq_zero_of_ae
  exact hF.mono fun v hv => hv i j P hP

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem chord_supported {A : Finset I → Matrix J J ℝ}
    (hA : Supported G block A) (T : J → Sph n) :
    Supported G block (fun R => chordMat (A R) T) := by
  have h := hA.entry_mul G block (fun i j => -‖(T i : Amb n) - T j‖ ^ 2 / 2)
  have he : (fun R => chordMat (A R) T) =
      (fun R => Matrix.of fun i j => (-‖(T i : Amb n) - T j‖ ^ 2 / 2) * A R i j) := by
    funext R
    ext i j
    unfold chordMat
    simp only [Matrix.of_apply]
    ring
  rw [he]
  exact h

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem tangent_supported {A : Finset I → Matrix J J ℝ}
    (hA : Supported G block A) (T : J → Sph n) (z : J → Amb n) :
    Supported G block (fun R => tangentEntry (A R) T z) := by
  have h := hA.entry_mul G block (fun i j => inner ℝ (tang (T i : Amb n) (T j)) (z i))
  have he : (fun R => tangentEntry (A R) T z) =
      (fun R => Matrix.of fun i j => inner ℝ (tang (T i : Amb n) (T j)) (z i) * A R i j) := by
    funext R
    ext i j
    simp [tangentEntry, real_inner_smul_left, mul_comm]
  rw [he]
  exact h

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem direct_supported {A : Finset I → Matrix J J ℝ}
    (hA : Supported G block A) (z : J → Amb n) :
    Supported G block (fun R => directEntry (A R) z) := by
  have h := hA.entry_mul G block (fun i j => inner ℝ (z i) (z j))
  have he : (fun R => directEntry (A R) z) =
      (fun R => Matrix.of fun i j => inner ℝ (z i) (z j) * A R i j) := by
    funext R
    ext i j
    simp [directEntry, mul_comm]
  rw [he]
  exact h

private theorem scalar0_supported {U : ℝ → Finset I → Matrix J J ℝ}
    (hU : Supported G block (U 0)) (k : ℕ) :
    Supported G block (fun R => scalar0 (fun v => U v R) k) :=
  (hU.pow G block (k + 1)).smul G block _

private theorem scalar1_supported {C U : ℝ → Finset I → Matrix J J ℝ}
    (hC : ∀ v, Supported G block (C v)) (hU : ∀ v, Supported G block (U v))
    (v : ℝ) (k : ℕ) :
    Supported G block (fun R => scalar1 (fun v => C v R) (fun v => U v R) v k) :=
  (hC v).mul G block (((hU v).neg G block).pow G block (k + 1))

private theorem trace_supported {H A C : Finset I → Matrix J J ℝ}
    (hH : Supported G block H) (hA : Supported G block A) (hC : Supported G block C)
    (T : J → Sph n) (k : ℕ) :
    Supported G block (fun R => traceDifference (H R) (A R) (C R) T k) :=
  (((hC.mul G block (chord_supported G block hH T)).pow G block (k + 1)).sub G block
    ((hC.mul G block (chord_supported G block hA T)).pow G block (k + 1))).smul G block _

private theorem tangent_difference_supported {H A C : Finset I → Matrix J J ℝ}
    (hH : Supported G block H) (hA : Supported G block A) (hC : Supported G block C)
    (T : J → Sph n) (z : J → Amb n) (k : ℕ) :
    Supported G block (fun R => tangentDifference (H R) (A R) (C R) T z k) := by
  have hD := tangent_supported G block hH T z
  have hD' := tangent_supported G block hA T z
  have hN := chord_supported G block hH T
  have hN' := chord_supported G block hA T
  have hF := ((hC.mul G block hN).neg G block).pow G block k
  have hF' := ((hC.mul G block hN').neg G block).pow G block k
  exact ((hD.mul G block (hF.mul G block hC)).mul G block (hD.transpose G block)).sub G block
    ((hD'.mul G block (hF'.mul G block hC)).mul G block (hD'.transpose G block))

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem no_full_support (hG : ¬ G.Connected) (i j : J) :
    ¬ LinkSupport G block i j Finset.univ := by
  intro h
  rcases h with ⟨he, _⟩ | ⟨_, _, hc⟩
  · have : block i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
    rw [he] at this
    exact Finset.notMem_empty _ this
  · apply hG
    let f : G.induce (Finset.univ : Finset I) →g G := ⟨Subtype.val, fun h => h⟩
    exact hc.map f (fun x => ⟨⟨x, Finset.mem_univ x⟩, rfl⟩)

omit [DecidableEq J] in
private theorem coefficient_rowSum {F : Finset I → Matrix J J ℝ}
    (hF : Supported G block F) (hG : ¬ G.Connected) (i : J) :
    coefficient (fun R => ∑ j, F R i j) Finset.univ = 0 := by
  unfold coefficient
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hF i j Finset.univ (no_full_support G block hG i j)

omit [Fintype I] in
private theorem coeff_sub (f g : Finset I → ℝ) (P : Finset I) :
    coefficient (fun R => f R - g R) P = coefficient f P - coefficient g P := by
  unfold coefficient
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- The residual coefficient at a disconnected full raw support is zero. -/
theorem residualAt_disconnected {H A : Finset I → Matrix J J ℝ} {C U : ℝ → Finset I → Matrix J J ℝ}
    (hG : ¬ G.Connected) (hH : Supported G block H) (hA : Supported G block A)
    (hC : ∀ v, Supported G block (C v)) (hU : ∀ v, Supported G block (U v))
    (b : ℝ) (T : J → Sph n) (ξ μ : J → Amb n)
    (hs₀ : ∀ R i j, Summable fun k => scalar0 (fun v => U v R) k i j)
    (hs₁ : ∀ R i j, Summable fun k =>
      ∫ v in Set.Ioi (0 : ℝ), scalar1 (fun v => C v R) (fun v => U v R) v k i j)
    (hInt : ∀ k R i j, IntegrableOn (fun v => scalar1 (fun v => C v R) (fun v => U v R) v k i j)
      (Set.Ioi 0))
    (ht : ∀ R i j, Summable fun k => traceDifference (H R) (A R) (C 0 R) T k i j)
    (hx : ∀ R i j, Summable fun k => tangentDifference (H R) (A R) (C 0 R) T ξ k i j)
    (hm : ∀ R i j, Summable fun k => tangentDifference (H R) (A R) (C 0 R) T μ k i j)
    (i : J) :
    coefficient (fun R => residualAt b (fun v => C v R) (fun v => U v R) (H R) (A R) T ξ μ i)
      Finset.univ = 0 := by
  have h₀ := Supported.tsum G block (fun k : ℕ => fun R => scalar0 (fun v => U v R) k)
    hs₀ (fun k => scalar0_supported G block (hU 0) k)
  have h₁ := Supported.tsum G block
    (fun k : ℕ => fun R i j => ∫ v in Set.Ioi (0 : ℝ),
      scalar1 (fun v => C v R) (fun v => U v R) v k i j)
    hs₁ (fun k => Supported.integral G block _ _ (hInt k)
      (Filter.Eventually.of_forall fun v => scalar1_supported G block hC hU v k))
  have htr := Supported.tsum G block (fun k : ℕ => fun R => traceDifference (H R) (A R) (C 0 R) T k)
    ht (fun k => trace_supported G block hH hA (hC 0) T k)
  have hEP (z : J → Amb n)
      (hz : ∀ R i j, Summable fun k => tangentDifference (H R) (A R) (C 0 R) T z k i j) :
      coefficient (fun R => residualEndpoint b (H R) (A R) (C 0 R) T z i) Finset.univ = 0 := by
    have hd := direct_supported G block (hH.sub G block hA) z
    have htan := Supported.tsum G block
      (fun k : ℕ => fun R => tangentDifference (H R) (A R) (C 0 R) T z k)
      hz (fun k => tangent_difference_supported G block hH hA (hC 0) T z k)
    have he (R : Finset I) :
        (∑' k : ℕ, ∑ j, tangentDifference (H R) (A R) (C 0 R) T z k i j) =
          ∑ j, ∑' k : ℕ, tangentDifference (H R) (A R) (C 0 R) T z k i j :=
      Summable.tsum_finsetSum fun j _ => hz R i j
    unfold residualEndpoint
    simp_rw [he, coeff_sub, coefficient_smul]
    rw [coefficient_rowSum G block hd hG, coefficient_rowSum G block htan hG]
    ring
  unfold residualAt
  simp_rw [coefficient_add, coeff_sub, coefficient_smul]
  rw [coefficient_add]
  rw [h₀ i i _ (no_full_support G block hG i i), h₁ i i _ (no_full_support G block hG i i),
    htr i i _ (no_full_support G block hG i i), hEP ξ hx, hEP μ hm]
  ring

end SigmaModel.ResidualWalks

