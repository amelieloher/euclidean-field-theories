module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ConditionalMatrix
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-!
# Averaging the three terms of the shorter corrector

The expansion at line 5309 separates the block Gram defect, the
deterministic profile approximation, and the centered corrector.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem projected_split_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e d : ℕ)
    (he : e + d ≤ M + 1) {X Y : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    ∀ (A : Matrix Y X ℝ) (m : ℂ) (U V W H : TorusField (C.extSide e) → X → ℂ),
      (∀ x, MemLp (fun φ => U φ x) 2 μ) → (∀ x, MemLp (fun φ => V φ x) 2 μ) →
      (∀ x, MemLp (fun φ => W φ x) 2 μ) → (∀ x, MemLp (fun φ => H φ x) 2 μ) →
      (∀ φ x, U φ x = m * V φ x + m * W φ x + H φ x) →
      let P (F : TorusField (C.extSide e) → X → ℂ) :=
        C.condExpUpField e d he (fun φ y => ∑ x, (A y x : ℂ) * F φ x)
      ∀ y, (fun φ => P U φ y) =ᵐ[C.extLaw (e + d)]
        fun φ => m * P V φ y + m * P W φ y + P H φ y := by
  intro C μ A m U V W H hU hV hW hH hsplit P y
  let G (F : TorusField (C.extSide e) → X → ℂ) (φ : TorusField (C.extSide e)) :=
    ∑ x, (A y x : ℂ) * F φ x
  have hG (F) (hF : ∀ x, MemLp (fun φ => F φ x) 2 μ) : MemLp (G F) 2 μ :=
    memLp_finsetSum _ fun x _ => (hF x).const_mul _
  have geq (φ : TorusField (C.extSide e)) : G U φ = m * G V φ + m * G W φ + G H φ := by
    simp only [G, hsplit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [show (∑ x, (A y x : ℂ) * (m * V φ x)) = ∑ x, m * ((A y x : ℂ) * V φ x) from
      Finset.sum_congr rfl fun x _ => by ring,
      show (∑ x, (A y x : ℂ) * (m * W φ x)) = ∑ x, m * ((A y x : ℂ) * W φ x) from
      Finset.sum_congr rfl fun x _ => by ring]
  have hP (F) (hF : ∀ x, MemLp (fun φ => F φ x) 2 μ) :=
    condExpUp_ae_posterior hD hCons b Q M mass g hg e d he (G F) (hG F hF)
  filter_upwards [hP U hU, hP V hV, hP W hW, hP H hH] with φ h₀ h₁ h₂ h₃
  change C.condExpUp e d he (G U) φ = m * C.condExpUp e d he (G V) φ +
    m * C.condExpUp e d he (G W) φ + C.condExpUp e d he (G H) φ
  rw [h₀.2, h₁.2, h₂.2, h₃.2]
  have := (backwardLaw_marginal hD hCons b Q M mass g hg e d he).2.1 φ
  have h1 := (h₁.1.integrable (by norm_num)).const_mul m
  have h2 := (h₂.1.integrable (by norm_num)).const_mul m
  have h3 := h₃.1.integrable (by norm_num)
  simp_rw [geq]
  calc
    _ = (∫ x, m * G V x + m * G W x ∂C.stepLawUp e d he φ) +
        ∫ x, G H x ∂C.stepLawUp e d he φ := integral_add (h1.add h2) h3
    _ = _ := by
      rw [integral_add h1 h2]
      simp only [integral_const_mul]
      rfl

private theorem sq_field_add_real {I Y : Type*} [Fintype I] [Fintype Y]
    {ν : Measure (I → ℝ)} (U V : (I → ℝ) → Y → ℂ)
    (hU : ∀ y, MemLp (fun φ => U φ y) 2 ν)
    (hV : ∀ y, MemLp (fun φ => V φ y) 2 ν) :
    (sqNormField ν (U + V)).toReal ≤ 2 * (sqNormField ν U).toReal + 2 * (sqNormField ν V).toReal := by
  have hU₀ : 2 * sqNormField ν U ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hU)
  have hV₀ : 2 * sqNormField ν V ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hV)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU₀,hV₀⟩) (sqNormField_add_le U V hU hV)
  rw [ENNReal.toReal_add hU₀ hV₀, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  exact h

private theorem sq_field_mul_real {I Y : Type*} [Fintype I] [Fintype Y]
    {ν : Measure (I → ℝ)} (U : (I → ℝ) → Y → ℂ) (m : ℂ)
    (hU : ∀ y, MemLp (fun φ => U φ y) 2 ν) :
    (sqNormField ν (fun φ y => m * U φ y)).toReal = ‖m‖ ^ 2 * (sqNormField ν U).toReal := by
  rw [sqNormField_const_mul _ _ hU, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm]

private theorem weighted_field_error {I Y : Type*} [Fintype I] [Fintype Y]
    {ν : Measure (I → ℝ)} (U V H : (I → ℝ) → Y → ℂ) (m : ℂ)
    (hU : ∀ y, MemLp (fun φ => U φ y) 2 ν)
    (hV : ∀ y, MemLp (fun φ => V φ y) 2 ν)
    (hH : ∀ y, MemLp (fun φ => H φ y) 2 ν)
    {A B C : ℝ} (hA : (sqNormField ν U).toReal ≤ 2 * A)
    (hB : (sqNormField ν V).toReal ≤ B) (hC : (sqNormField ν H).toReal ≤ C) :
    (sqNormField ν ((fun φ y => m * U φ y) + (fun φ y => m * V φ y) + H)).toReal ≤
      8 * ‖m‖ ^ 2 * A + 4 * ‖m‖ ^ 2 * B + 2 * C := by
  let R (φ : I → ℝ) (y : Y) := m * U φ y
  let S (φ : I → ℝ) (y : Y) := m * V φ y
  have hR (y : Y) : MemLp (fun φ => R φ y) 2 ν := (hU y).const_mul _
  have hS (y : Y) : MemLp (fun φ => S φ y) 2 ν := (hV y).const_mul _
  have hRS := sq_field_add_real R S hR hS
  have hTot := sq_field_add_real (R + S) H (fun y => (hR y).add (hS y)) hH
  have hR' : (sqNormField ν R).toReal ≤ 2 * (‖m‖ ^ 2 * A) := by
    change (sqNormField ν (fun φ y => m * U φ y)).toReal ≤ _
    rw [sq_field_mul_real _ _ hU]
    exact (mul_le_mul_of_nonneg_left hA (sq_nonneg ‖m‖)).trans_eq (mul_left_comm _ _ _)
  have hS' : (sqNormField ν S).toReal ≤ ‖m‖ ^ 2 * B := by
    change (sqNormField ν (fun φ y => m * V φ y)).toReal ≤ _
    rw [sq_field_mul_real _ _ hV]
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  change (sqNormField ν ((R + S) + H)).toReal ≤ _
  linarith only [hTot, hRS, hR', hS', hC]

private theorem projected_norm_bound (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e d : ℕ)
    (he : e + d ≤ M + 1) {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (A : Matrix Y X ℝ), ‖A‖ ≤ 1 →
      ∀ (H : TorusField (C.extSide e) → X → ℂ), (∀ x, MemLp (fun φ => H φ x) 2 μ) →
        let G := C.condExpUpField e d he H
        let P := C.condExpUpField e d he (fun φ y => ∑ x, (A y x : ℂ) * H φ x)
        (∀ y, MemLp (fun φ => P φ y) 2 ν) ∧ (sqNormField ν P).toReal ≤ (sqNormField ν G).toReal := by
  intro C μ ν A hAn H hH G P
  have hHp := condExpUpField_l2 hD hCons b Q M mass g hg e d he H hH
  let PG (φ : TorusField (C.extSide (e+d))) (y : Y) := ∑ x, (A y x : ℂ) * G φ x
  have hNorm := field_matrix_norm_le A G hHp.1 hAn
  have hEq (y) : (fun φ => P φ y) =ᵐ[ν] fun φ => PG φ y :=
    backward_matrix_ae hD hCons b Q M mass g hg e d he A H hH y
  refine ⟨fun y => (hNorm.1 y).ae_eq (hEq y).symm, ?_⟩
  have hh : sqNormField ν P = sqNormField ν PG := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hEq] with φ hφ
    exact Finset.sum_congr rfl fun y _ => by rw [hφ y]
  rw [hh]
  simpa only [one_pow, one_mul] using hNorm.2

/-- The averaged shorter corrector has three separate squared errors.
The first term comes from the smoothed block projection and the
centered product from the conditional second-moment estimate. -/
public theorem averaged_corrector_projection_sq_le (hD : FlowDomain.Stmt)
    (hCons : ChainConsistency.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1)
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (A : Matrix Y X ℝ), ‖A‖ ≤ 1 →
      ∀ (V : TorusField (C.extSide e) → X → ℂ) (W : TorusField (C.extSide (e + d)) → Y → ℂ),
        (∀ x, MemLp (fun φ => V φ x) 2 μ) → (∀ y, MemLp (fun φ => W φ y) 2 ν) →
        let P (F : TorusField (C.extSide e) → X → ℂ) :=
          C.condExpUpField e d he (fun φ y => ∑ x, (A y x : ℂ) * F φ x)
        ∀ {D : ℝ}, (sqNormField ν (P V - W)).toReal ≤ 2 * D →
        ∀ (m : ℂ) (U E H : TorusField (C.extSide e) → X → ℂ),
          (∀ x, MemLp (fun φ => U φ x) 2 μ) →
          (∀ x, MemLp (fun φ => E φ x) 2 μ) →
          (∀ x, MemLp (fun φ => H φ x) 2 μ) →
          (∀ φ x, U φ x = m * V φ x + m * E φ x + H φ x) →
          (sqNormField ν (fun φ y => P U φ y - m * W φ y)).toReal ≤
            8 * ‖m‖ ^ 2 * D + 4 * ‖m‖ ^ 2 * (sqNormField μ E).toReal +
            2 * (sqNormField ν (C.condExpUpField e d he H)).toReal := by
  intro C μ ν A hAn V W hV hW P D h1 m U E H hU hE hH hsplit
  have hP (F) (hF : ∀ x, MemLp (fun φ => F φ x) 2 μ) :=
    projected_norm_bound hD hCons b Q M mass g hg e d he A hAn F hF
  let R (φ : TorusField (C.extSide (e + d))) (y : Y) := m * (P V φ y - W φ y)
  let S (φ : TorusField (C.extSide (e + d))) (y : Y) := m * P E φ y
  have hEq : sqNormField ν (fun φ y => P U φ y - m * W φ y) =
      sqNormField ν ((R + S) + P H) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr (projected_split_ae hD hCons b Q M mass g hg e d he A m U V E H
      hU hV hE hH hsplit)] with φ hφ
    apply Finset.sum_congr rfl
    intro y _
    have h := hφ y
    change P U φ y = m * P V φ y + m * P E φ y + P H φ y at h
    rw [h]
    simp only [Pi.add_apply, R, S, mul_sub]
    congr 2
    ring
  rw [hEq]
  exact weighted_field_error (P V - W) (P E) (P H) m
    (fun y => ((hP V hV).1 y).sub (hW y)) (hP E hE).1 (hP H hH).1 h1
    ((hP E hE).2.trans (condExpUpField_l2 hD hCons b Q M mass g hg e d he E hE).2) (hP H hH).2

end Phi44.Proofs.TwoGrad
