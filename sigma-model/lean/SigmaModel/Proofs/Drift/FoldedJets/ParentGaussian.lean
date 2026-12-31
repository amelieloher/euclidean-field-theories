module

public import SigmaModel.Proofs.Drift.FoldedJets.ChartIntegral
public import SigmaModel.Proofs.Obs.Gaussian.TangentIntegral

/-!
# Exact Gaussian change of measure in the parent chart, L2219–2229.
The bounded test carries the graph Jacobian and the removed affine square.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Set
open scoped Matrix Kronecker

noncomputable section

variable {X R : Type} [Fintype X] [Fintype R] {n : ℕ}

def graphAmbient (T : X → Sph n) (z : X → Amb n) : X → Amb n :=
  fun x => Real.sqrt (1 - ‖z x‖ ^ 2) • (T x : Amb n) + z x

def parentTest (T : X → Sph n) (D : Matrix R X ℝ) (F : R → Amb n)
    (b : ℝ) (f : (X → Amb n) → ℝ) (z : X → Amb n) : ℝ :=
  if ∀ x, ‖z x‖ ≤ 1 / 2 then
    f (graphAmbient T z) * (∏ x, (Real.sqrt (1 - ‖z x‖ ^ 2))⁻¹) *
      Real.exp (b * (∑ r, ‖affineField D F z r‖ ^ 2) / 2)
  else 0

theorem parentTest_measurable (T : X → Sph n) (D : Matrix R X ℝ) (F : R → Amb n)
    (b : ℝ) (f : (X → Amb n) → ℝ) (hf : Measurable f) :
    Measurable (parentTest T D F b f) := by
  classical
  unfold parentTest
  apply Measurable.ite
  · have h : {z : X → Amb n | ∀ x, ‖z x‖ ≤ 1 / 2} =
        ⋂ x : X, {z : X → Amb n | ‖z x‖ ≤ 1 / 2} := by
      ext z
      simp
    rw [h]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le ((continuous_apply x).norm.measurable) measurable_const
  · apply Measurable.mul
    · apply Measurable.mul
      · exact hf.comp (show Measurable (graphAmbient T) by unfold graphAmbient; fun_prop)
      · exact Finset.measurable_prod _ fun x _ => by fun_prop
    · unfold affineField
      fun_prop
  · exact measurable_const

theorem parentTest_bounded (T : X → Sph n) (D : Matrix R X ℝ) (F : R → Amb n)
    {b : ℝ} (hb : 0 ≤ b) (f : (X → Amb n) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) :
    ∃ M, ∀ z, |parentTest T D F b f z| ≤ M := by
  classical
  let N (r : R) := ‖F r‖ + ∑ x, |D r x| / 2
  have hN (r : R) : 0 ≤ N r := by unfold N; positivity
  refine ⟨B * 2 ^ Fintype.card X * Real.exp (b * (∑ r, N r ^ 2) / 2), fun z => ?_⟩
  unfold parentTest
  split_ifs with hz
  · have hJ (x : X) : 0 ≤ (Real.sqrt (1 - ‖z x‖ ^ 2))⁻¹ ∧
        (Real.sqrt (1 - ‖z x‖ ^ 2))⁻¹ ≤ 2 := by
      have hsq : (Real.sqrt (1 - ‖z x‖ ^ 2)) ^ 2 = 1 - ‖z x‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith [hz x, norm_nonneg (z x)])
      have hs : 1/2 ≤ Real.sqrt (1 - ‖z x‖ ^ 2) := by
        nlinarith [Real.sqrt_nonneg (1 - ‖z x‖ ^ 2), hz x, norm_nonneg (z x)]
      exact ⟨by positivity, (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)⟩
    have hprod : (∏ x, (Real.sqrt (1 - ‖z x‖ ^ 2))⁻¹) ≤ 2 ^ Fintype.card X := by
      calc
        _ ≤ ∏ _ : X, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun x _ => (hJ x).1) (fun x _ => (hJ x).2)
        _ = _ := by simp
    have hrow (r : R) : ‖affineField D F z r‖ ≤ N r := by
      unfold affineField N
      refine (norm_add_le ..).trans ?_
      rw [add_comm ‖F r‖]
      apply add_le_add _ le_rfl
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hz x) (abs_nonneg _)).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun x _ => (hJ x).1),
      abs_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul (mul_le_mul (hf _) hprod (by positivity) hB) ?_
      (Real.exp_nonneg _) (by positivity)
    apply Real.exp_le_exp.mpr
    gcongr
    exact hrow _
  · simp
    positivity

open FreeGaussian in
theorem parent_gaussian_integral [DecidableEq X] (hn : 0 < n)
    (T : X → Sph n) (D : Matrix R X ℝ) (C : Matrix X X ℝ) (F : R → Amb n)
    (b : ℝ) (f : (X → Amb n) → ℝ) (hC : C.PosDef) (hD : (Dᵀ * D).PosDef)
    (hb : 0 < b) (hf : Measurable f) (hbound : ∃ B, ∀ q, |f q| ≤ B)
    (hs : ∀ q : Config X n, (∃ x, inner ℝ (T x : Amb n) (q x : Amb n) ≤ 0) →
      f (fun x => (q x : Amb n)) = 0)
    (hcap : ∀ z : TangentFields T, (∃ x, 1/2 < ‖z x‖) →
      f (graphAmbient T (fun x => (z x : Amb n))) = 0) :
    let μ := tangentMean D C T F
    let ν := Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
    let rhs (Z : X × Fin n → ℝ) :=
      let z := tangentSample T μ (√b)⁻¹ Z
      parentTest T D F b f z * Real.exp (b *
        (fieldForm (tangentError D C T) z - fieldForm (tangentError D C T) μ) / 2)
    (∫ q, f (fun x => (q x : Amb n)) ∂productUnif X n) =
      chartJ0 n ^ Fintype.card X *
      ((2 * Real.pi / b) ^ (((n : ℝ) - 1) * Fintype.card X / 2) *
        C.det ^ (((n : ℝ) - 1) / 2) * √(1 + C * radialError C T).det *
        Real.exp (-b * (∑ r, ‖affineField D F μ r‖ ^ 2) / 2) * ∫ Z, rhs Z ∂ν) := by
  intro μ ν rhs
  obtain ⟨B,hB⟩ := hbound
  have hbound' := parentTest_bounded T D F hb.le f (le_max_right B 0)
    (fun q => (hB q).trans (le_max_left _ _))
  have hm := parentTest_measurable T D F b f hf
  have h := TangentIntegral.proof X R n T D C F b (parentTest T D F b f)
    hC hD hb hm hbound'
  dsimp only at h
  rw [parent_graph_integral hn T f hf hs]
  have hp (z : TangentFields T) :
      (∏ x, chartJ0 n * chartDensity (T x) (z x)) *
        f (fun x => Bg.spinGraphChart (T x) (z x)) =
      chartJ0 n ^ Fintype.card X *
        (Real.exp (-b * (∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) *
          parentTest T D F b f (fun x => (z x : Amb n))) := by
    classical
    have hgraph : (fun x => Bg.spinGraphChart (T x) (z x)) =
        graphAmbient T (fun x => (z x : Amb n)) := rfl
    rw [hgraph, parentTest]
    split_ifs with hz
    · have hc (x : X) : ‖z x‖ < 1 := by
        have hh := hz x
        change ‖z x‖ ≤ 1/2 at hh
        linarith
      simp only [chartDensity, hc, ite_true, Finset.prod_mul_distrib, Finset.prod_const]
      simp only [Finset.card_univ]
      have hExp : Real.exp ((-b * ∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) *
          Real.exp (b * (∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1
        ring
      rw [show chartJ0 n ^ Fintype.card X *
          (Real.exp ((-b * ∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) *
            (f (graphAmbient T (fun x => (z x : Amb n))) *
              (∏ x, (√(1 - ‖(z x : Amb n)‖ ^ 2))⁻¹) *
              Real.exp (b * (∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2))) =
          (chartJ0 n ^ Fintype.card X * ∏ x, (√(1 - ‖(z x : Amb n)‖ ^ 2))⁻¹) *
            f (graphAmbient T (fun x => (z x : Amb n))) *
            (Real.exp ((-b * ∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) *
              Real.exp (b * (∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2)) by ring,
        hExp, mul_one]
      rfl
    · have hn : ∃ x, 1/2 < ‖z x‖ := by
        push Not at hz
        exact hz
      rw [hcap z hn]
      ring
  simp_rw [hp]
  rw [integral_const_mul]
  exact congrArg (chartJ0 n ^ Fintype.card X * ·) h.2.2.2

end

end SigmaModel.DriftFoldedJets
