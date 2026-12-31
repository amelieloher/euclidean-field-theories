module

public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Reg.Center
import Phi44.Proofs.S7b.Reg.Moments
import Phi44.Proofs.S7b.Reg.Symmetry
import Phi44.Proofs.S7b.Shift.LinkPrep
import Mathlib.Algebra.BigOperators.Pi

/-! # The image is a regular energy (Proposition 7.13, Step 8, line 1534) -/

open Finset Filter Matrix MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem stepReg_near_zero_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem stepReg_opNorm_le {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => X → ℝ) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ xs : Fin k → X, ‖L (fun i => Pi.single (xs i) 1)‖ ≤ B) :
    ‖L‖ ≤ (Fintype.card (Fin k → X) : ℝ) * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv : L v = ∑ xs : Fin k → X, (∏ i, v i (xs i)) • L (fun i => Pi.single (xs i) 1) := by
    calc
      _ = L (fun i => ∑ x, v i x • Pi.single x 1) := by
        congr 1
        exact funext fun i => pi_eq_sum_univ' (v i)
      _ = ∑ xs : Fin k → X, L (fun i => v i (xs i) • Pi.single (xs i) 1) :=
        L.toMultilinearMap.map_sum (fun i x => v i x • Pi.single x 1)
      _ = _ := sum_congr rfl fun xs _ => L.toMultilinearMap.map_smul_univ _ _
  rw [hv]
  calc
    _ ≤ ∑ xs : Fin k → X, ‖(∏ i, v i (xs i)) • L (fun i => Pi.single (xs i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _xs : Fin k → X, (∏ i, ‖v i‖) * B := by
      refine sum_le_sum fun xs _ => ?_
      rw [norm_smul, norm_prod]
      exact mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => norm_le_pi_norm (v i) (xs i)) (h xs) (norm_nonneg _)
        (prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

private theorem stepReg_bounded {b N : ℕ} [NeZero b] [NeZero N]
    (hlin : JointCumulant.multilinear.Stmt) (hsplit : PartitionCumulant.eq_zero_of_split.Stmt)
    {H : TorusField (b * N) → ℝ} {C : ℝ}
    (hprob : ∀ p : TorusField N, IsProbabilityMeasure (conditionalLaw b H p))
    (hmom : ∀ (p : TorusField N) (x : TorusSite (b * N)) (t : ℝ),
      Integrable (fun φ => Real.exp (t * (φ x - ∫ ψ, ψ x ∂conditionalLaw b H p)))
        (conditionalLaw b H p) ∧
      ∫ φ, Real.exp (t * (φ x - ∫ ψ, ψ x ∂conditionalLaw b H p)) ∂conditionalLaw b H p ≤
        Real.exp (C * t ^ 2))
    (hder : ∀ (k : ℕ), 2 ≤ k → ∀ (p : TorusField N) (ys : Fin k → TorusSite N),
      derivEntry k (rgStep b N H) p ys =
        (if k = 2 ∧ ∀ i j, ys i = ys j then 1 else 0) -
          jointCumulant (conditionalLaw b H p) fun i φ => (blockAvg b N *ᵥ φ) (ys i)) :
    ∀ k, 2 ≤ k → ∃ D : ℝ, ∀ p, ‖iteratedFDeriv ℝ k (rgStep b N H) p‖ ≤ D := by
  classical
  intro k hk
  let A := blockAvg b N
  obtain ⟨B, hB, hmoment⟩ := stepReg_centered_moment_bound A k C
  let E : ℝ := ∑ π : Finpartition (univ : Finset (Fin k)), ((#π.parts - 1).factorial : ℝ) * B ^ #π.parts
  have hE : 0 ≤ E := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB _)
  refine ⟨(Fintype.card (Fin k → TorusSite N) : ℝ) * (1 + E), fun p => ?_⟩
  apply stepReg_opNorm_le _ (add_nonneg zero_le_one hE)
  intro ys
  let μ := conditionalLaw b H p
  let : IsProbabilityMeasure μ := hprob p
  let m (x : TorusSite (b * N)) := ∫ ψ, ψ x ∂μ
  let F (i : Fin k) (φ : TorusField (b * N)) := (A *ᵥ (φ - m)) (ys i)
  have he (i : Fin k) (φ : TorusField (b * N)) :
      (A *ᵥ φ) (ys i) = F i φ + (A *ᵥ m) (ys i) := by
    simp only [F, mulVec_sub, Pi.sub_apply, sub_add_cancel]
  have hc : jointCumulant μ (fun i φ => (A *ᵥ φ) (ys i)) = jointCumulant μ F := by
    rw [show (fun i φ => (A *ᵥ φ) (ys i)) = fun i φ => F i φ + (A *ᵥ m) (ys i) from
      funext fun i => funext (he i)]
    exact stepReg_cumulant_add_consts hlin hsplit hk F (fun i => (A *ᵥ m) (ys i))
      (fun i q => stepReg_centered_memLp μ m (fun x t => (hmom p x t).1) A (ys i) q)
  have hC : ‖jointCumulant μ F‖ ≤ E :=
    stepReg_cumulant_bound μ F (fun Q => (hmoment μ m (hmom p) ys Q).2)
  change ‖derivEntry k (rgStep b N H) p ys‖ ≤ 1 + E
  rw [hder k hk p ys, hc]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hC)
  split <;> simp

/-- Step 8 of Proposition 7.13. Symmetry follows by change of variables.
The image-derivative formula and Proposition 7.9(ii) give global bounds
on the higher derivatives by centering the cumulants. -/
public theorem stepImageRegular_of (h1 : StepImage.Derivatives.Stmt) (h2 : ConditionalLawBounds.Stmt)
    (h3 : MixtureCoercivity.Stmt) (_h4 : BoundsAtEveryField.Stmt)
    (h5 : JointCumulant.multilinear.Stmt) (h6 : PartitionCumulant.eq_zero_of_split.Stmt) :
    StepImage.Regular.Stmt := by
  obtain ⟨c, hc, h3⟩ := h3
  obtain ⟨c₀, hc₀, h2, h3⟩ := (stepReg_near_zero_pos.and (h2.and h3)).exists
  unfold StepImage.Regular.Stmt
  filter_upwards [h2, h3] with ϱ h2 h3
  filter_upwards [h2, h3] with κ h2 h3
  filter_upwards [h2, h3] with δ h2 h3
  filter_upwards [h2, h3] with Λ h2 h3
  obtain ⟨ζ, hζ, h2, h3⟩ := (stepReg_near_zero_pos.and (h2.and h3)).exists
  filter_upwards [h2, h3] with ϱ' h2 h3
  obtain ⟨C, _, h2⟩ := h2
  filter_upwards [h2, h3] with b h2 h3
  have hθ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioc 0 (1 / 2) :=
    stepReg_near_zero_pos.and
      ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).mono
        fun _ h => h.le)
  filter_upwards [hθ] with θ hθ
  filter_upwards with Λ'
  filter_upwards with ς
  filter_upwards [h2, h3] with ε₀ h2 h3
  intro ib hb N iN hN m ε H hε hH
  have hmix := shift_mixture_self hε hH
  obtain ⟨hbd, hcoer⟩ := h3 θ hθ Λ' ς hb N hN m H hmix
  have hbpos : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne b))
  have hpos : 0 < c * ((b : ℝ) ^ 2)⁻¹ := by positivity
  obtain ⟨hD, hSmooth, _, hDer⟩ :=
    h1 b N H _ hpos hbd (shift_mixture_hessianGE hc hc₀.le hζ.le hbd hcoer)
  have hCond := h2 θ hθ Λ' ς hb N hN m H hmix
  refine ⟨hD, hSmooth, stepReg_rgStep_even hH.1.2.1.2.1 hD,
    stepReg_rgStep_lattice hH.1.2.1.2.2.1 hD, ?_⟩
  exact stepReg_bounded h5 h6 (fun p => (hCond p).2.1)
    (fun p => (hCond p).2.2.2.2.1) (fun k hk p ys => (hDer k hk p ys).2)

end Phi44.Proofs
