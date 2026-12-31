module

public import SigmaModel.Statements.Stiff.ClockSupply
public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Stiff.ClockStrips.Inputs
import SigmaModel.Proofs.Stiff.GridStrip.Closed
import SigmaModel.Proofs.Stiff.GridStrip.Inputs
import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof
import SigmaModel.Proofs.Pred.ReferenceForm.Reference
import SigmaModel.Proofs.Pred.ReferenceForm.Fold

/-!
# `ClockStrips`: the strip bound of the new level at the constants of the rules

P2:L2887–2940. `GridStrip` is applied to the pair of grids. Its plane constants are those of the
reference class (`CutReferenceForm`), enlarged by the constants of the plane inverse on the
reference grid; all precede `rate₀`. The amplitudes `A`, `E` are those of `GridStrip`, so they
precede `L`. The two new energies are regular by `StepRegularEnergy`, whose constant comes after
the rules: the decay of `K₁` is the Schur bound with `2 csp ≤ a` and `4 cK ≤ rate`, that of the
reference kernel is `ReferenceBound` with `h ≤ F.rate / 8`.

`StepRegularEnergy` is a hypothesis here; `Closed.lean` supplies its proof.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix ENNReal

/-- `t.grad.scales`, the strip bound of the new level, P2:L2887–2940. -/
theorem ClockStrips.proof_of (hSE : StepRegularEnergy.Stmt) : ClockStrips.Stmt := by
  intro φ hφ F c B a h η _ _ _ hh hhF hη
  have hF4 : h < F.rate / 4 := by linarith only [hhF, F.rate_pos]
  obtain ⟨cF, BF, hcF, hBF, hform⟩ := CutReferenceForm.proof F h hh hF4
  obtain ⟨as, Ds, has, hDs, Li, hinv⟩ := ClockStrips.reference_inverse hφ hcF hBF hh
  obtain ⟨Bs, hBFs, hDBs⟩ : ∃ Bs : ℝ, BF ≤ Bs ∧ Ds ≤ Bs :=
    ⟨max BF Ds, le_max_left _ _, le_max_right _ _⟩
  have hBs : 0 < Bs := hBF.trans_le hBFs
  obtain ⟨rate₀, _, hrate₀, _, hstrip⟩ := GridStrip.proof φ hφ cF Bs as h η hcF hBs has hh hη
  refine ⟨rate₀, hrate₀, fun cK csp α hcK hcKr hcsp h8 h2a hα hαr => ?_⟩
  obtain ⟨A, E, hA, hE, Ls, hLs, hstrip⟩ := hstrip cK csp α hcK hcKr hcsp h8 hα hαr
  refine ⟨A, E, hA, hE, max Ls Li, le_max_of_le_left hLs, ?_⟩
  intro d hd r hrφ hrF _ hrB hra hrh hrη hrcK hrcsp hrα hrA hrE hL hsizes htests hpred
    Creg rate hCreg hCL hrate
  subst hrφ hrF hrh hrη hrcK hrcsp hrα hrA hrE hra
  -- the constants of the rules
  have hτ : 0 < r.t.τ := htests.valid.2.2.2.2.1
  have hτ1 : r.t.τ ≤ 1 := htests.valid.2.2.2.2.2.1.le
  have hCL0 : 0 < r.CL := hsizes.strip.2.2.1
  have hB0 : 0 < r.B := hsizes.precision.2.1
  have hn : 3 ≤ d + 1 := by omega
  -- the constant of the regular energies
  obtain ⟨C₀, hC₀, _, hfold⟩ :
      ∃ C₀ : ℝ, 0 < C₀ ∧ 0 < r.h / 2 ∧ ∀ c B : ℝ, 0 < c → 0 < B → ∀ κ : Lattice → ℝ,
        PlaneForm c B (r.h / 2) (convKer κ) → ∀ (R : ℕ) [NeZero R], 3 ≤ R →
        let K := planeFold R (convKer κ)
        K.transpose = K ∧ (∀ x, ∑ y, K x y = 0) ∧
        (∀ x y, |K x y| ≤ C₀ * B * Real.exp (-(r.h / 2) * siteDist x y)) ∧
        ∀ f, c * dirichlet f ≤ quadratic K f ∧ quadratic K f ≤ B * dirichlet f := by
    obtain ⟨C₀, hC₀, H⟩ := CutReferenceFold.proof (r.h / 2) (by positivity)
    exact ⟨C₀, hC₀, by positivity, H⟩
  obtain ⟨BK, hBK1, hBK2⟩ : ∃ BK : ℝ, 2 * (Creg + 1 + r.B) ≤ BK ∧ C₀ * BF ≤ BK :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hBK : 0 < BK := (mul_pos hC₀ hBF).trans_le hBK2
  obtain ⟨Cr, hCr, hreg⟩ := hSE (d + 1) hn r.M r.M' BK r.csp hsizes.regular.1
    hsizes.regular.2.1 hBK hcsp
  -- the thresholds of the strength
  obtain ⟨bS, hbS, hstrip⟩ := hstrip r.L ((le_max_left _ _).trans hL) d hd r.t.τ r.CL Cr hτ
    hCL0 (one_pos.trans_le hCr) r.s₀
  obtain ⟨bF, _, hform⟩ := hform r.CL hCL0
  obtain ⟨bP, _, hpred⟩ := hpred
  refine ⟨max bS (max (2 * bF) bP), hbS.trans (le_max_left _ _), ?_⟩
  intro g g' hp b hb k I I' κ hl θ hθ U₁ K₁ U₁' κ' hS hS' hmatch hsym hRB hclose hSchur
  have hbS' : bS ≤ b := (le_max_left _ _).trans hb
  have hbF : 2 * bF ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbP : bP ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb1 : 1 ≤ b := hbS.trans hbS'
  have hθ1 : 1 / 2 ≤ θ := hθ.1
  have hbF1 : bF ≤ b := by linarith only [hbF, hb1]
  have hbFθ : bF ≤ θ * b := by
    have := mul_le_mul_of_nonneg_right hθ1 (zero_le_one.trans hb1)
    linarith only [this, hbF]
  have hLg : g.L = r.L := hp.block.1
  have hLg' : g'.L = r.L := hp.block.2
  have hL10 : 10 ≤ g.L := hLg ▸ (hLs.trans ((le_max_left _ _).trans hL))
  have hLi : Li ≤ g'.L := hLg' ▸ ((le_max_right _ _).trans hL)
  -- the actual precision and its prediction
  obtain ⟨hIt, hIs⟩ := ScalarHessianMatrix.proof (d + 1) hn g.fine r.t.τ r.csp b r.M r.M' r.p
    I.U I.K hτ hl.actual.1
  obtain ⟨_, _, _, _, _, _, _, hIpred, _, _⟩ :=
    hpred b hbP g hp.legal.1 hLg k κ I.K hl.bound hIt hIs hl.strip
  -- the two plane kernels and the plane inverse
  have hplane : PlaneForm cF BF (r.h / 2) (convKer κ) := (hform b κ _ hbF1 hl.bound).1
  have hplane' : PlaneForm cF BF (r.h / 2) (convKer κ') := (hform (θ * b) κ' _ hbFθ hRB).1
  obtain ⟨G, hG, hGp, hGb⟩ := hinv g' hp.legal.2 hLi κ hplane
  have hGp' : PlanePredictionBound g' r.φ G as Bs := fun x Y μ => (hGp x Y μ).trans
    (mul_le_mul_of_nonneg_right hDBs (Real.exp_nonneg _))
  have hGb' : ∀ x y, |G x y| ≤ Bs * (r.L : ℝ) ^ 2 * Real.exp (-as * stepNorm (x - y) / r.L) := by
    intro x y
    have h := hGb x y
    rw [hLg'] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDBs (by positivity)) (Real.exp_nonneg _))
  -- the drift of the new reference kernel
  have hdrift : driftStripNorm (fun y => θ * κ' y - LiftSchur g' r.φ G 0 y) r.h ≤
      ENNReal.ofReal (r.CL / b) := by
    have hL0 : (0 : ℝ) < r.L := by
      have : 0 < r.L := by
        have := hp.legal.1.2.1
        omega
      exact_mod_cast this
    refine hclose G (as / r.L) (Ds * (r.L : ℝ) ^ 2) (div_pos has hL0) hG fun x y => ?_
    have h := hGb x y
    rw [hLg'] at h
    refine h.trans_eq ?_
    congr 2
    ring
  -- the output Hessian and the two regular energies
  have hSchur4 : ∀ Y Z, |(θ • K₁ - GridSchur g r.φ I.K) Y Z| ≤
      Creg / b * Real.exp (-4 * r.cK * siteDist Y Z) := by
    refine fun Y Z => (hSchur Y Z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (div_nonneg hCreg.le (zero_le_one.trans hb1)))
    exact mul_le_mul_of_nonneg_right (by linarith only [hrate]) (Nat.cast_nonneg _)
  have hK₁ : ∀ x y, |K₁ x y| ≤ BK * Real.exp (-2 * r.csp * siteDist x y) := by
    intro x y
    refine (GridStrip.output_hessian hφ hp.legal.1 hL10 hB0.le hCreg.le hb1 hθ1 hcsp.le h2a
      hIpred (fun Y Z => (hSchur4 Y Z).trans ?_) x y).trans
      (mul_le_mul_of_nonneg_right hBK1 (Real.exp_nonneg _))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (div_nonneg hCreg.le (zero_le_one.trans hb1))
    exact mul_le_mul_of_nonneg_right (by linarith only [h8, hcsp]) (Nat.cast_nonneg _)
  have hfine3 : 3 ≤ g'.coarse := hp.legal.2.1
  obtain ⟨hκt, hκs, hκb, _⟩ := hfold cF BF hcF hBF κ' hplane' g'.coarse hfine3
  have hK₁' : ∀ x y : g'.Y, |planeFold g'.coarse (convKer κ') x y| ≤
      BK * Real.exp (-2 * r.csp * siteDist x y) := by
    refine ClockStrips.fold_decay hBF hC₀ ?_ hκb hBK2
    have hcKh : r.cK < r.h / 4 := hcKr.trans_le (min_le_left _ _)
    linarith only [h8, hcKh, hh]
  obtain ⟨hK₁t, hK₁s⟩ := ScalarHessianMatrix.proof (d + 1) hn g.coarse r.t.τ r.csp (θ * b) r.M
    r.M' r.p U₁ K₁ hτ hS
  have hreg₁ : IsRegularEnergy r.t.τ Cr r.csp U₁ :=
    hreg g.coarse r.t.τ (θ * b) r.p U₁ K₁ hτ hτ1 hS hK₁t hK₁s hK₁
  have hreg₁' : IsRegularEnergy r.t.τ Cr r.csp U₁' :=
    hreg g'.coarse r.t.τ (θ * b) r.p U₁' _ hτ hτ1 hS' hκt hκs hK₁'
  exact hstrip g g' I I' hLg hp.legal.1 hp.legal.2 hLg' hp.reference hp.room.1 hp.room.2 r.F κ
    (r.κ₀ k) κ' (r.κ₀ (k + 1)) b θ hbS' hθ1 hθ.2 r.M r.M' r.p
    (ClockStrips.stepAssumptions_of_level r hp hl hIt hIs) (GridStrip.planeForm_mono hBFs hplane)
    G hG hGp' hGb' K₁ (planeFold g'.coarse (convKer κ')) U₁ U₁' hS hS' hreg₁ hreg₁' hmatch hsym
    hRB rfl hdrift fun Y Z => (hSchur4 Y Z).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCL (zero_le_one.trans hb1)) (Real.exp_nonneg _))

end SigmaModel
