module

public import SigmaModel.Proofs.Exp.Integrands.Factors
public import SigmaModel.Proofs.Exp.Integrands.Cutoffs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# IntegrandBounded (L1435, L1481–L1486, L1598–L1656)
The bounded measurable factors and sampling map give the integral's domain.
-/

public section

namespace SigmaModel
namespace IntegrandBounded

open Bg.Polymer

private theorem small_window {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) (P : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ, 0 < stepU n L H P k ∧ stepU n L H P k ≤ ε := by
  obtain ⟨H₁, h₁⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  obtain ⟨H₂, h₂⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound hε)
  refine ⟨max 2 (max H₁ H₂), fun H hH k => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hHk : H ≤ stepH n L H k := le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have hpos : 0 < stepH n L H k := by linarith [(le_max_left _ _).trans hH]
  have hlog := h₁ _ ((le_max_left _ _).trans ((le_max_right _ _).trans (hH.trans hHk)))
  have hp : 0 < Real.log (stepH n L H k) := by linarith
  refine ⟨div_pos (Real.rpow_pos_of_pos hp _) (Real.sqrt_pos.2 hpos), ?_⟩
  have hh := h₂ _ ((le_max_right _ _).trans ((le_max_right _ _).trans (hH.trans hHk)))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.sqrt_eq_rpow] at hh
  exact (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2 hh

end IntegrandBounded

open Classical in
theorem IntegrandBounded.proof_of (hMatrix : MatrixWalkConvergence.Stmt) :
    IntegrandBounded.Stmt := by
  intro n Cl hn hCl
  obtain ⟨m,L₀,P₀,hM⟩ := hMatrix n Cl hn hCl
  refine ⟨m,max L₀ 1,P₀,?_⟩
  intro L hL₀ σ a
  obtain ⟨W₀,hW₀,hM⟩ := hM L ((le_max_left _ _).trans hL₀) σ a
  refine ⟨W₀,hW₀,?_⟩
  intro W hW
  obtain ⟨K₀,hK₀,hM⟩ := hM W hW
  refine ⟨K₀,hK₀,?_⟩
  intro Kc hKc
  obtain ⟨K,hK,hM⟩ := hM Kc hKc
  refine ⟨K,hK,?_⟩
  intro P hP
  obtain ⟨H₀,hM⟩ := hM P hP
  have hKc' : 0 < Kc := by linarith
  obtain ⟨H₁,hS⟩ := IntegrandBounded.small_window hn
    ((le_max_right _ _).trans hL₀) P (show 0 < 1 / (4*Kc) by positivity)
  refine ⟨max H₀ H₁,?_⟩
  intro H hH k hk X₀ hR 𝕜 _ G G' _ _ X r δ κ heq hreg
  subst X₀
  have hwalk := hM H ((le_max_left _ _).trans hH) k hk X.toStepData hR
    𝕜 G G' X r δ κ rfl hreg
  obtain ⟨hpos,hupper⟩ := hS H ((le_max_right _ _).trans hH) k
  have hu : 0 < X.u := by rw [hR.scaleU.1]; exact hpos
  have hsmall : X.Kc * X.u ≤ 1/4 := by
    rw [hR.scaleK, hR.scaleU.1]
    have h := (le_div_iff₀ (show 0 < 4*Kc by positivity)).1 hupper
    linarith
  have hKu : 0 < X.Kc * X.u := by rw [hR.scaleK]; exact mul_pos hKc' hu
  obtain ⟨_, _, _, _, hO, _⟩ := hR.kernels
  intro C B V A _hvalid hB hgood
  let m := StepOn.patternOf C
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  have hsupp (l : StepLabel G G') (hl : l ∈ C) : X.supp l ⊆ B := by
    intro x hx
    exact hB (Finset.mem_biUnion.mpr ⟨l,hl,hx⟩)
  have hgood' (l : StepLabel G G') (hl : l ∈ C) :
      X.IsGood ⟨B,m,V,X.parent V⟩ (X.supp l) := hgood l hl
  have hf (l : StepLabel G G') (hl : l ∈ C) :
      IntegrandBounded.BoundedMeasurable (fun q => X.factor ⟨B,m,V,q⟩ l) :=
    IntegrandBounded.bm_other_factor X B m V hreg hR.coef hCl.c_pos.le hO.bounded.root
      hKu hu hsmall (fun o P hS hg R hR x b => hwalk ⟨B,m,V,X.parent V⟩ o P hS hg R hR x b)
      l (hsupp l hl) (hgood' l hl)
  have hb : IntegrandBounded.BoundedMeasurable (X.integrand B C V A) :=
    (IntegrandBounded.bm_marked X B m V hKu hsmall act A).ofReal.mul
      (IntegrandBounded.BoundedMeasurable.finsetProd C hf)
  exact ⟨hb.1.comp (IntegrandBounded.measurable_sample X B m V),hb.2⟩

end SigmaModel



