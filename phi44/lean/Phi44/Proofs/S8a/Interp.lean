module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S8a.Interp.Admissible
import Phi44.Proofs.S8a.Interp.Parameter
import Phi44.Proofs.S8a.Interp.Derivative
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Ord5.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 8.6: one step of the reference with a perturbation

The mixture and Taylor formulas are those of paper lines 1855–1892.
The Gaussian shift and the coarse average use the reference chain at line 1894.
-/

open Filter MeasureTheory Topology
open scoped Matrix ContDiff

namespace Phi44.Proofs

private theorem interp_growth_sub {X : Type} [Fintype X] {F G : (X → ℝ) → ℝ}
    (hF : HasExpGrowth F) (hG : HasExpGrowth G) : HasExpGrowth (fun x => F x - G x) := by
  obtain ⟨hf, B, a, hb⟩ := hF
  obtain ⟨hg, C, d, hc⟩ := hG
  have hB : 0 ≤ B := by
    simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using (abs_nonneg _).trans (hb 0)
  have hC : 0 ≤ C := by
    simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using (abs_nonneg _).trans (hc 0)
  refine ⟨hf.sub hg, B + C, max a d, fun x => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((hb x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left a d) (norm_nonneg _))) hB))
    ((hc x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right a d) (norm_nonneg _))) hC)))

private theorem interp_shifted_image {b n m : ℕ} [NeZero b] [NeZero n] {ν t : ℝ}
    {H : TorusField (b * n) → ℝ}
    (hD : ∀ p : TorusField n, HasGibbsDensity (conditionalPotential b (interpEnergy b m (b * n) ν t H 1) p)) :
    StepDomain b n H ∧
      ∀ p : TorusField n, -Real.log (∫ x, Real.exp (-conditionalPotential b
          (interpEnergy b m (b * n) ν t H 1) p x)) = rgStep b n H p - H 0 := by
  have he (p : TorusField n) (x : TorusField (b * n)) :
      conditionalPotential b H p x =
        conditionalPotential b (interpEnergy b m (b * n) ν t H 1) p x + H 0 := by
    simp only [conditionalPotential, interpEnergy, stepV, one_mul]
    ring
  have hstep : StepDomain b n H := (stepDomain_iff_hasGibbsDensity b H).mpr fun p =>
    (hasGibbsDensity_iff_integrable _).mpr (by
      simp_rw [he p, neg_add, Real.exp_add]
      exact (hD p).1.mul_const _)
  refine ⟨hstep, fun p => ?_⟩
  rw [rgStep_eq b H hstep p]
  simp_rw [he p, neg_add, Real.exp_add, integral_mul_const]
  rw [Real.log_mul (hD p).2.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Lemma 8.6, conditional on the inputs of the interpolation step. -/
public theorem interpolatedStep_of (h1 : Phi44.EnergyExpansion.Stmt)
    (h2 : Phi44.ConditionalLawBounds.Stmt) (h3 : Phi44.GaussianReference.Stmt)
    (h4 : Phi44.ReferenceChain.Stmt) (h5 : Phi44.GibbsLaw.quadratic.Stmt)
    (_h6 : Phi44.JointCumulant.DerivParameter.Stmt) (_h7 : Phi44.LogLaplace.cumulant.Stmt) :
    Phi44.InterpolatedStep.Stmt := by
  classical
  obtain ⟨_, hcond⟩ := h2.exists
  obtain ⟨_, _, _, _, hGauss⟩ := h3
  filter_upwards [hcond] with ϱ hcond
  filter_upwards [hcond] with κ hcond
  filter_upwards [hcond] with δ hcond
  filter_upwards [hcond] with Λ hcond
  obtain ⟨_, hcond⟩ := hcond.exists
  filter_upwards [h1, hcond, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ϱ' hExp hcond hρ
  obtain ⟨_, _, hcond⟩ := hcond
  filter_upwards [hcond, eventually_ge_atTop (3 : ℕ)] with b hcond hb
  intro _ hodd
  obtain ⟨C, hC, hExp⟩ := hExp b hb hodd
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨ε, hε, hcond⟩ := (hpos.and hcond).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hθ
  have hθ' : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hθ.1, hθ.2.le⟩
  have hθ1 : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le.trans (by norm_num)⟩
  filter_upwards with Λ'
  filter_upwards with ς
  intro Q _ hQ K hK A hA K' hK'
  let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hAd := interp_admissible (cst := cst) hC hK hA hK' hε hρ
    (fun L hL N _ hN m t H ν r gm hc hgm hgm1 hr hmass =>
      (hExp θ hθ1 L hL N hN m t H ν r gm hc hgm hgm1 hr hmass).2.2)
  filter_upwards [hAd] with g hAd
  intro M s m hms H ν r gm a _ha hag hw
  dsimp only
  let n := levelSide Q b M (m + 1)
  let t := s.sched m
  let U := refQuad b m (b * n) ν t
  let V := stepV b m (b * n) ν t H
  let Uu := fun u => interpEnergy b m (b * n) ν t H u
  let μ := fun u (p : TorusField n) => conditionalLaw b (Uu u) p
  have hn : Even n := hQ.2.2.1.mul_right _
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hν := hw.2.2.1.2.1
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have ht₀ := s.sched_pos m
  have ht' : (b : ℝ)^2 * t ≤ θ := by
    rw [← s.sched_succ (NeZero.ne b) m]
    have hz : (2 * (((m + 1 : ℕ) : ℤ) - s.n)) ≤ 0 := by omega
    exact (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb₁ hz)).trans s.upper
  have htm : t ≤ θ / (b : ℝ)^2 := (le_div_iff₀ (sq_pos_of_pos hb₀)).mpr
    (by simpa only [mul_comm t] using ht')
  have ht1 : t ≤ 1 := htm.trans ((div_le_self hθ.1.le (one_le_pow₀ hb₁)).trans hθ1.2)
  have hp := (hGauss b hb hodd).1
  have hFine := (hp (b * n) (hn.mul_left _) m ν hν t ⟨ht₀, ht1⟩).1
  have hCoarse := (hp n hn (m + 1) ν hν ((b : ℝ)^2 * t)
    ⟨mul_pos (sq_pos_of_pos hb₀) ht₀, ht'.trans hθ1.2⟩).1
  obtain ⟨hbase, hmix⟩ := hAd (b * n) (hn.mul_left _) m t htm H ν r gm a hag hw
  have hdata (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (p : TorusField n) :
      HasGibbsDensity (conditionalPotential b (Uu u) p) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (μ u p) := by
    have h := hcond θ hθ' Λ' ς hodd n hn m (Uu u) (hmix u hu).2 p
    exact ⟨h.1, h.2.2.1⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hstep, h1Image⟩ := interp_shifted_image (fun p => (hdata 1 hone p).1)
  have hU₀ : Uu 0 = U := by funext x; simp only [Uu, interpEnergy, zero_mul, add_zero, U]
  have hμ₀ (p : TorusField n) : μ 0 p = conditionalLaw b U p := by simp only [μ, hU₀]
  have hU : HasBoundedHigherDerivs U := (mix_quadratic_derivatives
    (Matrix.isHermitian_iff_isSymm.mp hFine.inv.isHermitian)).1
  have hHg := ordFive_hasExpGrowth (show HasBoundedHigherDerivs H from
    ⟨hw.2.1.2.1.1, hw.2.1.2.1.2.2.2⟩)
  have hconst : HasExpGrowth (fun _ : TorusField (b * n) => H 0) :=
    ⟨continuous_const, |H 0|, 0, fun _ => by rw [zero_mul, Real.exp_zero, mul_one]⟩
  have hV : HasExpGrowth V := interp_growth_sub (interp_growth_sub hHg hconst) (ordFive_hasExpGrowth hU)
  have hpot (p : TorusField n) (u : ℝ) :
      (fun x => conditionalPotential b U p x + u * V x) = conditionalPotential b (Uu u) p := by
    funext x
    simp only [conditionalPotential, Uu, interpEnergy, U, V]
    ring
  have hpar (p : TorusField n) := interp_parameter
    (calcPotential_smooth U hU p).continuous hV
    (fun u hu => (hpot p u).symm ▸ (hdata u hu p).1)
    (fun u hu a => (hpot p u).symm ▸ (hdata u hu p).2 a)
  have hpoint (p : TorusField n) (u : ℝ) (x : TorusField (b * n)) :
      conditionalPotential b U p x + u * V x = conditionalPotential b (Uu u) p x :=
    congrFun (hpot p u) x
  have hmeasure (p : TorusField n) (u : ℝ) :
      gibbsLaw (fun x => conditionalPotential b U p x + u * V x) = μ u p :=
    congrArg gibbsLaw (hpot p u)
  have hpar' (p : TorusField n) := by
    simpa only [hmeasure, hpoint] using hpar p
  obtain ⟨c, hc⟩ := interp_reference_image h5 h4 hodd hν₀ ht₀ hFine hCoarse
  refine ⟨⟨hstep, hFine, hCoarse, fun u hu p => ⟨(hdata u hu p).1, (hpar' p).1 u hu⟩⟩,
    ⟨hbase, fun u hu => (hmix u hu).1⟩, ⟨fun p => (hpar' p).2.1, ?_, ?_⟩, ?_⟩
  · refine ⟨c + H 0, fun p => ?_⟩
    have he := (hpar' p).2.2.1
    have h0Image :
        -Real.log (∫ x, Real.exp (-conditionalPotential b (Uu 0) p x)) =
          refQuad b (m + 1) n ν ((b : ℝ)^2 * t) p + c := by
      rw [hU₀, ← rgStep_eq b U ((stepDomain_iff_hasGibbsDensity b U).mpr
          (fun p => hU₀ ▸ (hdata 0 hzero p).1)) p]
      exact hc p
    change -Real.log (∫ x, Real.exp (-conditionalPotential b (Uu 1) p x)) = _ at he
    rw [h1Image p, h0Image] at he
    change rgStep b n H p - H 0 = (refQuad b (m + 1) n ν ((b : ℝ)^2 * t) p + c) +
      (∫ x, V x ∂μ 0 p) - 1 / 2 * jointCumulant (μ 0 p) ![V, V] +
      (∫ u in (0 : ℝ)..1, (1 - u)^2 / 2 * jointCumulant (μ u p) ![V, V, V]) at he
    change rgStep b n H p = refQuad b (m + 1) n ν ((b : ℝ)^2 * t) p +
      (∫ x, V x ∂μ 0 p) - 1 / 2 * jointCumulant (μ 0 p) ![V, V] +
      (∫ u in (0 : ℝ)..1, (1 - u)^2 / 2 * jointCumulant (μ u p) ![V, V, V]) + (c + H 0)
    linarith only [he]
  · intro F hF p
    exact (hpar' p).2.2.2 F (interp_function_growth hF)
  · intro k F hF
    have hD₀ (p : TorusField n) : HasGibbsDensity (conditionalPotential b U p) :=
      hU₀ ▸ (hdata 0 hzero p).1
    have hM₀ (p : TorusField n) (a : ℝ) :
        Integrable (fun x => Real.exp (a * ‖x‖)) (conditionalLaw b U p) :=
      hμ₀ p ▸ (hdata 0 hzero p).2 a
    have h := interp_reference_derivatives h5 h4 hodd hν₀ ht₀ hFine hCoarse hD₀ hM₀ k F hF
    rw [show interpEnergy b m (b * n) ν t H 0 = U from hU₀]
    exact h

end Phi44.Proofs
