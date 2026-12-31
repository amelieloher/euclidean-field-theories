module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.Foundations.Resolvent.Contraction
import Phi44Eps.Proofs.S16.Flux.Moments
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.CutBlock
import Phi44Eps.Proofs.S18A.Block.Cutoff
import Phi44Eps.Proofs.S18A.Block.EnergyLower
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.Means
import Phi44Eps.Proofs.S18A.Block.Rates
import Phi44Eps.Proofs.S18A.Block.UpperRate
import Phi44Eps.Proofs.S18A.Diffusion.Main
import Phi44Eps.Proofs.S18A.Diffusion.Prediction

/-!
# The lower bound of the rate of a block

Paper `paper/phi44eps.tex`, lines 7673–7715 (Step 3 of the proof of Proposition 18.1): if `S_{r,K}(ω) ∈ [1/16,1/8]` and `K` is large, then `e^{-αK} N_r/N_R ≤ C (1+K)¹³ ω`. The function `w₀ = ω(ω+A)⁻¹f` is cut off at the size `l² = 144A(1+K)`, and `exists_energy_lower` bounds the energy of the result from below.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

/-! ### The fourth moment of the resolvent -/

private theorem four_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 4 μ) (h : eLpNorm g 4 μ ≤ eLpNorm f 4 μ) :
    Integrable (fun x => g x ^ 4) μ ∧ ∫ x, g x ^ 4 ∂μ ≤ ∫ x, f x ^ 4 ∂μ := by
  have e (x : X) : ‖f x‖ ^ (4 : ℝ≥0∞).toReal = f x ^ 4 := by
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) _
  have h2 := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [e] at h2
  have h0 : 0 ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  have h3 := FluxBounds.integral_pow_four_le (Real.rpow_nonneg h0 _) (h.trans_lt hf : MemLp g 4 μ) (h.trans h2.le)
  refine ⟨h3.1, h3.2.trans_eq ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ENNReal.toReal_ofNat]
  norm_num

private theorem resolvent_contr {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hB : IsUnit B.det) (hU : IsGibbsEnergy U) {μ : Measure (X → ℝ)} (hμ : μ = gibbsMeasure U) {ω : ℝ} (hω : 0 < ω)
    (F : Lp ℝ 2 μ) : eLpNorm (diffusionResolvent B μ ω F) 4 μ ≤ eLpNorm F 4 μ := by
  subst hμ
  exact ((semigroupContraction X B U hB hU.contDiff hU.isProbabilityMeasure F).1 4 (by norm_num)).2 ω hω

/-- The class of `f` is `f`. Copied from `S18A/Diffusion/Main.lean`, where it is private. -/
private theorem coeFn_farClass {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r R : ℝ} (h : MemLp (farPrediction N ε g lam r R) 2 (blockObsLaw N ε g lam r R)) :
    farClass N ε g lam r R =ᵐ[blockObsLaw N ε g lam r R] farPrediction N ε g lam r R := by
  rw [farClass, toL2, dite_eq_left h]
  exact h.coeFn_toLp

/-! ### Inequalities between numbers -/

private theorem size_scalar {A K : ℝ} (hA : 1 ≤ A) (hK : 0 ≤ K) : 2 ≤ √(144 * A * (1 + K)) ∧ √(144 * A * (1 + K)) ≤ 144 * A * (1 + K) ∧ √(144 * A * (1 + K)) ^ 2 / (8 * A) = 18 * (1 + K) := by
  have h0 : 144 ≤ 144 * A * (1 + K) := by nlinarith
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), ?_, ?_⟩
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  · rw [Real.sq_sqrt (by linarith)]
    field_simp
    ring

private theorem exp_split {b K : ℝ} (hb : 0 < b) (h : b ≤ K) : (1 + K) ^ 13 * Real.exp (-(18 * (1 + K))) ≤ Real.exp (-(4 * K)) * b⁻¹ := by
  have h1 : (1 + K) ^ 13 ≤ Real.exp (13 * (1 + K)) := by
    rw [show 13 * (1 + K) = ((13 : ℕ) : ℝ) * (1 + K) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 + K)]) _
  calc _ ≤ Real.exp (13 * (1 + K)) * Real.exp (-(18 * (1 + K))) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-(4 * K)) * Real.exp (-(1 * K)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_le_inv le_rfl hb h) (Real.exp_pos _).le

/-- The error of the cutoff is half of the left side for large `K`. -/
private theorem absorb_scalar {D A K X V ω l Q q : ℝ} (hD : 0 < D) (hA : 1 ≤ A) (hK : 576 * D * A ^ 9 ≤ K) (hV : 0 < V) (hl : l ≤ 144 * A * (1 + K)) (hX : Real.exp (-(4 * K)) ≤ A * X) (hq : q ≤ ω * (1 / 8 * V))
    (h1 : X * V ≤ D * (l * (1 + K) ^ 12) * Q) (hQ0 : 0 ≤ Q) (h2 : Q ≤ 2 * q + 2 * A ^ 3 * Real.exp (-(18 * (1 + K))) * (A ^ 4 * V)) : X ≤ 72 * A * D * (1 + K) ^ 13 * ω := by
  have hA0 : 0 < A := by linarith
  have hb : 0 < 576 * D * A ^ 9 := by positivity
  have hK0 : 0 ≤ K := hb.le.trans hK
  have h3 : X * V ≤ D * (144 * A * (1 + K) * (1 + K) ^ 12) * (2 * (ω * (1 / 8 * V)) + 2 * A ^ 3 * Real.exp (-(18 * (1 + K))) * (A ^ 4 * V)) :=
    h1.trans (mul_le_mul (by gcongr) (h2.trans (by linarith)) hQ0 (by positivity))
  have h4 : X ≤ 36 * A * D * (1 + K) ^ 13 * ω + 288 * D * A ^ 8 * ((1 + K) ^ 13 * Real.exp (-(18 * (1 + K)))) := by
    refine le_of_mul_le_mul_right (h3.trans_eq ?_) hV
    ring
  have h5 : 288 * D * A ^ 8 * ((1 + K) ^ 13 * Real.exp (-(18 * (1 + K)))) ≤ 1 / 2 * X := by
    calc _ ≤ 288 * D * A ^ 8 * (A * X * (576 * D * A ^ 9)⁻¹) :=
          mul_le_mul_of_nonneg_left ((exp_split hb hK).trans (mul_le_mul_of_nonneg_right hX (inv_nonneg.2 hb.le))) (by positivity)
      _ = 576 * D * A ^ 9 * (576 * D * A ^ 9)⁻¹ * (1 / 2 * X) := by
          generalize (576 * D * A ^ 9)⁻¹ = y
          ring
      _ = _ := by rw [mul_inv_cancel₀ hb.ne', one_mul]
  linarith

private theorem tail_scalar {A K V S : ℝ} (hA : 1 ≤ A) (hV : 0 ≤ V) (hK : 320000 * A ^ 6 ≤ K) (hS : 1 / 16 * ((1 - (1 / 400) ^ 2) * V) ≤ S) : 1 / 20 * V ≤ S - A * Real.exp (-(18 * (1 + K))) * (A ^ 4 * V) := by
  have hA0 : 0 < A := by linarith
  have h5 : A ^ 5 ≤ A ^ 6 := pow_le_pow_right₀ hA (by norm_num)
  have a2 : Real.exp (-(18 * (1 + K))) ≤ (320000 * A ^ 6)⁻¹ :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_inv (show (1 : ℝ) ≤ 18 by norm_num) (show 0 < 320000 * A ^ 6 by positivity) hK)
  have a3 : A ^ 5 * (320000 * A ^ 6)⁻¹ ≤ 1 / 1000 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith [pow_pos hA0 6]
  have a4 : A * Real.exp (-(18 * (1 + K))) * (A ^ 4 * V) ≤ 1 / 1000 * V := by
    calc _ = A ^ 5 * Real.exp (-(18 * (1 + K))) * V := by ring
      _ ≤ A ^ 5 * (320000 * A ^ 6)⁻¹ * V := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right a3 hV
  linarith

variable {c₁ A Rmax r : ℝ} {M : ObsModel}

/-- **The function `w₀ = ω(ω+A)⁻¹f`** (lines 7674–7680). -/
private theorem exists_resolvent (I : ObsInputs c₁ A M Rmax) (hr : 4 * M.s₀ ≤ r) {K ω : ℝ} (hK : 0 < K) (hR : A * (r * Real.exp K) ≤ Rmax) (hω : 0 < ω) (hS : staticCorr M.N M.ε M.g M.lam r K ω ∈ Set.Icc (1 / 16 : ℝ) (1 / 8))
    (hδ : 2 * A ^ 6 * (r / (r * Real.exp K)) ^ M.α ≤ (1 / 400 : ℝ) ^ 2) :
    ∃ (w : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K))) (W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K))),
      InFormDomain (blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K)) w W ∧ Integrable (fun k => w k ^ 4) (blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K)) ∧
      ∫ k, w k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) ≤ (A ^ 4 * farVar M (r * Real.exp K)) ^ 2 ∧
      1 / 16 * ((1 - (1 / 400) ^ 2) * farVar M (r * Real.exp K)) ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r (r * Real.exp K) k * w k ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) ∧
      ∫ k, w k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) ≤ 1 / 8 * farVar M (r * Real.exp K) ∧
      ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) ≤ ω * (1 / 8 * farVar M (r * Real.exp K)) := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hrR : r < r * Real.exp K := lt_mul_of_one_lt_right hr0 (Real.one_lt_exp_iff.2 hK)
  obtain ⟨-, e2, W, e3, e4⟩ := blockDiffusionFactsResolvent M.N M.ε M.g M.lam r K ω ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hK hω
  obtain ⟨hD, hU, hμ, -⟩ := BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR
  have hf2 := BlockDiffusion.memLp_farPrediction (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR (q := 2) (by norm_num)
  have hf4 := BlockDiffusion.memLp_farPrediction (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR (q := 4) (by norm_num)
  rw [← hμ] at hf2 hf4
  obtain ⟨-, b2, b3, -⟩ := second_moments I hr hrR hR (by norm_num) hδ (by norm_num)
  have k4 := (I.sizes r _ hr hrR.le hR).2.2.2.2.2.1
  obtain ⟨-, f2⟩ := four_prediction I hr hrR hR
  have c1 := resolvent_contr (BlockDiffusion.blockRoot_det hD) hU hμ hω (farClass M.N M.ε M.g M.lam r (r * Real.exp K))
  rw [eLpNorm_congr_ae (coeFn_farClass hf2)] at c1
  obtain ⟨c2, c3⟩ := four_le hf4 c1
  dsimp only at e2 e3 e4
  have hq : 0 ≤ ω⁻¹ * ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) :=
    mul_nonneg (inv_nonneg.2 hω.le) (integral_nonneg fun k => by simpa using hD.posSemidef.dotProduct_mulVec_nonneg (W k).ofLp)
  have hE0 : 0 ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r (r * Real.exp K) k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) := integral_nonneg fun _ => sq_nonneg _
  have hup := mul_le_mul hS.2 k4 hE0 (by norm_num)
  have hw0 : 0 ≤ ∫ k, diffusionResolvent (blockRoot M.N M.ε r (r * Real.exp K)) (blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K)) ω (farClass M.N M.ε M.g M.lam r (r * Real.exp K)) k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨_, W, e3, c2, c3.trans (f2.trans_eq (by ring)), ?_, by linarith, ?_⟩
  · rw [e2]
    exact mul_le_mul hS.1 b3 (mul_nonneg (by norm_num) (k4.trans' hE0)) (by linarith [hS.1])
  · rw [← inv_mul_le_iff₀ hω]
    linarith

/-- **The lower bound of the rate** (line 7715). -/
theorem exists_lower_rate {c₁ c₅ A C : ℝ} (hc : 0 < c₁) (hc' : c₁ ≤ 1 / 8) (hc5 : 0 < c₅) (hA1 : 1 ≤ A) (hAC : A ≤ C) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (M : ObsModel) (Rmax r K ω : ℝ), Inputs c₁ c₅ A C M Rmax → 4 * M.s₀ ≤ r → D ≤ K →
    C * (r * Real.exp K) ≤ Rmax → 0 < ω → staticCorr M.N M.ε M.g M.lam r K ω ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) →
      Real.exp (-(M.α * K)) * ((M.cost r).toReal / (M.cost (r * Real.exp K)).toReal) ≤ D * (1 + K) ^ 13 * ω := by
  obtain ⟨D₁, hD₁, H₁⟩ := exists_energy_lower hc hc' hc5 hA1 hAC
  have hA : 0 < A := one_pos.trans_le hA1
  have hA6 : 1 ≤ A ^ 6 := one_le_pow₀ hA1
  have hA9 : 0 < A ^ 9 := by positivity
  have hAD : 0 < A * D₁ := by positivity
  have hAD9 : 0 < D₁ * A ^ 9 := by positivity
  refine ⟨72 * A * D₁ + 576 * D₁ * A ^ 9 + 320000 * A ^ 6 + C + 2 * A ^ 2, by nlinarith [sq_nonneg A], fun M Rmax r K ω I hr hK hR hω hS => ?_⟩
  have hK1 : 576 * D₁ * A ^ 9 ≤ K := by nlinarith [sq_nonneg A]
  have hK2 : 320000 * A ^ 6 ≤ K := by nlinarith [sq_nonneg A]
  have hK3 : C ≤ K := by nlinarith [sq_nonneg A]
  have hK4 : 2 * A ^ 2 ≤ K := by nlinarith [sq_nonneg A]
  have hK0 : 0 < K := by linarith
  have hKe : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have hM := I.obs.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hrR : r < r * Real.exp K := lt_mul_of_one_lt_right hr0 (Real.one_lt_exp_iff.2 hK0)
  have hR0 : 0 < r * Real.exp K := hr0.trans hrR
  have hAR : A * (r * Real.exp K) ≤ Rmax := (mul_le_mul_of_nonneg_right hAC hR0.le).trans hR
  have hRm := I.obs.R_le hR0.le hAR
  obtain ⟨hα1, hα2⟩ := GoodRate.alpha_mem hM
  have hq := ratio_rpow (K := K) (α := M.α) hr0
  have hδ : 2 * A ^ 6 * (r / (r * Real.exp K)) ^ M.α ≤ (1 / 400 : ℝ) ^ 2 := hq ▸ delta_scalar hA1 (by linarith) hK2
  obtain ⟨w, W, h1, h2, h3, h4, h5, h6⟩ := exists_resolvent I.obs hr hK0 hAR hω hS hδ
  have hRr : r * Real.exp K / r = Real.exp K := by field_simp
  have hCr : C * r ≤ r * Real.exp K := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hK3.trans hKe) hr0.le
  have hrA : r ≤ r * Real.exp K / (2 * A ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hK4.trans hKe) hr0.le
  obtain ⟨hV, -⟩ := I.obs.wave_size (hr.trans hrR.le) hAR
  obtain ⟨-, hNr, hNR⟩ := I.cost_facts hr hrR.le hR
  obtain ⟨-, hNR0, -⟩ := I.cost_facts (hr.trans hrR.le) le_rfl hR
  rw [hRr] at hNR
  obtain ⟨l1, l2, l3⟩ := size_scalar hA1 hK0.le
  obtain ⟨-, f1⟩ := four_prediction I.obs hr hrR hAR
  have f0 := (four_prediction I.obs hr hrR hAR).1
  have hD := (BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR)
  have hf := BlockDiffusion.memLp_farPrediction (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR (q := 2) (by norm_num)
  rw [← hD.2.2.1] at hf
  obtain ⟨w', W', g1, g2, g3, g4, g5⟩ := I.obs.block_cut hc hr hrR hRm l1 (show 0 ≤ A ^ 4 * farVar M (r * Real.exp K) by positivity) h1 h2 h3 hf f0 (f1.trans_eq (by ring))
  rw [l3] at g4 g5
  have hpos (V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K))) (k : M.Fld) : 0 ≤ (V k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (V k).ofLp) := by
    simpa using hD.1.posSemidef.dotProduct_mulVec_nonneg (V k).ofLp
  have hind : ∫ k, {k | M.size r 0 k ≤ 2 * √(144 * A * (1 + K))}.indicator (fun k => (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (W k).ofLp)) k ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) ≤
      ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) :=
    integral_mono_of_nonneg (ae_of_all _ fun k => Set.indicator_nonneg (fun k _ => hpos W k) k) (integrable_form (memLp_coord W) (memLp_coord W) _)
      (ae_of_all _ fun k => Set.indicator_le_self' (fun _ _ => hpos W k) k)
  have hpair := (tail_scalar hA1 hV.le hK2 h4).trans (by linarith [(abs_le.1 g4).1] : _ ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r (r * Real.exp K) k * w' k ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K))
  have hlow := H₁ M Rmax r _ _ I hr hrR hR hCr hrA hδ (by linarith) w' W' g1 g2 (g3.trans h5) hpair
  rw [hRr, Real.log_exp, hq] at hlow
  have hfin := absorb_scalar hD₁ hA1 hK1 hV l2 (exp_le_ratio hα2 hK0.le hNR0 hNR) (hind.trans h6) hlow (integral_nonneg (hpos W')) g5
  refine hfin.trans ?_
  have : 0 ≤ (576 * D₁ * A ^ 9 + 320000 * A ^ 6 + C + 2 * A ^ 2) * ((1 + K) ^ 13 * ω) := by
    have : 0 < C := hA.trans_le hAC
    positivity
  linarith

end Phi44Eps.Proofs.BlockCostProof
