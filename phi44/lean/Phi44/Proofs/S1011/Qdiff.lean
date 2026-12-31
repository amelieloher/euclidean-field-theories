module

public import Phi44.Statements.S1011.TwoTori
public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S1011.Qdiff.Window
import Phi44.Proofs.S1011.Qdiff.MatchedStep
import Phi44.Proofs.S1011.Qdiff.FlowIteration
import Phi44.Proofs.S1011.Qdiff.Terminal
import Phi44.Proofs.S1011.Qdiff.MatchedRow
import Phi44.Proofs.S1011.Qdiff.Reference
import Phi44.Proofs.S1011.Qdiff.Contraction
import Phi44.Proofs.S1011.Qdiff.StepError
import Phi44.Proofs.S1011.Qdiff.SourceBounds
import Phi44.Proofs.S1011.Qdiff.TensorCast
import Phi44.Proofs.S1011.Qdiff.Readout
import Phi44.Proofs.S8a.StepCCont.Quartic
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Tactic.Ring
import Phi44.Proofs.S8b.Coef.StepNStiffness
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lemma 11.6, the quartic part of the difference
(paper lines 3638–3673). -/

open Filter MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem qdiff_transport_comp {N N' N'' : ℕ} (e : N = N') (e' : N' = N'')
    (H : TorusField N → ℝ) :
    transportEnergy e' (transportEnergy e H) = transportEnergy (e.trans e') H := by
  subst N'
  subst N''
  rfl

private theorem qdiff_half_threshold {C : ℝ} (hC : 0 < C) :
    ∀ᶠ b : ℕ in atTop, C * (b : ℝ)⁻¹ ≤ 1 / 2 := by
  obtain ⟨B, hB⟩ := exists_nat_ge (2 * C)
  filter_upwards [eventually_ge_atTop B] with b hb
  have hb' : (B : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := by linarith
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ hb₀).mpr (by linarith)

private theorem qdiff_odd_stiffness {ν : ℝ} (hν : |ν - 1| ≤ 1 / 4) :
    ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hν
  exact ⟨by linarith, by linarith⟩

private theorem qdiff_widen_stiffness {ν : ℝ} (hν : ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)) :
    ν ∈ Set.Icc (1 / 2 : ℝ) 2 :=
  ⟨(by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hν.1, hν.2.trans (by norm_num)⟩

/-- Lemma 11.6 of the pinned manuscript. -/
public theorem quarticDifference_of (h1 : Phi44.TwoToriSameLevels.Stmt)
    (_h2 : Phi44.TunedEnergies.partProfile.Stmt) (h3 : Phi44.TunedMass.Stmt)
    (h4 : Phi44.ConsecutiveLevels.Stmt) (h5 : Phi44.ReferenceTotals.partRef.Stmt)
    (h6 : Phi44.QuarticStep.Stmt) (h7 : Phi44.StepKernels.Stmt) (h8 : Phi44.FlowCoefficients.Stmt)
    (h9 : Phi44.JContraction.partI.Stmt) (h10 : Phi44.GaussianReference.Stmt)
    (h11 : Phi44.FlowDomain.Stmt) : Phi44.QuarticDifference.Stmt := by
  obtain ⟨cL, hcL, rL, hrL, hLevels⟩ := h4
  obtain ⟨rP, hrP, P, hP, hProfile⟩ := qdiff_profile_norm_bounds h10
  obtain ⟨rJ, hrJ, J, hJ, hLink⟩ := coef_refJ_stiffness h10 referenceChainCompose
  obtain ⟨V, hV, hCovMove⟩ := qdiff_covariance_stiffness h5
  obtain ⟨_, _, B, hB, hGaussian⟩ := h10
  unfold TunedMass.Stmt at h3
  unfold QuarticStep.Stmt at h6
  obtain ⟨r, h3, h6⟩ := (h3.and h6).exists
  obtain ⟨k, h3, h6⟩ := (h3.and h6).exists
  obtain ⟨d, h3, h6⟩ := (h3.and h6).exists
  obtain ⟨L, h3, h6⟩ := (h3.and h6).exists
  unfold QuarticDifference.Stmt TwoToriSameLevels.Stmt TunedSetup.Eventually at *
  unfold StepKernels.Stmt at h7
  unfold FlowCoefficients.Stmt at h8
  unfold JContraction.partI.Stmt at h9
  filter_upwards [h1, h3, h6, h7, h8, h9, Ioc_mem_nhdsGT hrL, Ioc_mem_nhdsGT hrP,
    Ioc_mem_nhdsGT hrJ] with ρ h1 h3 h6 h7 h8 h9 hρL hρP hρJ
  have hρ := hρL.1
  obtain ⟨CJ, hCJ, h9⟩ := h9 ρ ⟨hρ, le_rfl⟩
  filter_upwards [h1] with kap h1
  filter_upwards [h1, h3, h6, h8, h9, eventually_ge_atTop (3 : ℕ), qdiff_half_threshold (hCJ 4)] with
    b h1 h3 h6 h8 h9 hb hhalf
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨CL, hCL, _, hLong⟩ := hLevels ρ hρL b hb hodd
  obtain ⟨_, _, Kₙ, hKₙ, hKernel⟩ := h7 b hb hodd
  have hP' := hProfile ρ hρP b hb hodd
  have hJ' := hLink b hb hodd
  have hCov := hCovMove b hb hodd
  have hGauss := (hGaussian b hb hodd).1
  have hT := h9 hodd
  filter_upwards [h1 bpos hodd, h3 hodd, h6 hodd, h8 hodd,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ h1 h3 h6 h8 hθ
  obtain ⟨L', h3, h6⟩ := (h3.and h6).exists
  obtain ⟨s, h3, h6⟩ := (h3.and h6).exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, h3, hK⟩ := ((h3 Q hratio).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨cG, hcG, CG, hCG, h3⟩ := h3
  obtain ⟨cN, hcN, CN, hCN, hCoef⟩ := h8 Q hratio
  obtain ⟨_, _, h6⟩ := h6 Q hratio K hK 1 le_rfl
  have hW : Tendsto (fun W : ℝ => CG * W) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hCG).2 tendsto_id
  filter_upwards [h1 Q Qpos hratio, h3] with Cbar h1 h3
  filter_upwards [h1, h3, hW.eventually h6, eventually_ge_atTop (0 : ℝ)] with W h1 h3 h6 hW₀
  obtain ⟨cT, hcT, CT, hCT, h1⟩ := h1
  obtain ⟨E, hE, h6⟩ := h6
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, W, bpos, Qpos⟩
  let a : AdmConstants := ⟨r, ρ, k * d, d, L, L', s, θ⟩
  let c := min cT (min cL (min cN (Real.log (3 / 2) / Real.log b)))
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hc : 0 < c := lt_min hcT (lt_min hcL (lt_min hcN
    (div_pos (Real.log_pos (by norm_num)) (Real.log_pos hb'))))
  have hc₁ : c ≤ cT := min_le_left _ _
  have hc₂ : c ≤ cL := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ cN := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₄ : (b : ℝ) ^ c ≤ 3 / 2 := by
    have hh : c ≤ Real.log (3 / 2) / Real.log b :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hb'), ← Real.le_log_iff_exp_le (by norm_num)]
    rw [mul_comm]
    exact (le_div_iff₀ (Real.log_pos hb')).mp hh
  let S := convexExpMass (ρ / 4) ^ 4
  let G := 2 * convexExpMass ρ ^ 2 *
    (1 + 2 * (2 * B) * (2 * Real.exp (B / 2) * convexExpMass ρ) * convexExpMass ρ ^ 2)
  let R := 1 + 2 * CG / cG
  let U := max 2 (max CT (max CL (max CN (max E (max (CG * W) (max Kₙ
    (max J (max P (max V (max B (max S (max G (max R (convexExpMass (ρ / (4 * b)) ^ 4))))))))))))))
  have hU : 2 ≤ U := le_max_left _ _
  have hU₁ : 1 ≤ U := (by norm_num : (1 : ℝ) ≤ 2).trans hU
  have hU₀ : 0 < U := (by norm_num : (0 : ℝ) < 2).trans_le hU
  let NC := U ^ 2 + 81 * U ^ 4
  let ND := U ^ 2 + 81 * (U ^ 2 + 3 * U ^ 2) * U ^ 3 + (81 * U ^ 2 + 81 ^ 2 * U ^ 5) * U ^ 2
  let Cstep := U * (1 + U ^ 3) + 4 * U ^ 10 + 16 * ND + 32 * U ^ 2 * NC
  let CF := 4 * U ^ 2 + 6 * Cstep * (512 * U ^ 6 + 2)
  let CP := U ^ 4 + 4 * U ^ 5 * (U ^ 2 + 1) + 4 * U ^ 3
  let CB := U ^ 7 * (U ^ 4 + 2 * U ^ 2) + U ^ 8
  let C := 1 + CF + 6 * CP + U ^ 7 + CB
  have hCstep : 0 ≤ Cstep := by dsimp only [Cstep, NC, ND]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hCB : 0 ≤ CB := by dsimp only [CB]; positivity
  refine ⟨c, hc, C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [h1, h3, h6, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with g h1 h3 h6 hg
  intro T m hm
  change TunedFlow D g at T
  obtain ⟨M₀, hM₀⟩ := h1 T m hm
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨hdepth, hcoord, hflow, _, hmatrix⟩ := hM₀ M hM
  have hdata (M : ℕ) (hM : 1 ≤ M) :
      ∀ j ≤ M, ∃ r : ℝ,
        InWindow b j (D.levSide M j) a (schedAt b M θ j) K (CG * W) g 0
          (flowEnergy b Q M (T.lam M) g j) (T.nu M j) r (T.coup M j) ∧
        cG / (g⁻¹ + j) ≤ T.coup M j ∧ T.coup M j ≤ CG / (g⁻¹ + j) := by
    let s₀ := Stop.last b θ M hM hb hodd hθ.1
    apply qdiff_tuned_window T hM s₀ rfl rfl
    intro mass hmass
    obtain ⟨α, β, hα, hβ, hu, hw⟩ := (h3 M s₀).2 mass hmass
    refine ⟨α, β, hα, hβ, hu, fun ν r gm hf => ?_⟩
    obtain ⟨hw, _, _, _, hc⟩ := hw ν r gm hf
    exact ⟨fun j hj => (hw j hj).2.2.2, fun j hj => ⟨(hc j hj).2.2.2.1, (hc j hj).2.2.2.2.1⟩⟩
  have hdA := hdata M (by omega)
  have hdB := hdata (M - 1) (by omega)
  have hνm : T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    obtain ⟨_, h, _⟩ := hdA m (by omega)
    exact h.2.2.1.2.1
  refine ⟨hdepth, flowInDomain_of_flowDomain h11 _ _ _ hg.1,
    flowInDomain_of_flowDomain h11 _ _ _ hg.1, hνm, ?_⟩
  let N := D.levSide M
  let t := schedAt b M θ
  let H₁ (j : ℕ) := flowEnergy b Q M (T.lam M) g j
  let H₂ (j : ℕ) := primeEnergy T M j
  let v := T.nu M
  let v' := primeNu T M
  let x := T.coup M
  let x' := primeG T M
  let Z := x m ^ 3
  let ε (j : ℕ) := D.ell j ^ (-c)
  let F₁ (j : ℕ) := coordF4 b j (N j) (t j) (H₁ j) (v j) (x j)
  let F₂ (j : ℕ) := coordF4 b (j - 1) (N j) (t j) (H₂ j) (v' j) (x' j)
  let F (j : ℕ) := fun xs => F₁ j xs - F₂ j xs
  have ha (j : ℕ) (hj : j ≤ 2 * m + 1) : ∃ r : ℝ,
      InWindow b j (N j) a (t j) K (CG * W) g 0 (H₁ j) (v j) r (x j) ∧
      cG / (g⁻¹ + j) ≤ x j ∧ x j ≤ CG / (g⁻¹ + j) :=
    hdA j (by omega)
  have hβ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m + 1) : ∃ r : ℝ,
      InWindow b (j - 1) (N j) a (t j) K (CG * W) g 0 (H₂ j) (v' j) r (x' j) ∧
      cG / (g⁻¹ + (j - 1 : ℕ)) ≤ x' j ∧ x' j ≤ CG / (g⁻¹ + (j - 1 : ℕ)) := by
    obtain ⟨r, hw, hlow, hhigh⟩ := hdB (j - 1) (by omega)
    rw [qdiff_prime_sched _ _ _ _ hj (by omega)] at hw
    refine ⟨r, ?_, hlow, hhigh⟩
    simp only [H₂, primeEnergy, dite_eq_left hj]
    exact qdiff_transport_window (prime_side_eq Q b M j hj) hw
  have hs₁ (j : ℕ) (hj : j ≤ 2 * m + 1) : v j ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
    obtain ⟨_, hw, _⟩ := ha j hj
    exact qdiff_odd_stiffness hw.2.2.2.2.2.2.1
  have hs₂ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m + 1) :
      v' j ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
    obtain ⟨_, hw, _⟩ := hβ j hj hj'
    exact qdiff_odd_stiffness hw.2.2.2.2.2.2.1
  have hx (j : ℕ) (hj : j ≤ 2 * m + 1) : 0 < x j ∧ x j ≤ 2 * g := by
    obtain ⟨_, hw, _⟩ := ha j hj
    exact ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1⟩
  have hx' (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m + 1) : 0 < x' j ∧ x' j ≤ 2 * g := by
    obtain ⟨_, hw, _⟩ := hβ j hj hj'
    exact ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1⟩
  have hratio' (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m + 1) : x' j ≤ R * x j := by
    obtain ⟨_, _, hlow, _⟩ := ha j hj'
    obtain ⟨_, _, _, hhigh⟩ := hβ j hj hj'
    have h := qdiff_coupling_shift hg.1 (hg.2.trans (by norm_num)) hcG hCG.le
      (show j - 1 ≤ j by omega) hhigh hlow
    rw [show j - (j - 1) = 1 by omega, Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp only [R]; ring_nf; linarith only []) (hx j hj').1.le)
  have hEven (j : ℕ) : Even (N j) := hratio.2.2.1.mul_right _
  have ht (j : ℕ) (hj : j ≤ 2 * m + 1) : t j ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ t j * (N j : ℝ) ^ 2 := by
    obtain ⟨_, hw, _⟩ := ha j hj
    have hc := hw.2.2.1.1
    exact ⟨⟨hc.1.1, hc.1.2.trans (hθ.2.trans (by norm_num))⟩, hc.2.1⟩
  have hsmall (j : ℕ) (hj : j ≤ 2 * m) : t j ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
    let s₀ := Stop.last b θ M (by omega) hb hodd hθ.1
    have he : t (j + 1) = (b : ℝ) ^ 2 * t j := s₀.sched_succ bpos.ne' j
    refine ⟨(ht j (by omega)).1.1, ?_⟩
    rw [← one_div, le_div_iff₀ (show (0 : ℝ) < (b : ℝ) ^ 2 by positivity),
      mul_comm, ← he]
    exact (ht (j + 1) (by omega)).1.2
  have hga (l j : ℕ) (hj : j ≤ 2 * m + 1) (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
      (refCov b l (N j) ν (t j)).PosDef ∧
      ∀ p q, |refCov b l (N j) ν (t j) p q| ≤ B := by
    have z := hGauss (N j) (hEven j) l ν hν (t j) (ht j hj).1
    refine ⟨z.1, fun p q => (z.2.2.2.2.2.2.2.1 (ht j hj).2 p q).trans ?_⟩
    apply div_le_self hB.le
    exact one_le_pow₀ (le_add_of_nonneg_right (coercive_dist_nonneg p q))
  have hCTU : CT ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hCLU : CL ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hCNU : CN ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hEU : E ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hRU : R ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hWU : CG * W ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hKₙU : Kₙ ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hSU : S ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hGU : G ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hVU : V ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hPU : P ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hUJ : J ≤ U := by simp only [U, le_max_iff, le_refl, true_or, or_true]
  have hUK : convexExpMass (ρ / (4 * b)) ^ 4 ≤ U := by
    simp only [U, le_max_iff, le_refl, or_true]
  clear_value U
  have hε₀ (j : ℕ) : 0 ≤ ε j := by dsimp only [ε, TunedSetup.ell]; positivity
  have hε₁ (j : ℕ) : ε j ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb'.le) (neg_nonpos.mpr hc.le)
  have hdecay {c' : ℝ} (hc' : c ≤ c') (j : ℕ) : ((b : ℝ) ^ j) ^ (-c') ≤ ε j :=
    qdiff_decay_mono hc' j
  have hdecaym {j : ℕ} (hj : m ≤ j) : ε j ≤ ε m :=
    Real.rpow_le_rpow_of_nonpos (pow_pos (zero_lt_one.trans hb') _) (pow_le_pow_right₀ hb'.le hj) (neg_nonpos.mpr hc.le)
  have hcoordU (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m) :
      |v j - v' j| + |x j - x' j| ≤ U * (x j ^ 2 + Z) :=
    (hcoord j hj hj').trans (mul_le_mul_of_nonneg_right hCTU
      (add_nonneg (sq_nonneg _) (pow_nonneg (hx m (by omega)).1.le _)))
  have hrest := fun (j : ℕ) (hj : j ≤ 2 * m + 1) => ha j hj
  have hnormA (j : ℕ) (hj : j ≤ 2 * m + 1) : norm4 ρ (F₁ j) ≤ U ^ 2 * x j ^ 2 := by
    obtain ⟨_, hw, _⟩ := hrest j hj
    have h := qdiff_norm_env hρ (by positivity : 0 ≤ (CG * W) * x j ^ 2) hw.2.2.2.1.2.2.1
    refine h.trans ?_
    change CG * W * x j ^ 2 * S ≤ U ^ 2 * x j ^ 2
    calc
      _ = ((CG * W) * S) * x j ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [pow_two]; gcongr) (sq_nonneg _)
  have hnormB (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m + 1) :
      norm4 ρ (F₂ j) ≤ U ^ 2 * x' j ^ 2 := by
    obtain ⟨_, hw, _⟩ := hβ j hj hj'
    have h := qdiff_norm_env hρ (by positivity : 0 ≤ (CG * W) * x' j ^ 2) hw.2.2.2.1.2.2.1
    refine h.trans ?_
    change CG * W * x' j ^ 2 * S ≤ U ^ 2 * x' j ^ 2
    calc
      _ = ((CG * W) * S) * x' j ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [pow_two]; gcongr) (sq_nonneg _)
  have hzero (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * m + 1) :
      TensorTranslationInvariant (F j) ∧ tensorTotal (F j) = 0 := by
    obtain ⟨_, hw, _⟩ := ha j hj'
    obtain ⟨_, hw', _⟩ := hβ j hj hj'
    have hz := stepCCont_coordF4_properties hw.2.2.1
      (hga j j hj' (v j) (qdiff_widen_stiffness (hs₁ j hj'))).1
    have hz' := stepCCont_coordF4_properties hw'.2.2.1
      (hga (j - 1) j hj' (v' j) (qdiff_widen_stiffness (hs₂ j hj hj'))).1
    refine ⟨fun y xs => ?_, ?_⟩
    · exact congrArg₂ (· - ·) (hz.1 y xs) (hz'.1 y xs)
    · simp only [F, tensorTotal, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hz.2.trans hz'.2.symm)
  let e (j : ℕ) (hj : j ≤ 2 * m) : N j = b * N (j + 1) :=
    levelSide_succ Q b M j (by omega)
  have htNext (j : ℕ) (hj : j ≤ 2 * m) : t (j + 1) = (b : ℝ) ^ 2 * t j := by
    let s₀ := Stop.last b θ M (by omega) hb hodd hθ.1
    exact s₀.sched_succ bpos.ne' j
  have hstepA (j : ℕ) (hj : j ≤ 2 * m) :
      qdiffStepError b j (N (j + 1)) ρ (t j) (t (j + 1)) (v j) (x j)
        (v (j + 1)) (x (j + 1)) (transportEnergy (e j hj) (H₁ j)) (H₁ (j + 1)) ≤
        E * x j ^ 3 := by
    let s₀ := Stop.last b θ M (by omega) hb hodd hθ.1
    obtain ⟨r₁, hw₁, _⟩ := ha j (by omega)
    obtain ⟨r₂, hw₂, _⟩ := ha (j + 1) (by omega)
    let H := transportEnergy (e j hj) (H₁ j)
    have hw := qdiff_transport_window (e j hj) hw₁
    have hh := h6 M s₀ j (show j < s₀.n by change j < M; omega) H (v j) r₁ (x j)
      0 le_rfl (by simpa only [one_mul] using (hx j (by omega)).1.le) hw
    have he : H₁ (j + 1) = rgStep b (N (j + 1)) H := by
      change flowEnergy b Q M (T.lam M) g (j + 1) = _
      rw [flowEnergy_succ _ _ _ _ _ _ (by omega), stepEnergy_eq _ _ _ _ _ _ (by omega)]
      rfl
    have hc₂ := hw₂.2.2.1
    rw [he] at hc₂
    have hh' := (hh.2.2.2 (v (j + 1)) r₂ (x (j + 1)) hc₂).1
    rw [he]
    change qdiffStepError b j (levelSide Q b M (j + 1)) ρ (s₀.sched j) (s₀.sched (j + 1))
      (v j) (x j) (v (j + 1)) (x (j + 1)) H (rgStep b (levelSide Q b M (j + 1)) H) ≤ _
    simpa only [qdiffStepError, qdiffNormalize, zero_mul, add_zero] using hh'
  have hstepB (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ 2 * m) :
      qdiffStepError b (j - 1) (N (j + 1)) ρ (t j) (t (j + 1)) (v' j) (x' j)
        (v' (j + 1)) (x' (j + 1)) (transportEnergy (e j hj) (H₂ j)) (H₂ (j + 1)) ≤
        E * x' j ^ 3 := by
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    let s₀ := Stop.last b θ (M - 1) (by omega) hb hodd hθ.1
    let N' := levelSide Q b (M - 1) (l + 1)
    let H := stepEnergy b Q (M - 1) (T.lam (M - 1)) g l
    let H' := flowEnergy b Q (M - 1) (T.lam (M - 1)) g (l + 1)
    have hd : l + 1 ≤ M - 1 := by omega
    let eo : N' = N (l + 1 + 1) := prime_side_eq Q b M (l + 1 + 1) (by omega)
    obtain ⟨r₁, hw₁, _⟩ := hdB l (by omega)
    obtain ⟨r₂, hw₂, _⟩ := hdB (l + 1) hd
    have hw := qdiff_transport_window (levelSide_succ Q b (M - 1) l hd) hw₁
    rw [← stepEnergy_eq _ _ _ _ _ _ hd] at hw
    have hh := h6 (M - 1) s₀ l (show l < s₀.n by change l < M - 1; omega) H (v' (l + 1)) r₁
      (x' (l + 1)) 0 le_rfl (by simpa only [one_mul] using (hx' (l + 1) (by omega) (by omega)).1.le) hw
    have hf : H' = rgStep b N' H := flowEnergy_succ _ _ _ _ _ _ hd
    have hc₂ := hw₂.2.2.1
    change IsCoords b (l + 1) N' θ (s₀.sched (l + 1)) H' (v' (l + 1 + 1)) r₂ (x' (l + 1 + 1)) at hc₂
    rw [hf] at hc₂
    have hh' := (hh.2.2.2 (v' (l + 1 + 1)) r₂ (x' (l + 1 + 1)) hc₂).1
    have hnative : qdiffStepError b l N' ρ (s₀.sched l) (s₀.sched (l + 1))
        (v' (l + 1)) (x' (l + 1)) (v' (l + 1 + 1)) (x' (l + 1 + 1)) H H' ≤ E * x' (l + 1) ^ 3 := by
      rw [hf]
      simpa only [qdiffStepError, qdiffNormalize, zero_mul, add_zero] using hh'
    have hmove := qdiff_transport_step_error eo l ρ (s₀.sched l) (s₀.sched (l + 1))
      (v' (l + 1)) (x' (l + 1)) (v' (l + 1 + 1)) (x' (l + 1 + 1)) H H'
    have hmove' := hmove.le.trans hnative
    have hcast : transportEnergy (congrArg (b * ·) eo) H =
        transportEnergy (e (l + 1) hj) (H₂ (l + 1)) := by
      let en := levelSide_succ Q b (M - 1) l hd
      let ep := prime_side_eq Q b M (l + 1) (by omega)
      let H₀ := flowEnergy b Q (M - 1) (T.lam (M - 1)) g l
      have hh : H = transportEnergy en H₀ := stepEnergy_eq _ _ _ _ _ _ hd
      have hh' : H₂ (l + 1) = transportEnergy ep H₀ := by
        simp only [H₂, primeEnergy, dite_eq_left (show 1 ≤ l + 1 by omega)]
        rfl
      calc
        _ = transportEnergy (en.trans (congrArg (b * ·) eo)) H₀ := by
          rw [hh]
          exact qdiff_transport_comp _ _ _
        _ = transportEnergy (ep.trans (e (l + 1) hj)) H₀ := rfl
        _ = _ := by
          rw [hh']
          exact (qdiff_transport_comp _ _ _).symm
    have hcast' : transportEnergy eo H' = H₂ (l + 1 + 1) := by
      simp only [H₂, primeEnergy, dite_eq_left (show 1 ≤ l + 1 + 1 by omega)]
      rfl
    have hmass (j : ℕ) : s₀.sched j = t (j + 1) := by
      change schedAt b (M - 1) θ j = schedAt b M θ (j + 1)
      simpa only [Nat.add_sub_cancel] using qdiff_prime_sched b M (j + 1) θ (by omega) (by omega)
    rw [hcast, hcast', hmass l, hmass (l + 1)] at hmove'
    exact hmove'
  have hpNorm (l j : ℕ) (hj : j ≤ 2 * m + 1) {ν ν' : ℝ}
      (hv : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hv' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2) :
      norm4 ρ (quarticProfile b l (N j) ν (t j)) ≤ U ^ 2 ∧
      norm4 ρ (fun xs => quarticProfile b l (N j) ν (t j) xs -
        quarticProfile b l (N j) ν' (t j) xs) ≤ U ^ 2 * |ν - ν'| := by
    have hh := hP' (N j) (hEven j) l (t j) (ht j hj).1 ν hv ν' hv'
    have h₀ : P * S ≤ U ^ 2 := by rw [pow_two]; gcongr
    exact ⟨hh.1.trans h₀, hh.2.trans (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))⟩
  have hPmatch (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ 2 * m + 1) {ν : ℝ}
      (hv : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
      norm4 ρ (fun xs => quarticProfile b j (N j) ν (t j) xs -
        quarticProfile b (j - 1) (N j) ν (t j) xs) ≤ U * ε j := by
    refine ((hLong (N j) (hEven j) j hj₀ ν hv (t j) (ht j hj).1).2).trans ?_
    exact mul_le_mul hCLU (hdecay hc₂ j) (by positivity) hU₀.le
  have hx₀ (j : ℕ) (hj : j ≤ 2 * m + 1) : x j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hx j hj).1.le, (hx j hj).2.trans (by linarith only [hg.2])⟩
  have hx₁ (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ 2 * m + 1) : x' j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hx' j hj₀ hj).1.le, (hx' j hj₀ hj).2.trans (by linarith only [hg.2])⟩
  have hZ : 0 ≤ Z := pow_nonneg (hx₀ m (by omega)).1 _
  have hZ₁ : Z ≤ 1 := pow_le_one₀ (hx₀ m (by omega)).1 (hx₀ m (by omega)).2
  have hεshift {j : ℕ} (hj : j ≤ 2 * m) : ε (j + 1) ≤ ε j :=
    Real.rpow_le_rpow_of_nonpos (pow_pos (zero_lt_one.trans hb') _)
      (pow_le_pow_right₀ hb'.le (Nat.le_succ j)) (neg_nonpos.mpr hc.le)
  have hcontraction (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ 2 * m) :
      norm4 ρ (F (j + 1)) ≤ 1 / 2 * norm4 ρ (F j) + Cstep * (x j ^ 3 + Z + ε j) := by
    let N' := N (j + 1)
    let w := v j
    let w' := v' j
    let y := x j
    let y' := x' j
    let A := refJ b j N' w (t j)
    let A' := refJ b (j - 1) N' w' (t j)
    let N₁ := stepN b j N' w (t j)
    let N₂ := stepN b (j - 1) N' w' (t j)
    let P₁ := quarticProfile b (j + 1) N' w (t (j + 1))
    let P₂ := quarticProfile b j N' w' (t (j + 1))
    let δ := y ^ 2 + Z + ε j
    have hy := hx₀ j (by omega)
    have hy' := hx₁ j hj₀ (by omega)
    have hyR : y' ≤ U * y := (hratio' j hj₀ (by omega)).trans (mul_le_mul_of_nonneg_right hRU hy.1)
    have hw := qdiff_widen_stiffness (hs₁ j (by omega))
    have hw' := qdiff_widen_stiffness (hs₂ j hj₀ (by omega))
    have hdis : |w - w'| + |y - y'| ≤ U * (y ^ 2 + Z) := hcoordU j hj₀ hj
    have hdisν : |w - w'| ≤ U * (y ^ 2 + Z) := (le_add_of_nonneg_right (abs_nonneg _)).trans hdis
    have hSize : 1 ≤ t j * ((b * N' : ℕ) : ℝ) ^ 2 := by
      rw [← e j hj]
      exact (ht j (by omega)).2
    have hn (l : ℕ) (ν : ℝ) (hv : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
        norm4 ρ (stepN b l N' ν (t j)) ≤ U ^ 2 := by
      have hh := hKernel N' (hEven (j + 1)) l ν hv (t j) (hsmall j hj) hSize
      have h := qdiff_norm_double_rate hρ hKₙ.le _
        (fun xs => (le_add_of_nonneg_right (abs_nonneg _)).trans (hh.2.2.2.2.2.1 xs))
      refine h.trans ?_
      change Kₙ * S ≤ U ^ 2
      rw [pow_two]
      exact mul_le_mul hKₙU hSU (by dsimp only [S]; positivity) hU₀.le
    have hPN : norm4 ρ P₂ ≤ U ^ 2 :=
      (hpNorm j (j + 1) (by omega) hw' hw').1
    have hTotal (l : ℕ) (ν : ℝ) (hv : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
        (1 / 81 : ℝ) ≤ tensorTotal (quarticProfile b l N' ν (t (j + 1))) := by
      obtain ⟨_, _, _, _, hh⟩ := h5
      exact qdiff_profile_total hb (ht (j + 1) (by omega)).1
        (hh b hb hodd N' (hEven (j + 1)) l ν hv (t (j + 1))
          (ht (j + 1) (by omega)).1 (ht (j + 1) (by omega)).2).2.2.2.2.2.2.1
    let s₀ := Stop.last b θ M (by omega) hb hodd hθ.1
    have hhCoef := hCoef M s₀ j (show j < s₀.n by change j < M; omega)
    have hND : norm4 ρ (fun xs => N₁ xs - N₂ xs) ≤ U ^ 2 * δ := by
      have ha := hhCoef.2.1 hj₀ w (hs₁ j (by omega))
      have hb₀ := (hhCoef.2.2 w (hs₁ j (by omega)) w' (hs₂ j hj₀ (by omega))).2 hj₀
      have he : (fun xs => N₁ xs - N₂ xs) = fun xs =>
          (N₁ xs - stepN b (j - 1) N' w (t j) xs) +
            (stepN b (j - 1) N' w (t j) xs - N₂ xs) := by funext xs; ring
      rw [he]
      refine qdiff_norm_triangle.trans ((add_le_add ha hb₀).trans ?_)
      have h₁ := mul_le_mul hCNU (hdecay hc₃ j) (by positivity) hU₀.le
      have h₂ := mul_le_mul hCNU hdisν (abs_nonneg _) hU₀.le
      have h₃ : U * ε j ≤ U ^ 2 * ε j :=
        mul_le_mul_of_nonneg_right (by rw [pow_two]; exact le_mul_of_one_le_right hU₀.le hU₁) (hε₀ _)
      exact (add_le_add (h₁.trans h₃) h₂).trans_eq (by dsimp only [δ]; ring)
    have hPD : norm4 ρ (fun xs => P₁ xs - P₂ xs) ≤ U ^ 3 * δ := by
      let P' := quarticProfile b (j + 1) N' w' (t (j + 1))
      have he : (fun xs => P₁ xs - P₂ xs) =
          fun xs => (P₁ xs - P' xs) + (P' xs - P₂ xs) := by funext xs; ring
      rw [he]
      refine qdiff_norm_triangle.trans ((add_le_add (hpNorm (j + 1) (j + 1) (by omega) hw hw').2
        (hPmatch (j + 1) (by omega) (by omega) hw')).trans ?_)
      have h₁ := mul_le_mul_of_nonneg_left hdisν (sq_nonneg U)
      have hUp : U ≤ U ^ 3 := by
        calc
          U ≤ U * U ^ 2 := le_mul_of_one_le_right hU₀.le (one_le_pow₀ hU₁)
          _ = _ := by ring
      have h₂ := mul_le_mul hUp (hεshift hj) (hε₀ _) (pow_nonneg hU₀.le 3)
      exact (add_le_add h₁ h₂).trans_eq (by dsimp only [δ]; ring)
    have hexp (p : TorusSite (b * N')) (q : TorusSite N') :
        Real.exp (-rJ * torusDist1 p (scaleSite b q) / b) ≤ qdiffKernel b ρ p q := by
      unfold qdiffKernel
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [neg_mul, neg_mul]
      exact neg_le_neg ((mul_le_mul_of_nonneg_left (levels_dist_le_dist1 _ _) hρ.le).trans
        (mul_le_mul_of_nonneg_right hρJ.2 (Nat.cast_nonneg _)))
    have hhA (l : ℕ) {ν : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
        (p : TorusSite (b * N')) (q : TorusSite N') :
        |refJ b l N' ν (t j) p q| ≤ U * qdiffKernel b ρ p q :=
      ((hJ' N' (hEven (j + 1)) l (t j) (hsmall j hj) ν hν ν hν p q).1).trans
        (mul_le_mul hUJ (hexp p q) (Real.exp_nonneg _) hU₀.le)
    let A₀ := refJ b (j - 1) N' w (t j)
    have ha₁ (p : TorusSite (b * N')) (q : TorusSite N') :
        |A p q - A₀ p q| ≤ U * ε j * qdiffKernel b ρ p q :=
      (hmatrix j hj₀ hj w hw p q).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCTU (hdecay hc₁ j)
          (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _) hU₀.le) (Real.exp_nonneg _))
    have ha₂ (p : TorusSite (b * N')) (q : TorusSite N') :
        |A₀ p q - A' p q| ≤ U * (U * (y ^ 2 + Z)) * qdiffKernel b ρ p q := by
      refine ((hJ' N' (hEven (j + 1)) (j - 1) (t j) (hsmall j hj) w hw w' hw' p q).2).trans ?_
      calc
        _ ≤ U * qdiffKernel b ρ p q * (U * (y ^ 2 + Z)) :=
          mul_le_mul (mul_le_mul hUJ (hexp p q) (Real.exp_nonneg _) hU₀.le) hdisν
            (abs_nonneg _) (mul_nonneg hU₀.le (Real.exp_nonneg _))
        _ = _ := by ring
    let f := qdiffCast (e j hj) (F₁ j)
    let f' := qdiffCast (e j hj) (F₂ j)
    have hTj := hT N' (hEven (j + 1)) j w hw (t j) (hsmall j hj) hSize
    have hcast : (fun xs => f xs - f' xs) = qdiffCast (e j hj) (F j) := rfl
    have hhalf' : norm4 ρ (contract (fun _ => A) (fun xs => f xs - f' xs)) ≤
        1 / 2 * norm4 ρ (fun xs => f xs - f' xs) := by
      rw [hcast]
      obtain ⟨htr, hz⟩ := qdiff_cast_properties (e j hj) (hzero j hj₀ (by omega))
      exact (hTj.2.2 _ htr hz).1.trans (mul_le_mul_of_nonneg_right hhalf qdiff_norm_nonneg)
    have hnf' : norm4 ρ f' ≤ U ^ 2 * y' ^ 2 := by
      change norm4 ρ (qdiffCast (e j hj) (F₂ j)) ≤ _
      rw [qdiff_cast_norm]
      exact hnormB j hj₀ (by omega)
    have hsA : norm4 ρ (fun xs => F₁ (j + 1) xs - contract (fun _ => A) f xs -
        w ^ 4 * y ^ 2 * qdiffNormalize N₁ P₁ xs) ≤ E * y ^ 3 := by
      have hh := hstepA j hj
      have hcast₁ : coordF4 b j (b * N') (t j) (transportEnergy (e j hj) (H₁ j)) w y = f :=
        qdiff_cast_coordF4 (e j hj) j (H₁ j) w (t j) y
      unfold qdiffStepError at hh
      rw [hcast₁, ← htNext j hj] at hh
      exact hh
    have hsB : norm4 ρ (fun xs => F₂ (j + 1) xs - contract (fun _ => A') f' xs -
        w' ^ 4 * y' ^ 2 * qdiffNormalize N₂ P₂ xs) ≤ E * y' ^ 3 := by
      have hh := hstepB j hj₀ hj
      have hcast₂ : coordF4 b (j - 1) (b * N') (t j) (transportEnergy (e j hj) (H₂ j)) w' y' = f' :=
        qdiff_cast_coordF4 (e j hj) (j - 1) (H₂ j) w' (t j) y'
      unfold qdiffStepError at hh
      rw [hcast₂, ← htNext j hj, Nat.sub_add_cancel hj₀] at hh
      change norm4 ρ (fun xs =>
        coordF4 b j N' (t (j + 1)) (H₂ (j + 1)) (v' (j + 1)) (x' (j + 1)) xs -
          contract (fun _ => A') f' xs - w' ^ 4 * y' ^ 2 * qdiffNormalize N₂ P₂ xs) ≤ E * y' ^ 3 at hh
      simpa only [F₂, Nat.add_sub_cancel] using hh
    have hh := qdiff_matched_row hρ hU₁ hEU hy hy' hyR
      (show w ∈ Set.Icc 0 2 from ⟨by linarith only [hw.1], hw.2⟩)
      (show w' ∈ Set.Icc 0 2 from ⟨by linarith only [hw'.1], hw'.2⟩)
      ⟨hZ, hZ₁⟩ ⟨hε₀ j, hε₁ j⟩ (hhA j hw) (hhA (j - 1) hw') ha₁ ha₂ hUK hnf'
      (hn _ _ hw') hPN (hTotal _ _ hw) (hTotal _ _ hw') hND hPD hdis hhalf' hsA hsB
    rw [hcast, qdiff_cast_norm] at hh
    exact hh
  intro i hmi hi
  have hi₀ : 1 ≤ i := hm.trans hmi
  have hy : 0 ≤ x m := (hx₀ m (by omega)).1
  have hxi : x i ≤ U * x m :=
    (hflow i hmi hi).1.trans (mul_le_mul_of_nonneg_right hCTU hy)
  have hxi' : x' i ≤ U ^ 2 * x m := by
    refine ((hratio' i hi₀ (by omega)).trans (mul_le_mul hRU hxi (hx₀ i (by omega)).1 hU₀.le)).trans_eq ?_
    ring
  have hboundF : norm4 ρ (F i) ≤ CF * (Z + ε m + (1 / 2 : ℝ) ^ m) := by
    have hbase : norm4 ρ (F 1) ≤ 2 * U ^ 2 := by
      refine (qdiff_norm_sub_bound (hnormA 1 (by omega)) (hnormB 1 le_rfl (by omega))).trans ?_
      rw [two_mul]
      exact add_le_add (mul_le_of_le_one_right (sq_nonneg U) (pow_le_one₀ (hx₀ 1 (by omega)).1 (hx₀ 1 (by omega)).2))
        (mul_le_of_le_one_right (sq_nonneg U) (pow_le_one₀ (hx₁ 1 le_rfl (by omega)).1 (hx₁ 1 le_rfl (by omega)).2))
    refine qdiff_flow_iteration (a := fun j => norm4 ρ (F j)) (b := b) hm hmi hU₀.le hCstep hc hc₄
      (fun j hj => (hx₀ j (by omega)).1) ?_ hbase
      (fun j hj₀ hj => hcontraction j hj₀ (by omega))
    intro j hj₀ hj
    obtain ⟨_, _, hlow, _⟩ := ha i (by omega)
    obtain ⟨_, _, _, hhigh⟩ := ha j (by omega)
    have hh := qdiff_coupling_shift hg.1 (hg.2.trans (by norm_num)) hcG hCG.le hj.le hhigh hlow
    have hR₀ : CG / cG ≤ U := by
      refine le_trans ?_ hRU
      have h : 0 ≤ CG / cG := div_nonneg hCG.le hcG.le
      dsimp only [R]
      rw [show 2 * CG / cG = 2 * (CG / cG) by ring]
      linarith only [h]
    exact (hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hR₀ (by positivity)) hxi
      (hx₀ i (by omega)).1 (by positivity))).trans_eq (by ring)
  let I := Z + ε m + (1 / 2 : ℝ) ^ m
  have hI : 0 ≤ I := add_nonneg (add_nonneg hZ (hε₀ m)) (by positivity)
  have hIz : Z ≤ I := by dsimp only [I]; linarith only [hε₀ m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  have hIe : ε m ≤ I := by dsimp only [I]; linarith only [hZ, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  have hv := qdiff_widen_stiffness (hs₁ i (by omega))
  have hv' := qdiff_widen_stiffness (hs₂ i hi₀ (by omega))
  have hν : |v i - v m| ≤ U * x m :=
    (hflow i hmi hi).2.1.trans (mul_le_mul_of_nonneg_right hCTU hy)
  obtain ⟨_, hw, _⟩ := ha i (by omega)
  obtain ⟨_, hw', _⟩ := hβ i hi₀ (by omega)
  have hH₁ : IsRegularEnergy (H₁ i) := hw.2.1.2.1
  have hH₂ : IsRegularEnergy (H₂ i) := hw'.2.1.2.1
  have hcov (l : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2)
      (u' : ℝ) (hu' : u' ∈ Set.Icc (1 / 2 : ℝ) 2) (p q : TorusSite (N i)) :
      |refCov b l (N i) u (t i) p q - refCov b l (N i) u' (t i) p q| ≤ U * |u - u'| :=
    (hCov (N i) (hEven i) l (t i) (ht i (by omega)).1 (ht i (by omega)).2 u hu u' hu' p q).trans
      (mul_le_mul_of_nonneg_right hVU (abs_nonneg _))
  have hlong (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (p q : TorusSite (N i)) :
      |refCov b i (N i) ν (t i) p q - refCov b (i - 1) (N i) ν (t i) p q| ≤ U * ε m :=
    ((hLong (N i) (hEven i) i hi₀ ν hν (t i) (ht i (by omega)).1).1 p q).trans
      (mul_le_mul hCLU ((hdecay hc₂ i).trans (hdecaym hmi))
        (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _) hU₀.le)
  refine ⟨fun ys => (qdiff_refAvg_sub hH₁ hH₂ ys).1, ?_⟩
  have hf : norm4 ρ (fun xs => coordF4 b i (N i) (t i) (H₁ i) (v i) (x i) xs -
      coordF4 b (i - 1) (N i) (t i) (H₂ i) (v' i) (x' i) xs) ≤ CF * I := hboundF
  have hh := qdiff_terminal (H₁ i) (H₂ i) hρ hU₀.le (mul_nonneg hCG.le hW₀)
    hWU hB.le hSU hGU (hε₀ m) hIz hIe (hx₀ m (by omega)) (hx₀ i (by omega)).1
    (hx₁ i hi₀ (by omega)).1 hxi hxi' hνm hv hv' hν
    ((le_add_of_nonneg_right (abs_nonneg (x i - x' i))).trans (hcoordU i hi₀ hi))
    ((hflow i hmi hi).2.2.1.trans (mul_le_mul_of_nonneg_right hCTU (sq_nonneg _)))
    (fun l ν hν => hga l i (by omega) ν hν) hcov hlong
    (fun u hu u' hu' => (hpNorm i i (by omega) hu hu').2)
    (fun u hu => (hPmatch i hi₀ (by omega) hu).trans (mul_le_mul_of_nonneg_left (hdecaym hmi) hU₀.le))
    hH₁ hH₂ hw.2.2.2.1.2.2.2.1 hw.2.2.2.1.2.2.2.2 hw'.2.2.2.1.2.2.2.1 hw'.2.2.2.1.2.2.2.2 hf
  refine hh.trans ?_
  change U ^ 7 * I + CB * I + (6 * (CP * I) + CF * I) ≤ C * I
  clear_value CF CP CB
  calc
    _ = (CF + 6 * CP + U ^ 7 + CB) * I := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only []) hI

end Phi44.Proofs
