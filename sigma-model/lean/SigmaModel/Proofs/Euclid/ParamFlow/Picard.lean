module

public import SigmaModel.Proofs.Euclid.ParamFlow.PathComposition
public import SigmaModel.Proofs.Euclid.ParamFlow.PathIntegral
public import SigmaModel.Proofs.Euclid.ParamFlow.FixedPoint
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exponentially weighted Picard iteration and smooth parameter dependence for
the additive-noise ordinary integral equation, P2:L2625–2635. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open MeasureTheory Set Filter
open scoped Topology NNReal

noncomputable section

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ}

def weightPath (a : ℝ) : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) :=
  pathLinear ⟨fun t => Real.exp (a * (t : ℝ)) • ContinuousLinearMap.id ℝ E,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      continuous_const⟩

@[simp] theorem weightPath_apply (a : ℝ) (v : C(Icc 0 T,E)) (t : Icc 0 T) :
    weightPath a v t = Real.exp (a * (t : ℝ)) • v t := rfl

def pairPath : P × C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,P × E) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p.1,p.2 t), continuous_const.prodMk p.2.continuous⟩
      map_add' := by intros; ext t <;> rfl
      map_smul' := by intros; ext t <;> rfl }
    1 (fun p => by
      change ‖(⟨fun t => (p.1,p.2 t), continuous_const.prodMk p.2.continuous⟩ :
        C(Icc 0 T,P × E))‖ ≤ _
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg p)).mpr
      intro t
      change ‖(p.1,p.2 t)‖ ≤ ‖p‖
      exact max_le_max le_rfl (p.2.norm_coe_le_norm t))

@[simp] theorem pairPath_apply (p : P × C(Icc 0 T,E)) (t : Icc 0 T) :
    pairPath p t = (p.1,p.2 t) := rfl

/-- Picard operator in the weighted path variable. -/
def weightedPicard (hT : 0 ≤ T) (a : ℝ) (w : C(Icc 0 T,E)) (f : P → E → E)
    (hf : Continuous (Function.uncurry f)) (p : P × C(Icc 0 T,E)) : C(Icc 0 T,E) :=
  weightPath (-a) (w + pathIntegral hT
    ((⟨Function.uncurry f,hf⟩ : C(P × E,E)).comp (pairPath (p.1,weightPath a p.2))))

theorem weightedPicard_smooth [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (hT : 0 ≤ T) (a : ℝ) (w : C(Icc 0 T,E)) (f : P → E → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedPicard hT a w f hf.continuous) := by
  unfold weightedPicard
  have h := contDiff_pathComp (T := Icc 0 T) ⟨Function.uncurry f,hf.continuous⟩ hf
  have h' : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × C(Icc 0 T,E) =>
      pairPath (p.1,weightPath a p.2)) :=
    (pairPath (P := P) (E := E) (T := T)).contDiff.comp
      (contDiff_fst.prodMk ((weightPath a (E := E) (T := T)).contDiff.comp contDiff_snd))
  exact (weightPath (-a)).contDiff.comp
    (contDiff_const.add ((pathIntegral hT).contDiff.comp (h.comp h')))

theorem weightedPicard_apply (hT : 0 ≤ T) (a : ℝ) (w : C(Icc 0 T,E))
    (f : P → E → E) (hf : Continuous (Function.uncurry f))
    (p : P) (v : C(Icc 0 T,E)) (t : Icc 0 T) :
    weightedPicard hT a w f hf (p,v) t =
      Real.exp (-a * (t : ℝ)) •
        (w t + ∫ s in 0..(t : ℝ),
          f p (Real.exp (a * s) • v (projIcc 0 T hT s))) := by
  simp only [weightedPicard, weightPath_apply, ContinuousMap.add_apply]
  congr 1
  congr 1
  rw [pathIntegral_apply]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.2.1]
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
  change f p (Real.exp (a * (projIcc 0 T hT s : ℝ)) • v (projIcc 0 T hT s)) = _
  simp only [projIcc_of_mem hT hsT]

/-- A drift with Lipschitz constant K gives a contraction in exponential
path weights of rate 2*(K+1), on an interval of any length. -/
theorem weightedPicard_contract (hT : 0 ≤ T) (a : ℝ) (ha : 0 < a)
    (w : C(Icc 0 T,E)) (f : P → E → E) (hf : Continuous (Function.uncurry f))
    (p : P) {K : ℝ≥0} (hK : LipschitzWith K (f p)) (hKa : (K : ℝ) ≤ a / 2) :
    ContractingWith (1/2) (fun v => weightedPicard hT a w f hf (p,v)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro v v'
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro t
  change ‖weightedPicard hT a w f hf (p,v) t -
    weightedPicard hT a w f hf (p,v') t‖ ≤ _
  rw [weightedPicard_apply, weightedPicard_apply, ← smul_sub, add_sub_add_left_eq_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let g (v : C(Icc 0 T,E)) (s : ℝ) :=
    f p (Real.exp (a*s) • v (projIcc 0 T hT s))
  have hcont (v : C(Icc 0 T,E)) : Continuous (g v) :=
    hf.comp (continuous_const.prodMk
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (v.continuous.comp continuous_projIcc)))
  change Real.exp (-a * (t : ℝ)) *
      ‖(∫ s in 0..(t : ℝ), g v s) - ∫ s in 0..(t : ℝ), g v' s‖ ≤ _
  rw [← intervalIntegral.integral_sub ((hcont v).intervalIntegrable _ _)
    ((hcont v').intervalIntegrable _ _)]
  let C := (K : ℝ) * ‖v - v'‖
  have hle (s : ℝ) : ‖g v s - g v' s‖ ≤ C * Real.exp (a*s) := by
    refine (hK.norm_sub_le _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := (v-v').norm_coe_le_norm (projIcc 0 T hT s)
    change ‖v (projIcc 0 T hT s) - v' (projIcc 0 T hT s)‖ ≤ ‖v-v'‖ at h
    dsimp [C]
    calc
      _ ≤ (K : ℝ) * (Real.exp (a*s) * ‖v-v'‖) := by gcongr
      _ = _ := by ring
  have hint := intervalIntegral.integral_mono_on (μ := volume) t.2.1
    (((hcont v).sub (hcont v')).norm.intervalIntegrable _ _)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _) (fun s _ => hle s)
  refine (mul_le_mul_of_nonneg_left
    ((intervalIntegral.norm_integral_le_integral_norm t.2.1).trans hint)
    (Real.exp_pos _).le).trans ?_
  change Real.exp (-a * (t : ℝ)) * (∫ s in 0..(t : ℝ), C * Real.exp (a*s)) ≤ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ ha.ne',
    mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  have hex : Real.exp (-a * (t : ℝ)) * Real.exp (a * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hC : 0 ≤ C := mul_nonneg K.coe_nonneg (norm_nonneg _)
  calc
    _ ≤ Real.exp (-a * (t : ℝ)) * (C * (a⁻¹ * Real.exp (a * (t : ℝ)))) := by
      gcongr
      linarith
    _ = C * a⁻¹ := by calc
      _ = C * a⁻¹ * (Real.exp (-a * (t : ℝ)) * Real.exp (a * (t : ℝ))) := by ring
      _ = _ := by rw [hex, mul_one]
    _ ≤ _ := by
      change C * a⁻¹ ≤ (1/2 : ℝ) * ‖v-v'‖
      dsimp [C]
      rw [mul_comm (K : ℝ) ‖v-v'‖, mul_assoc, ← div_eq_mul_inv]
      have hh : (K : ℝ) / a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
      calc
        _ ≤ ‖v-v'‖ * (1/2) := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ = _ := mul_comm _ _

end

end SigmaModel.EuclidParamFlowTools
