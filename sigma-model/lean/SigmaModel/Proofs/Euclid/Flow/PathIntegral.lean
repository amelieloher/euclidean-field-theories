module

public import SigmaModel.Proofs.Euclid.Flow.PathComposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Weighted Volterra integral on a compact time interval, P2:L2581, L2635. -/

public section

namespace SigmaModel.EuclidFlowTools

open MeasureTheory Set
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ}

/-- Extend a continuous path by clamping the time to the interval. -/
def pathExtend (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T,E)) (t : ℝ) : E :=
  u ⟨min T (max 0 t), ⟨le_min hT (le_max_left ..), min_le_left ..⟩⟩

omit [NormedSpace ℝ E] in
theorem pathExtend_eq (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T,E))
    (t : Set.Icc (0 : ℝ) T) : pathExtend hT u t = u t := by
  unfold pathExtend
  congr 1
  apply Subtype.ext
  change min T (max 0 (t : ℝ)) = t
  rw [max_eq_right t.2.1, min_eq_right t.2.2]

omit [NormedSpace ℝ E] in
theorem pathExtend_continuous (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T,E)) :
    Continuous (pathExtend hT u) := u.continuous.comp
  ((continuous_const.min (continuous_const.max continuous_id)).subtype_mk _)

private def primitive (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T,E)) :
    C(Set.Icc (0 : ℝ) T,E) :=
  ⟨fun t => ∫ s in 0..(t : ℝ), pathExtend hT u s,
    (intervalIntegral.continuous_primitive
      (fun a b => (pathExtend_continuous hT u).intervalIntegrable a b) 0).comp
      continuous_subtype_val⟩

/-- Time integration from zero is a bounded linear operator on continuous paths. -/
def pathIntegralCLM (hT : 0 ≤ T) : C(Set.Icc (0 : ℝ) T,E) →L[ℝ] C(Set.Icc (0 : ℝ) T,E) :=
  LinearMap.mkContinuous
    { toFun := primitive hT
      map_add' := fun u v => by
        ext t
        exact intervalIntegral.integral_add
          ((pathExtend_continuous hT u).intervalIntegrable ..)
          ((pathExtend_continuous hT v).intervalIntegrable ..)
      map_smul' := fun r u => by
        ext t
        exact intervalIntegral.integral_smul r (f := pathExtend hT u) }
    T (fun u => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
      change ‖∫ s in 0..(t : ℝ), pathExtend hT u s‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖) ?_).trans ?_
      · intro s _
        exact ContinuousMap.norm_coe_le_norm u _
      · simp only [sub_zero, abs_of_nonneg t.2.1]
        exact (mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg u)).trans_eq (mul_comm ..))

theorem pathIntegralCLM_apply (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T,E))
    (t : Set.Icc (0 : ℝ) T) :
    pathIntegralCLM hT u t = ∫ s in 0..(t : ℝ), pathExtend hT u s := by rfl

/-- Multiplication by a scalar continuous function is a bounded linear operator. -/
def pathWeightCLM (w : C(Set.Icc (0 : ℝ) T,ℝ)) :
    C(Set.Icc (0 : ℝ) T,E) →L[ℝ] C(Set.Icc (0 : ℝ) T,E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => w t • u t, w.continuous.smul u.continuous⟩
      map_add' := fun u v => by ext t; exact smul_add _ _ _
      map_smul' := fun r u => by
        ext t
        exact smul_comm (w t) r (u t) }
    ‖w‖ (fun u => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
      change ‖w t • u t‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm w t)
        (ContinuousMap.norm_coe_le_norm u t) (norm_nonneg _) (norm_nonneg w))

theorem pathWeightCLM_apply (w : C(Set.Icc (0 : ℝ) T,ℝ)) (u : C(Set.Icc (0 : ℝ) T,E))
    (t : Set.Icc (0 : ℝ) T) : pathWeightCLM w u t = w t • u t := by rfl

def expWeight (a : ℝ) : C(Set.Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => Real.exp (a * t), Real.continuous_exp.comp (continuous_const.mul
    continuous_subtype_val)⟩

theorem expWeight_apply (a : ℝ) (t : Set.Icc (0 : ℝ) T) :
    expWeight a t = Real.exp (a * t) := by rfl

/-- Exponentially conjugated integral of a pointwise drift. -/
def weightedVolterra (hT : 0 ≤ T) (a : ℝ) (F : E → E) (hF : Continuous F)
    (u : C(Set.Icc (0 : ℝ) T,E)) : C(Set.Icc (0 : ℝ) T,E) :=
  pathWeightCLM (expWeight (-a)) (pathIntegralCLM hT
    (pathCompose F hF (pathWeightCLM (expWeight a) u)))

theorem weightedVolterra_apply (hT : 0 ≤ T) (a : ℝ) (F : E → E) (hF : Continuous F)
    (u : C(Set.Icc (0 : ℝ) T,E)) (t : Set.Icc (0 : ℝ) T) :
    weightedVolterra hT a F hF u t =
      Real.exp (-a * t) • ∫ s in 0..(t : ℝ),
        F (pathExtend hT (pathWeightCLM (expWeight a) u) s) := by
  rw [weightedVolterra, pathWeightCLM_apply, pathIntegralCLM_apply, expWeight_apply]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact pathCompose_apply ..

private theorem integral_exp_scaled {a t : ℝ} (ha : 0 < a) :
    (∫ s in 0..t, Real.exp (a*s)) = (Real.exp (a*t)-1)/a := by
  have hd (s : ℝ) :
      HasDerivAt (fun r => Real.exp (a*r)/a) (Real.exp (a*s)) s := by
    convert ((hasDerivAt_id s).const_mul a).exp.div_const a using 1
    · rfl
    · change Real.exp (a*s) = Real.exp (a*s) * (a*1) / a
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp [sub_div]

/-- Exponential weighting turns a globally Lipschitz drift into a contraction
on any finite interval whenever the weight rate exceeds the Lipschitz constant. -/
theorem weightedVolterra_lipschitz {F : E → E} {L a : NNReal}
    (hF : LipschitzWith L F) (ha : 0 < a) (hT : 0 ≤ T) :
    LipschitzWith (L/a) (weightedVolterra hT a F hF.continuous) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let P := pathWeightCLM (expWeight (a : ℝ)) u
  let Q := pathWeightCLM (expWeight (a : ℝ)) v
  have hcP := hF.continuous.comp (pathExtend_continuous hT P)
  have hcQ := hF.continuous.comp (pathExtend_continuous hT Q)
  change ‖weightedVolterra hT a F hF.continuous u t -
    weightedVolterra hT a F hF.continuous v t‖ ≤ _
  rw [weightedVolterra_apply, weightedVolterra_apply, ← smul_sub, ←
    intervalIntegral.integral_sub (f := fun s => F (pathExtend hT P s))
      (g := fun s => F (pathExtend hT Q s))
      (hcP.intervalIntegrable 0 t) (hcQ.intervalIntegrable 0 t),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 (t : ℝ)) :
      ‖F (pathExtend hT P s) - F (pathExtend hT Q s)‖ ≤
        ((L : ℝ) * ‖u-v‖) * Real.exp ((a : ℝ)*s) := by
    let r : Set.Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
    have heP : pathExtend hT P s = Real.exp ((a : ℝ)*s) • u r := by
      rw [show s = (r : ℝ) from rfl, pathExtend_eq]
      rw [show P = pathWeightCLM (expWeight (a : ℝ)) u from rfl,
        pathWeightCLM_apply, expWeight_apply]
    have heQ : pathExtend hT Q s = Real.exp ((a : ℝ)*s) • v r := by
      rw [show s = (r : ℝ) from rfl, pathExtend_eq]
      rw [show Q = pathWeightCLM (expWeight (a : ℝ)) v from rfl,
        pathWeightCLM_apply, expWeight_apply]
    refine (hF.norm_sub_le ..).trans ?_
    rw [heP, heQ, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    have h := ContinuousMap.norm_coe_le_norm (u-v) r
    calc
      _ ≤ (L : ℝ) * (Real.exp ((a : ℝ)*s) * ‖u-v‖) := by
        gcongr
        exact h
      _ = _ := by ring
  have hi := (intervalIntegral.norm_integral_le_integral_norm
    (f := fun s => F (pathExtend hT P s) - F (pathExtend hT Q s)) t.2.1).trans
    (intervalIntegral.integral_mono_on t.2.1
      ((hcP.sub hcQ).norm.intervalIntegrable (μ := volume) 0 (t : ℝ))
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) 0 (t : ℝ)) hbound)
  refine (mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)).trans ?_
  change Real.exp (-(a : ℝ) * t) *
    (∫ s in 0..(t : ℝ), ((L : ℝ) * ‖u-v‖) * Real.exp ((a : ℝ)*s)) ≤ _
  rw [intervalIntegral.integral_const_mul, integral_exp_scaled (show 0 < (a : ℝ) from ha),
    neg_mul, Real.exp_neg]
  have he : 0 < Real.exp ((a : ℝ) * (t : ℝ)) := Real.exp_pos _
  have hle : Real.exp ((a : ℝ) * (t : ℝ)) - 1 ≤ Real.exp ((a : ℝ) * (t : ℝ)) := by linarith
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle
    (show 0 ≤ (a : ℝ) from a.coe_nonneg))
    (show 0 ≤ (Real.exp ((a : ℝ) * (t : ℝ)))⁻¹ * ((L : ℝ)*‖u-v‖) by positivity)
  calc
    _ = (Real.exp ((a : ℝ) * (t : ℝ)))⁻¹ * ((L : ℝ)*‖u-v‖) *
        ((Real.exp ((a : ℝ) * (t : ℝ))-1)/(a : ℝ)) := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

theorem contDiff_weightedVolterra [ProperSpace E] {F : E → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hT : 0 ≤ T) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedVolterra hT a F hF.continuous) := by
  exact (pathWeightCLM (expWeight (-a))).contDiff.comp
    ((pathIntegralCLM hT).contDiff.comp ((contDiff_pathCompose hF).comp
      (pathWeightCLM (expWeight a)).contDiff))

theorem weightedVolterra_jets [ProperSpace E] {F : E → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hj : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ r F z‖ ≤ C * (1+‖z‖)^k)
    (hT : 0 ≤ T) (a : ℝ) (r : ℕ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ u, ‖iteratedFDeriv ℝ r (weightedVolterra hT a F hF.continuous) u‖ ≤
        C * (1+‖u‖)^k := by
  let P : C(Set.Icc (0 : ℝ) T,E) →L[ℝ] C(Set.Icc (0 : ℝ) T,E) :=
    pathWeightCLM (expWeight a)
  let Q : C(Set.Icc (0 : ℝ) T,E) →L[ℝ] C(Set.Icc (0 : ℝ) T,E) :=
    (pathWeightCLM (expWeight (-a))).comp (pathIntegralCLM hT)
  obtain ⟨C,k,hC,hj⟩ := hj r
  let D : ℝ := C * (1+‖P‖)^k
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨‖Q‖*D*‖P‖^r,k,by positivity,fun u => ?_⟩
  change ‖iteratedFDeriv ℝ r (Q ∘ pathCompose F hF.continuous ∘ P) u‖ ≤ _
  have hpc := contDiff_pathCompose (K := Set.Icc (0 : ℝ) T) hF
  refine (Q.norm_iteratedFDeriv_comp_left (hpc.comp P.contDiff).contDiffAt (by simp)).trans ?_
  rw [P.iteratedFDeriv_comp_right hpc u (by simp)]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg Q)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb : ‖iteratedFDeriv ℝ r (pathCompose F hF.continuous) (P u)‖ ≤
      D*(1+‖u‖)^k := by
    apply norm_iteratedFDeriv_pathCompose_le hF r _ (by positivity)
    intro t
    refine (hj ((P u) t)).trans ?_
    have h := (ContinuousMap.norm_coe_le_norm (P u) t).trans (P.le_opNorm u)
    have h' : 1+‖(P u) t‖ ≤ (1+‖P‖)*(1+‖u‖) := by
      nlinarith [norm_nonneg P, norm_nonneg u]
    dsimp only [D]
    rw [mul_assoc, ← mul_pow]
    gcongr
  calc
    _ ≤ ‖Q‖ * ((D * (1+‖u‖)^k) * ‖P‖^r) := by gcongr
    _ = _ := by ring

end
end SigmaModel.EuclidFlowTools

