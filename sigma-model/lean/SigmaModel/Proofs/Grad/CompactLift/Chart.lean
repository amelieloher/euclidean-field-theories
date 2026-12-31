module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import SigmaModel.Proofs.Grad.CompactLift.Rotation

/-!
The local frame family of `GradCompactLift.Stmt` (Paper 2, P2:L2465–2497) near the base point:
its value in the parameters of the potential, the derivative of this map, and the splitting of
the prescribed frame velocity into the local part and an infinitesimal rotation.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

/-- The derivative of the normalization of a moving vector. -/
theorem hasDerivAt_hat {n : ℕ} {c : ℝ → Amb n} {c' : Amb n} {t : ℝ}
    (hc : HasDerivAt c c' t) (h : c t ≠ 0) :
    HasDerivAt (fun t => hat (c t))
      (‖c t‖⁻¹ • (c' - inner ℝ (hat (c t)) c' • hat (c t))) t := by
  have h1 : HasDerivAt (fun t => ‖c t‖) (inner ℝ (c t) c' / ‖c t‖) t := by
    have h2 := hc.norm_sq.sqrt (by
      have := norm_pos_iff.mpr h
      positivity)
    have h3 : (fun t => Real.sqrt (‖c t‖ ^ 2)) = fun t => ‖c t‖ :=
      funext fun t => Real.sqrt_sq (norm_nonneg _)
    rw [h3] at h2
    refine h2.congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero]
  have h4 := (h1.inv (norm_ne_zero_iff.mpr h)).smul hc
  refine h4.congr_deriv ?_
  have hn : ‖c t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  simp only [hat, real_inner_smul_left, Pi.inv_apply]
  match_scalars
  · ring
  · field_simp

theorem hasDerivAt_smulRight {n m : ℕ} {c : ℝ → Amb n →L[ℝ] ℝ} {y : ℝ → Amb m}
    {c' : Amb n →L[ℝ] ℝ} {y' : Amb m} {t : ℝ} (hc : HasDerivAt c c' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (c t).smulRight (y t))
      (c'.smulRight (y t) + (c t).smulRight y') t := by
  have h := (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Amb n)
    (F := Amb m)).hasFDerivAt (c t, y t)
  have h2 := h.comp_hasDerivAt t (hc.prodMk hy)
  refine h2.congr_deriv ?_
  change (c t).smulRight y' + c'.smulRight (y t) = _
  exact add_comm _ _

theorem differentiableAt_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {c : E → Amb n →L[ℝ] ℝ} {y : E → Amb m} {v : E} (hc : DifferentiableAt ℝ c v)
    (hy : DifferentiableAt ℝ y v) : DifferentiableAt ℝ (fun t => (c t).smulRight (y t)) v := by
  have h := (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Amb n)
    (F := Amb m)).differentiableAt (c v, y v)
  exact h.comp v (hc.prodMk hy)

namespace Setup

variable (S : Setup g d)

/-- The unrotated prediction at the base point. -/
@[expose] noncomputable def T0 (x : g.X) : Amb (d + 1) := S.D.pred S.V x

/-- The local frame as a function of the ambient coarse variables. -/
@[expose] noncomputable def Eloc (v : g.Y → Amb (d + 1)) (x : g.X) :
    Amb d →L[ℝ] Amb (d + 1) :=
  S.F0 x - (1 + inner ℝ (S.T0 x) (predP S.D v x))⁻¹ •
    ((innerSL ℝ (predP S.D v x)).comp (S.F0 x)).smulRight (S.T0 x + predP S.D v x)

/-- The parameters of the potential for the ambient coarse variables `v`. -/
@[expose] noncomputable def chartP (v : g.Y → Amb (d + 1)) : Param g d :=
  (fun Y => hat (v Y), S.Eloc v)

theorem norm_T0 (x : g.X) : ‖S.T0 x‖ = 1 := S.norm_pred x

theorem predP_v0 (x : g.X) : predP S.D S.v0 x = S.T0 x := S.predP_config S.V x

theorem chartP_v0 : S.chartP S.v0 = S.p0 := by
  refine Prod.ext (funext fun Y => S.hat_v0 Y) (funext fun x => ?_)
  refine ContinuousLinearMap.ext fun u => ?_
  have h : inner ℝ (S.T0 x) (S.F0 x u) = 0 := S.inner_F0 x u
  change S.Eloc S.v0 x u = S.F0 x u
  simp only [Eloc, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, S.predP_v0]
  rw [h, zero_smul, smul_zero, sub_zero]

/-- The unnormalized prediction. -/
@[expose] noncomputable def mean (x : g.X) : Amb (d + 1) :=
  ∑ Y, g.P S.D.φ S.D.incoming.K x Y • S.v0 Y

theorem predP_v0_hat (x : g.X) : predP S.D S.v0 x = hat (S.mean x) := by
  simp only [predP, S.hat_v0, mean]

theorem mean_ne (x : g.X) : S.mean x ≠ 0 := by
  intro h
  have h1 := S.norm_T0 x
  rw [← S.predP_v0, S.predP_v0_hat, h] at h1
  simp [hat] at h1

theorem mean_predict (x : g.X) : g.predict S.D.φ S.D.incoming.K S.V x = S.mean x := rfl

variable (w : g.Y → Amb (d + 1))

theorem hasDerivAt_hat_line (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0) (Y : g.Y) :
    HasDerivAt (fun t : ℝ => hat (S.v0 Y + t • w Y)) (w Y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => S.v0 Y + t • w Y) (w Y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w Y)).const_add (S.v0 Y)
  have h0 : S.v0 Y + (0 : ℝ) • w Y = S.v0 Y := by simp
  have hn : ‖S.v0 Y‖ = 1 := norm_config S.V Y
  have h2 := hasDerivAt_hat h1 (by rw [h0]; exact ne_zero_of_norm_one hn)
  refine h2.congr_deriv ?_
  rw [h0, S.hat_v0, hn, hw Y, inv_one, one_smul, zero_smul, sub_zero]

theorem hasDerivAt_predP (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0) (x : g.X) :
    HasDerivAt (fun t : ℝ => predP S.D (fun Y => S.v0 Y + t • w Y) x)
      (dotT S.D S.V w x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ∑ Y, g.P S.D.φ S.D.incoming.K x Y •
      hat (S.v0 Y + t • w Y)) (∑ Y, g.P S.D.φ S.D.incoming.K x Y • w Y) 0 :=
    HasDerivAt.fun_sum fun Y _ => (S.hasDerivAt_hat_line w hw Y).const_smul
      (g.P S.D.φ S.D.incoming.K x Y)
  have h0 : (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (S.v0 Y + (0 : ℝ) • w Y)) =
      S.mean x := by
    simp only [zero_smul, add_zero, S.hat_v0, mean]
  have h2 := hasDerivAt_hat h1 (by rw [h0]; exact S.mean_ne x)
  refine h2.congr_deriv ?_
  rw [h0]
  unfold dotT Bg.spinProj
  rw [S.mean_predict, ← S.predP_v0_hat, S.predP_v0]
  rfl

/-- The derivative of the local frame along a tangent direction. -/
@[expose] noncomputable def dEloc (x : g.X) : Amb d →L[ℝ] Amb (d + 1) :=
  -((innerSL ℝ (dotT S.D S.V w x)).comp (S.F0 x)).smulRight (S.T0 x)

theorem hasDerivAt_Eloc (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0) (x : g.X) :
    HasDerivAt (fun t : ℝ => S.Eloc (fun Y => S.v0 Y + t • w Y) x) (S.dEloc w x) 0 := by
  set T : ℝ → Amb (d + 1) := fun t => predP S.D (fun Y => S.v0 Y + t • w Y) x with hT
  have hT0 : T 0 = S.T0 x := by
    simp only [hT, zero_smul, add_zero]
    exact S.predP_v0 x
  have hTd : HasDerivAt T (dotT S.D S.V w x) 0 := S.hasDerivAt_predP w hw x
  have h11 : inner ℝ (S.T0 x) (S.T0 x) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, S.norm_T0, one_pow]
  have h2 : (1 : ℝ) + inner ℝ (S.T0 x) (T 0) = 2 := by
    rw [hT0, h11]
    norm_num
  have hc : HasDerivAt (fun t => (1 + inner ℝ (S.T0 x) (T t))⁻¹)
      (-(inner ℝ (S.T0 x) (dotT S.D S.V w x)) / (1 + inner ℝ (S.T0 x) (T 0)) ^ 2) 0 := by
    have h3 := ((hasDerivAt_const (0 : ℝ) (S.T0 x)).inner ℝ hTd).const_add (1 : ℝ)
    rw [inner_zero_left, add_zero] at h3
    exact h3.fun_inv (by rw [h2]; norm_num)
  have hA : HasDerivAt (fun t => (innerSL ℝ (T t)).comp (S.F0 x))
      ((innerSL ℝ (dotT S.D S.V w x)).comp (S.F0 x)) 0 :=
    (((ContinuousLinearMap.compL ℝ (Amb d) (Amb (d + 1)) ℝ).flip (S.F0 x)).comp
      (innerSL ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hTd
  have hB : HasDerivAt (fun t => ((innerSL ℝ (T t)).comp (S.F0 x)).smulRight (S.T0 x + T t))
      (((innerSL ℝ (dotT S.D S.V w x)).comp (S.F0 x)).smulRight (S.T0 x + T 0) +
        ((innerSL ℝ (T 0)).comp (S.F0 x)).smulRight (dotT S.D S.V w x)) 0 :=
    hasDerivAt_smulRight hA (hTd.const_add (S.T0 x))
  have hz : (innerSL ℝ (T 0)).comp (S.F0 x) = 0 := by
    refine ContinuousLinearMap.ext fun u => ?_
    rw [hT0]
    exact S.inner_F0 x u
  have h5 := (hc.smul hB).const_sub (S.F0 x)
  refine h5.congr_deriv ?_
  have hz' : ∀ v : Amb (d + 1),
      ((innerSL ℝ (T 0)).comp (S.F0 x)).smulRight v = 0 := by
    intro v
    rw [hz]
    exact ContinuousLinearMap.ext fun u => by simp
  rw [h2, hz', hz', add_zero, smul_zero, add_zero, hT0]
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [dEloc, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  module

theorem hasDerivAt_chartP (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0) :
    HasDerivAt (fun t : ℝ => S.chartP (fun Y => S.v0 Y + t • w Y)) (w, S.dEloc w) 0 :=
  (hasDerivAt_pi.mpr fun Y => S.hasDerivAt_hat_line w hw Y).prodMk
    (hasDerivAt_pi.mpr fun x => S.hasDerivAt_Eloc w hw x)

theorem differentiableAt_chartP : DifferentiableAt ℝ S.chartP S.v0 := by
  have hhat (Y : g.Y) : DifferentiableAt ℝ (fun v : g.Y → Amb (d + 1) => hat (v Y)) S.v0 := by
    have h := contDiffAt_hat (f := fun v : g.Y → Amb (d + 1) => v Y) (a := S.v0)
      (contDiff_apply ℝ _ Y).contDiffAt (ne_zero_of_norm_one (norm_config S.V Y))
    exact h.differentiableAt (by simp)
  have hpred (x : g.X) : DifferentiableAt ℝ (fun v => predP S.D v x) S.v0 := by
    have hs : DifferentiableAt ℝ (fun v : g.Y → Amb (d + 1) =>
        ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (v Y)) S.v0 :=
      DifferentiableAt.fun_sum fun Y _ => (hhat Y).const_smul
        (g.P S.D.φ S.D.incoming.K x Y)
    have h0 : (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (S.v0 Y)) ≠ 0 := by
      simp only [S.hat_v0]
      exact S.mean_ne x
    have h := contDiffAt_hat (f := fun m : Amb (d + 1) => m) contDiffAt_id h0
    exact (h.differentiableAt (by simp)).comp S.v0 hs
  refine DifferentiableAt.prodMk (differentiableAt_pi.mpr hhat)
    (differentiableAt_pi.mpr fun x => ?_)
  have h2 : (1 : ℝ) + inner ℝ (S.T0 x) (predP S.D S.v0 x) ≠ 0 := by
    rw [S.predP_v0, real_inner_self_eq_norm_sq, S.norm_T0]
    norm_num
  have hc : DifferentiableAt ℝ (fun v => (1 + inner ℝ (S.T0 x) (predP S.D v x))⁻¹) S.v0 :=
    (((differentiableAt_const (S.T0 x)).inner ℝ (hpred x)).const_add 1).fun_inv h2
  have hA : DifferentiableAt ℝ (fun v => (innerSL ℝ (predP S.D v x)).comp (S.F0 x)) S.v0 :=
    (((ContinuousLinearMap.compL ℝ (Amb d) (Amb (d + 1)) ℝ).flip (S.F0 x)).comp
      (innerSL ℝ)).differentiableAt.comp S.v0 (hpred x)
  have hB : DifferentiableAt ℝ (fun v =>
      ((innerSL ℝ (predP S.D v x)).comp (S.F0 x)).smulRight (S.T0 x + predP S.D v x)) S.v0 :=
    differentiableAt_smulRight hA ((hpred x).const_add (S.T0 x))
  exact (hc.smul hB).const_sub (S.F0 x)

/-! ### The family of the statement -/

theorem localFrame_unit (v : g.Y → Amb (d + 1)) (hv : ∀ Y, v Y ≠ 0) :
    S.D.localFrame S.V S.E (fun Y => unitSpin (v Y) (hv Y)) = fun x u => S.Eloc v x u := by
  funext x u
  have h : S.D.pred (fun Y => unitSpin (v Y) (hv Y)) x = predP S.D v x := by
    rw [← S.predP_config]
    change hat (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (hat (v Y))) = _
    unfold predP
    refine congrArg hat (Finset.sum_congr rfl fun Y _ => congrArg _ ?_)
    exact hat_eq_self (norm_hat (hv Y))
  unfold ConditionalData.localFrame transport
  rw [h, ← S.coe_F0]
  simp only [Eloc, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_smul, T0]
  rw [div_eq_inv_mul]

/-- The weight of the regularized potential is integrable near the base point. -/
theorem exists_integrable (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall S.p0 δ ⊆ S.nbhd ∧
      ∀ p ∈ closedBall S.p0 δ, ∀ (m k : ℕ), Integrable fun z : EuclidCoords g.X d =>
        (1 + ‖z‖) ^ k * weight S.D.b (phiM S.D m p) z := by
  obtain ⟨δ, hδ, a, ha, C, hball, hlow⟩ := S.exists_lower hρ
  refine ⟨δ, hδ, hball, fun p hp m k => ?_⟩
  have hb := S.b_pos
  refine Integrable.mono' ((integrable_pow_mul_gauss k (mul_pos hb ha)).const_mul
    (Real.exp (S.D.b * C))) ?_ (Eventually.of_forall fun z => ?_)
  · exact (((continuous_const.add continuous_norm).pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul (S.continuous_phiM m (hball hp))))).aestronglyMeasurable
  have h1 : weight S.D.b (phiM S.D m p) z ≤
      Real.exp (S.D.b * C) * Real.exp (-(S.D.b * a) * ‖z‖ ^ 2) := by
    rw [weight, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_left (hlow p hp m z) hb.le
    nlinarith
  have h2 : 0 ≤ weight S.D.b (phiM S.D m p) z := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h2)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- The expectation of the test function in the local frame family of the statement. -/
@[expose] noncomputable def familyMean (m : ℕ) (T : Config g.X (d + 1) → ℝ)
    (V' : Config g.Y (d + 1)) : ℝ :=
  ∫ z, normalizedExtension T (S.D.q V' (S.D.localFrame S.V S.E V') z)
    ∂euclidLaw S.D.b (S.D.family S.V S.E (some m) V')

theorem familyMean_eventually (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) (m : ℕ)
    (T : Config g.X (d + 1) → ℝ) :
    normalizedExtension (S.familyMean m T) =ᶠ[𝓝 S.v0] fun v => S.expect m T (S.chartP v) := by
  obtain ⟨δ, hδ, hball, hint⟩ := S.exists_integrable hρ
  have h1 : ∀ᶠ v : g.Y → Amb (d + 1) in 𝓝 S.v0, ∀ Y, v Y ≠ 0 :=
    eventually_all.mpr fun Y => (continuous_apply Y).continuousAt.eventually_ne
      (ne_zero_of_norm_one (norm_config S.V Y))
  have h2 : ∀ᶠ v in 𝓝 S.v0, S.chartP v ∈ closedBall S.p0 δ := by
    have h := S.differentiableAt_chartP.continuousAt
    rw [ContinuousAt, S.chartP_v0] at h
    exact h (closedBall_mem_nhds _ hδ)
  filter_upwards [h1, h2] with v hv hp
  set V' : Config g.Y (d + 1) := fun Y => unitSpin (v Y) (hv Y) with hV'
  have hamb : (fun Y => (V' Y : Amb (d + 1))) = fun Y => hat (v Y) := rfl
  have hframe : S.D.localFrame S.V S.E V' = fun x u => S.Eloc v x u := S.localFrame_unit v hv
  have hq (z : EuclidCoords g.X d) :
      S.D.q V' (S.D.localFrame S.V S.E V') z = qc S.D (S.chartP v) (cuts S.D z) := by
    rw [hframe, S.q_eq_qc]
    rfl
  have hne (z : EuclidCoords g.X d) (x : g.X) :
      qc S.D (S.chartP v) (cuts S.D z) x ≠ 0 :=
    S.qc_ne (S.good0_of_mem (hball hp) z) x
  have hfam : S.D.family S.V S.E (some m) V' = phiM S.D m (S.chartP v) := by
    funext z
    change S.D.WM V' (S.D.localFrame S.V S.E V') m z = _
    rw [hframe]
    exact S.WM_eq V' (S.Eloc v) m z (hne z)
  have hi : Integrable (weight S.D.b (phiM S.D m (S.chartP v))) := by
    have h := hint _ hp m 0
    simpa only [pow_zero, one_mul] using h
  have h3 : normalizedExtension (S.familyMean m T) v = S.familyMean m T V' := by
    unfold normalizedExtension
    rw [dite_eq_left hv]
  rw [h3]
  unfold familyMean
  simp only [hq]
  rw [hfam, euclidLaw_integral hi (S.continuous_phiM m (hball hp)), expect, inv_mul_eq_div]
  refine congrArg₂ (· / ·) ?_ rfl
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

end Setup

end SigmaModel.GradCompactLift
