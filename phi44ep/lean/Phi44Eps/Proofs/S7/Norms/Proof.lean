module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Norms.Classes
import Phi44Eps.Proofs.S7.Norms.Contraction
import Phi44Eps.Proofs.S7.Norms.Trees
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Remainders
import Phi44Eps.Proofs.S7.Series.Kernel

/-!
# Lemma 7.10: The norms of the remainders

Paper `paper/phi44eps.tex`, lines 2119–2143. The equations of Lemma 7.4 have the form `Ė = 𝒯E - aE + F`. The general results on classes of test functions (`Contraction.lean`) apply with
`a = -(ε + 4ρ_R)` and the additional contraction `1` for `‖·‖_Lip`, and with `a = 6 - 3α - 6ρ_R` for `‖·‖_BL`. The first moments of the forcing terms are finite because the other terms of the equations
have finite first moments, and for the same reason the total mass of `F_{4,R}` is zero.
-/

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace NormFlow

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The displacements with the law `P_R * K_R` are a probability measure with a finite first moment. -/
private theorem jumpWeight_step (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    (∀ v, 0 ≤ jumpWeight ε g lam R v) ∧ HasSum (jumpWeight ε g lam R) 1 ∧ StepMoment (jumpWeight ε g lam R) := by
  have hs := (runningEquations ε g lam R hp hR hχ).1
  set P := profileWeight ε g lam R with hPdef
  set K := smoothingKernel R with hKdef
  have hP0 : ∀ v, 0 ≤ P v := hs.profile.1
  have hK0 : ∀ v, 0 ≤ K v := FlowRunning.smoothingKernel_nonneg R
  have hK1 : HasSum K 1 := Kernels.hasSum_heatKernel (sq_nonneg R)
  have hsn (v : Site) : 0 ≤ siteNorm v := norm_nonneg _
  have hP : Summable fun v => P v * (1 + siteNorm v) := by
    obtain ⟨c, hc, M, hM, h⟩ := profile_lipFamily hp hR hχ
    refine Summable.of_nonneg_of_le (fun v => mul_nonneg (hP0 v) (add_nonneg zero_le_one (hsn v))) (fun v => ?_) (hM.mul_left (1 + c⁻¹))
    have h1 := (h.self_of_nhds v).1
    rw [abs_of_nonneg (hP0 v)] at h1
    have h2 := Real.add_one_le_exp (c * siteNorm v)
    have h3 : 0 < c⁻¹ := inv_pos.2 hc
    have h4 : c⁻¹ * (c * siteNorm v) = siteNorm v := inv_mul_cancel_left₀ hc.ne' _
    have h5 := mul_le_mul_of_nonneg_left h2 h3.le
    have h6 : 0 ≤ c * siteNorm v := mul_nonneg hc.le (hsn v)
    calc P v * (1 + siteNorm v) ≤ P v * ((1 + c⁻¹) * Real.exp (c * siteNorm v)) := mul_le_mul_of_nonneg_left (by linarith) (hP0 v)
      _ = (1 + c⁻¹) * (P v * Real.exp (c * siteNorm v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hK : Summable fun v => K v * (1 + siteNorm v) := by
    obtain ⟨C, hC0, hC⟩ := FlowSeries.exists_smoothingKernel_le R
    refine Summable.of_nonneg_of_le (fun v => mul_nonneg (hK0 v) (add_nonneg zero_le_one (hsn v))) (fun v => ?_)
      ((SourceLimit.summable_exp_mul_pow one_pos 1).mul_left C)
    rw [pow_one, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC R hR.le le_rfl v) (add_nonneg zero_le_one (hsn v))
  let e : Site × Site ≃ Site × Site :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : HasSum (fun p : Site × Site => P p.2 * K (p.1 - p.2)) 1 := by
    have h := Coupling.hasSum_mul_pair hs.profile.2 hK1
    rw [one_mul] at h
    exact e.hasSum_iff.2 h
  have h2 : Summable fun p : Site × Site => P p.2 * K (p.1 - p.2) * (1 + siteNorm p.1) := by
    have h := e.summable_iff.2 (Summable.mul_of_nonneg hP hK (fun v => mul_nonneg (hP0 v) (add_nonneg zero_le_one (hsn v)))
      fun v => mul_nonneg (hK0 v) (add_nonneg zero_le_one (hsn v)))
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (hP0 _) (hK0 _)) (add_nonneg zero_le_one (hsn _))) (fun p => ?_) h
    have h3 : siteNorm p.1 ≤ siteNorm p.2 + siteNorm (p.1 - p.2) := by
      have h := Sources.siteNorm_add_le p.2 (p.1 - p.2)
      rwa [add_sub_cancel] at h
    change _ ≤ P p.2 * (1 + siteNorm p.2) * (K (p.1 - p.2) * (1 + siteNorm (p.1 - p.2)))
    calc _ ≤ P p.2 * K (p.1 - p.2) * ((1 + siteNorm p.2) * (1 + siteNorm (p.1 - p.2))) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [h3, mul_nonneg (hsn p.2) (hsn (p.1 - p.2))]) (mul_nonneg (hP0 _) (hK0 _))
      _ = _ := by ring
  have h0 (v : Site) : 0 ≤ jumpWeight ε g lam R v := tsum_nonneg fun y => mul_nonneg (hP0 y) (hK0 _)
  refine ⟨h0, h1.prod_fiberwise fun v => (h1.summable.prod_factor v).hasSum, h2.prod.congr fun v => ?_⟩
  rw [abs_of_nonneg (h0 v), jumpWeight, siteConv, ← tsum_mul_right]

section General

variable {m : ℕ} [NeZero m] {E : ℝ → (Fin m → Site) → ℝ} {F : (Fin m → Site) → ℝ} {a : ℝ}

/-- The forcing term of an equation of the form `Ė = 𝒯E - aE + F` has a finite first moment, and total mass zero if that is so for the family. -/
private theorem forcing (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hE : MomentLip R E) (hi : Invariant (E R))
    (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * (jumpGenerator ε g lam R (E R) x - a * E R x + F x)) R) :
    HasMoment F ∧ ((∀ᶠ r in 𝓝 R, shapeMass (E r) = 0) → shapeMass F = 0) := by
  obtain ⟨-, hq1, hq⟩ := jumpWeight_step hp hR hχ
  have hm := hE.hasMoment.self_of_nhds
  have hJ (i : Fin m) := (hm.jump hq hi i).sub hm
  have hT : HasMoment (jumpGenerator ε g lam R (E R)) := (HasMoment.sum univ fun i _ => hJ i).const_mul _
  have hD := (hE.derivative hd).1
  have hF : F = fun x => R * (R⁻¹ * (jumpGenerator ε g lam R (E R) x - a * E R x + F x)) - (jumpGenerator ε g lam R (E R) x - a * E R x) := by
    funext x
    rw [mul_inv_cancel_left₀ hR.ne']
    ring
  have hA := hT.sub (hm.const_mul a)
  have hFm : HasMoment F := by
    rw [hF]
    exact (hD.const_mul R).sub hA
  refine ⟨hFm, fun h0 => ?_⟩
  have h1 := hE.mass_derivative hd h0
  have hTm : shapeMass (jumpGenerator ε g lam R (E R)) = 0 := by
    have h2 : shapeMass (jumpGenerator ε g lam R (E R)) =
        alphaExp ε * runningMass ε g lam R * ∑ i, ∑' x : PinnedFamily Site m, (jumpShape (jumpWeight ε g lam R) i (E R) x.1 - E R x.1) := by
      rw [shapeMass, ← Summable.tsum_finsetSum fun i _ => (hJ i).summable, ← tsum_mul_left]
      rfl
    rw [h2, sum_eq_zero, mul_zero]
    intro i _
    rw [(hm.jump hq hi i).summable.tsum_sub hm.summable]
    exact sub_eq_zero.2 (shapeMass_jump hq hq1 hm hi i)
  have h3 : shapeMass (fun x => R⁻¹ * (jumpGenerator ε g lam R (E R) x - a * E R x + F x)) =
      R⁻¹ * (shapeMass (jumpGenerator ε g lam R (E R)) - a * shapeMass (E R) + shapeMass F) := by
    simp only [shapeMass]
    rw [tsum_mul_left, hA.summable.tsum_add hFm.summable, hT.summable.tsum_sub (hm.const_mul a).summable, tsum_mul_left]
  rw [h3, hTm, h0.self_of_nhds, mul_zero, sub_zero, zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hR.ne')

/-- The differential inequality for a class of test functions whose norm is not increased by the jumps. -/
private theorem class_inequality (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hE : MomentLip R E) (hi : Invariant (E R))
    (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * (jumpGenerator ε g lam R (E R) x - a * E R x + F x)) R)
    {T : Set ((Fin m → Space) → ℝ)} {θ : ℝ → ℝ} {b : ℝ} (hT : IsTestClass T θ)
    (hjump : ∀ i, ∀ f ∈ T, shapeIntegral R (jumpShape (jumpWeight ε g lam R) i (E R)) f ≤ classNorm T R (E R))
    (hθ : Tendsto θ (𝓝 1) (𝓝 1)) (hθ' : Tendsto (fun r => (r - R)⁻¹ * (θ (R / r) - 1)) (𝓝[>] R) (𝓝 (-(R⁻¹ * b)))) :
    ContinuousAt (fun r => classNorm T r (E r)) R ∧
      UpperRightDerivLE (fun r => classNorm T r (E r)) R (R⁻¹ * (-(a + b) * classNorm T R (E R) + classNorm T R F)) := by
  obtain ⟨-, -, hq⟩ := jumpWeight_step hp hR hχ
  have hrun := runningEquations ε g lam R hp hR hχ
  exact ⟨classNorm_continuousAt hT hR hE hθ,
    classNorm_upperRightDeriv hT hR hE (hrun.2.1.trans hrun.2.2.1) hd (fun i => hE.hasMoment.self_of_nhds.jump hq hi i) hjump (forcing hp hR hχ hE hi hd).1 hθ hθ'⟩

end General

private theorem finite_nearby (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∀ᶠ r in 𝓝 R, 0 < r ∧ cutSusceptibility ε g lam r < ⊤ :=
  (lt_mem_nhds hR).and (eventually_finite hp hR hχ)

private theorem UpperRightDerivLE.congr {u v : ℝ → ℝ} {c : ℝ} (h : UpperRightDerivLE u R c) (he : ∀ᶠ r in 𝓝 R, v r = u r) : UpperRightDerivLE v R c := by
  intro c' hc'
  filter_upwards [h c' hc', he.filter_mono nhdsWithin_le_nhds] with r h1 h2
  rwa [slope_def_field, h2, he.self_of_nhds, ← slope_def_field]

end NormFlow

open NormFlow

/-- **Lemma 7.10** (`l.flow.norms`, line 2119), the norms of the remainders. -/
public theorem remainderNorms : Phi44Eps.RemainderNorms.Stmt := by
  intro ε g lam R hp hR hχ N₄ N₆
  obtain ⟨-, h4, h6⟩ := remainderEquations ε g lam R hp hR hχ
  obtain ⟨hq0, hq1, hq⟩ := jumpWeight_step hp hR hχ
  have hnear := finite_nearby hp hR hχ
  -- the first norm
  have hE4 := quarticRemainder_momentLip hp hR hχ
  have hm4 := hE4.hasMoment
  have hi4 := quarticRemainder_invariant hp hR
  have h04 : ∀ᶠ r in 𝓝 R, shapeMass (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ) = 0 :=
    hnear.mono fun r hr => shapeMass_quarticRemainder hp hr.1 hr.2
  have hd4 (x : Fin 4 → Site) : HasDerivAt (fun r => quarticRemainder ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (quarticRemainder ε g lam R) x - -(ε + 4 * massLoop ε g lam R) * quarticRemainder ε g lam R x +
        quarticForcing ε g lam R x)) R := by
    refine (h4 x).congr_deriv ?_
    ring
  obtain ⟨hF4, hF40⟩ := forcing hp hR hχ hE4 hi4 hd4
  have hF40 := hF40 h04
  have hl4 : ∀ᶠ r in 𝓝 R, N₄ r = testNorm (lipClass 4) r (quarticRemainder ε g lam r) := by
    filter_upwards [hnear, hm4, h04] with r hr h1 h2
    exact lipNorm_eq hr.1 h1 h2
  have hlF := lipNorm_eq hR hF4 hF40
  obtain ⟨hc4, hu4⟩ := class_inequality hp hR hχ hE4 hi4 hd4 (isTestClass_lip 4)
    (fun i f hf => jump_le_lip hR hq hq0 hq1 hm4.self_of_nhds hi4 h04.self_of_nhds i hf) tendsto_id (tendsto_scale_lip hR)
  have hr4 : ∀ᶠ r in 𝓝 R, (N₄ r).toReal = classNorm (lipClass 4) r (quarticRemainder ε g lam r) := hl4.mono fun r h => congrArg ENNReal.toReal h
  -- the second norm
  have hE6 := sexticRemainder_momentLip hp hR hχ
  have hm6 := hE6.hasMoment.self_of_nhds
  have hi6 := sexticRemainder_invariant hp hR
  obtain ⟨hF6, -⟩ := forcing hp hR hχ hE6 hi6 h6
  obtain ⟨hc6, hu6⟩ := class_inequality hp hR hχ hE6 hi6 h6 (isTestClass_bounded 6)
    (fun i f hf => jump_le_bounded hR hq hq0 hq1 hm6 hi6 i hf) tendsto_max_one (tendsto_scale_bounded hR)
  refine ⟨?_, (isTestClass_bounded 6).testNorm_lt_top hR hm6, ?_, (isTestClass_bounded 6).testNorm_lt_top hR hF6, ?_, hc6, ?_, ?_⟩
  · rw [hl4.self_of_nhds]
    exact (isTestClass_lip 4).testNorm_lt_top hR hm4.self_of_nhds
  · rw [hlF]
    exact (isTestClass_lip 4).testNorm_lt_top hR hF4
  · exact hc4.congr (hr4.mono fun r h => h.symm)
  · have h := UpperRightDerivLE.congr hu4 hr4
    rw [hr4.self_of_nhds, hlF]
    refine (congrArg (UpperRightDerivLE _ R) ?_).mp h
    rw [classNorm, classNorm]
    ring
  · rw [add_zero] at hu6
    exact hu6

end Phi44Eps.Proofs
