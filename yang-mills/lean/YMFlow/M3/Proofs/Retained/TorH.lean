module

public import YMFlow.M3.Proofs.Retained.TorJ
public import YMFlow.Lib.Haar.RZ1
public import Mathlib.LinearAlgebra.Determinant

/-!
# x.retained, stage D12: the density of Haar measure in the new chart

`hJ_tor`: `Π_f J(log(e^{a_f}e^{y₀,f})) |det D_a| = Π_f J(a_f)` near `a = 0`, from `J_Aabs`: the hypothesis of `torF1`, `jet1`, `jet2`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open scoped Classical Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Retained

variable {N : ℕ} {b : ℕ} {L : ℕ+}

/-- The free coordinates as functions on the free labels. -/
def Tl (b : ℕ) (L : ℕ+) (N : ℕ) : EuclideanSpace ℝ (FreeT b L × LieIdx N) ≃L[ℝ] (FreeLinkT b L N → ℝ) :=
  ((EuclideanSpace.equiv (FreeT b L × LieIdx N) ℝ).toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ (freeEquiv b L N))).toContinuousLinearEquiv

theorem jfld_Tl (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (f : FreeT b L) : jfld b L N (Tl b L N y) f.1 = extL b L y f.1 := by
  rw [← cFE_apply]
  show ∑ α, y (freeEquiv b L N ((freeEquiv b L N).symm (f, α))) • lieBasis N α = if h : inTreeT b f.1 then 0 else ∑ a, y (⟨f.1, h⟩, a) • lieBasis N a
  rw [dif_neg f.2]
  simp only [Equiv.apply_symm_apply]

variable {ρ : ℝ} (O : LgOk N ρ) (H : HaarChart N)

theorem small_Og (H : HaarChart N) : ∀ᶠ Z in 𝓝 (0 : Lie N), Z ∈ Bg N ∧ Z ∈ ball (0 : Lie N) H.r ∧ expSU Z ∈ Og N := by
  have h1 : (1 : SU N) ∈ Og N := by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, by simp only [mem_setOf_eq, OneMemClass.coe_one, sub_self]; rw [norm_zero]; exact one_pos⟩
    exact YMFlow.Lib.Ward.eventually_expSU_logSU'
  have h2 : expSU (0 : Lie N) ∈ Og N := by rw [YMFlow.Lib.SUChart.expSU_zero']; exact h1
  have h3 : (0 : Lie N) ∈ Bg N := ⟨mem_interior_iff_mem_nhds.2 YMFlow.Lib.SUChart.eventually_logSU_expSU, h2⟩
  filter_upwards [isOpen_Bg.mem_nhds h3, ball_mem_nhds (0 : Lie N) H.r_pos] with Z h4 h5
  exact ⟨h4, h5, h4.2⟩

variable {y₀ : EuclideanSpace ℝ (FreeT b L × LieIdx N)}

theorem Tl_gTc {a : EuclideanSpace ℝ (FreeT b L × LieIdx N)}
    (h : ∀ f : FreeT b L, Lg (extL b L a f.1, extL b L y₀ f.1) = logSU (expSU (extL b L a f.1) * expSU (extL b L y₀ f.1))) :
    Tl b L N (gTc b L y₀ a) = Aabs (expField (extL b L y₀)) (Tl b L N a) := by
  refine (cFE b L N).injective (funext fun f => ?_)
  rw [Aabs, LinearEquiv.apply_symm_apply, cFE_apply, jfld_Tl, ext_gTc, pmap, cFE_apply, jfld_Tl, lgam, one_mul, h f]
  rfl

include O

theorem near_Tl (hy : ∀ e, ‖extL b L y₀ e‖ < ρ) (hO : ∀ e, extL b L y₀ e ∈ Bg N) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)), Tl b L N (gTc b L y₀ a) = Aabs (expField (extL b L y₀)) (Tl b L N a) := by
  have h1 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)), ∀ e, ‖extL b L a e‖ < ρ :=
    near_lt fun e => by rw [map_zero, Pi.zero_apply, norm_zero]; exact O.pos
  have h2 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)), ∀ e, extL b L (gTc b L y₀ a) e ∈ Bg N := by
    refine eventually_all.2 fun e => ?_
    refine ((cd_ext (gTc b L y₀ 0) e 0).continuousAt.comp (gTc_sm O hy).continuousAt).eventually ?_
    show _ ∈ 𝓝 (extL b L (gTc b L y₀ 0) e)
    rw [gTc_zero O hy]
    exact isOpen_Bg.mem_nhds (hO e)
  filter_upwards [h1, h2] with a h1 h2
  refine Tl_gTc fun f => ?_
  have h3 := h2 f.1
  rw [ext_gTc] at h3
  rw [← O.ex _ _ (h1 f.1) (hy f.1), logSU_expSU_of_Bg h3]

/-- **The density of Haar measure in the chart at `exp(y₀)`.** -/
theorem hJ_tor (hy : ∀ e, ‖extL b L y₀ e‖ < ρ) (hO : ∀ e, extL b L y₀ e ∈ Bg N ∧ ‖extL b L y₀ e‖ < H.r) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)), (∏ f : FreeT b L, H.J (extL b L (gTc b L y₀ a) f.1)) *
      |(fderiv ℝ (gTc b L y₀) a).det| = 1 * ∏ f : FreeT b L, H.J (extL b L a f.1) := by
  have h1 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)), ∀ f : FreeT b L, extL b L a f.1 ∈ Om H 1 (expField (extL b L y₀) f.1) := by
    refine eventually_all.2 fun f => ?_
    have hm : (0 : Lie N) ∈ Om H 1 (expField (extL b L y₀) f.1) := by
      have e1 : (1 : SU N) * expSU 0 * expField (extL b L y₀) f.1 = expSU (extL b L y₀ f.1) := by
        rw [YMFlow.Lib.SUChart.expSU_zero', one_mul, one_mul]; rfl
      refine ⟨(small_Og H).self_of_nhds.1, mem_ball_self H.r_pos, by rw [e1]; exact (hO f.1).1.2, ?_⟩
      rw [lgam, e1, logSU_expSU_of_Bg (hO f.1).1]
      exact mem_ball_zero_iff.2 (hO f.1).2
    refine (cd_ext 0 f.1 0).continuousAt.eventually ?_
    show _ ∈ 𝓝 (extL b L 0 f.1)
    rw [map_zero, Pi.zero_apply]
    exact (isOpen_Om H 1 _).mem_nhds hm
  have hs : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (FreeT b L × LieIdx N)), DifferentiableAt ℝ (gTc b L y₀) a :=
    ((gTc_sm O hy).eventually (by simp)).mono fun a h => h.differentiableAt (by norm_num)
  have hT := near_Tl O hy fun e => (hO e).1
  filter_upwards [h1, hs, hT, hT.eventually_nhds] with a h1 hs hT hT'
  have h2 : ∀ f : FreeT b L, jfld b L N (Tl b L N a) f.1 ∈ Om H 1 (expField (extL b L y₀) f.1) := fun f => by rw [jfld_Tl]; exact h1 f
  have q := J_Aabs (expField (extL b L y₀)) H h2
  have e2 : Aabs (b := b) (expField (extL b L y₀)) =ᶠ[𝓝 (Tl b L N a)] fun w => Tl b L N (gTc b L y₀ ((Tl b L N).symm w)) := by
    have hc : Tendsto (Tl b L N).symm (𝓝 (Tl b L N a)) (𝓝 a) := by
      have := (Tl b L N).symm.continuous.tendsto (Tl b L N a)
      rwa [ContinuousLinearEquiv.symm_apply_apply] at this
    filter_upwards [hc.eventually hT'] with w hw
    rw [hw, ContinuousLinearEquiv.apply_symm_apply]
  have e3 : HasFDerivAt (Aabs (b := b) (expField (extL b L y₀)))
      ((Tl b L N).toContinuousLinearMap.comp ((fderiv ℝ (gTc b L y₀) a).comp (Tl b L N).symm.toContinuousLinearMap)) (Tl b L N a) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ e2
    have e5 : HasFDerivAt (gTc b L y₀) (fderiv ℝ (gTc b L y₀) a) ((Tl b L N).symm.toContinuousLinearMap (Tl b L N a)) := by
      show HasFDerivAt _ _ ((Tl b L N).symm (Tl b L N a))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hs.hasFDerivAt
    exact (Tl b L N).toContinuousLinearMap.hasFDerivAt.comp _ (e5.comp _ (Tl b L N).symm.toContinuousLinearMap.hasFDerivAt)
  have e4 : ((Tl b L N).toContinuousLinearMap.comp ((fderiv ℝ (gTc b L y₀) a).comp (Tl b L N).symm.toContinuousLinearMap)).det =
      (fderiv ℝ (gTc b L y₀) a).det :=
    LinearMap.det_conj (fderiv ℝ (gTc b L y₀) a).toLinearMap (Tl b L N).toLinearEquiv
  rw [e3.fderiv, e4] at q
  simp only [jfld_Tl] at q
  rw [one_mul, ← q]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← hT, jfld_Tl]

end YMFlow.M3.Proofs.Retained
