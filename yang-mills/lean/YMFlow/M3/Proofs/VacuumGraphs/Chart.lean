module

public import YMFlow.M3.Proofs.VacuumGraphs.ChiD
public import YMFlow.Lib.Laplace.RQ17
public import YMFlow.Lib.Haar.RZ1
public import YMFlow.M3.Proofs.VacuumGraphs.KProj
public import YMFlow.Lib.Laplace.RY1

/-!
# The chart of the free links by the Laplace coordinates (B:21-27)

`Y(t) = A(w(t))`: the Laplace coordinates `t` give the field `L t ∈ ker 𝔨`, the tree gauge fixing `w(t)`
(`Γ_{g(t)}(L t) = j w(t)`, `ChiD`) and the absolute coordinates `A(w)` of the free links (`ChiA`). Near `0`:
`exp(j Y(t)) = g(t)·(e^{L t}U)` with `g(t)` one at the coarse points, `Y` is a diffeomorphism onto open sets,
and `Π_f J(Y(t)_f) |det DY(t)| = c Π_e J((L t)_e) |det 𝔨𝒟_U(L t)|` with `c > 0` (`exists_chart`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og Bg isOpen_Og expSU_logSU_of_Og lgam contDiffAt_lgam continuous_mulExp jMat jfld Aabs J_Aabs)
open YMFlow.Lib.Laplace (Comp IntLab contDiffAt_Aabs dMat dt expField_jfld_Aabs gexp gfld jac_point kMat lfld phT wT)

open YMFlow Filter Topology Set Metric Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}
variable {U : Field (Torus L) (SU N)} {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT}
  {Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)}

/-- **The chart of the free links by the Laplace coordinates.** -/
theorem exists_chart (H : HaarChart N) (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1)
    (hUO : ∀ e, U e ∈ Og N) (hUr : ∀ e, ‖logSU (U e)‖ < H.r) [Fintype (Comp tg)]
    (hr : (kMat tg G U * dMat b U 0) * invMat b tg G U = 1) (σ : IntLab b L N ≃ Comp tg) :
    ∃ (Y : (FreeLinkT b L N → ℝ) → (FreeLinkT b L N → ℝ)) (g : (FreeLinkT b L N → ℝ) → Gauge (Torus L) N)
      (c ρ : ℝ), 0 < c ∧ 0 < ρ ∧ Y 0 = Aabs U 0 ∧ ContinuousAt Y 0 ∧
      (∀ t ∈ ball (0 : FreeLinkT b L N → ℝ) ρ, HasFDerivAt Y (fderiv ℝ Y t) t ∧
        (∏ f : FreeT b L, H.J (jfld b L N (Y t) f.1)) * |(fderiv ℝ Y t).det| =
          c * ((∏ e, H.J (lfld b tg G U t e)) *
            |((kMat tg G U * dMat b U (lfld b tg G U t)).submatrix σ id).det|) ∧
        expField (jfld b L N (Y t)) = gaugeAct (g t) (expMul (lfld b tg G U t) U) ∧
        ∀ x, InCoarseT b x → g t x = 1) ∧
      InjOn Y (ball 0 ρ) ∧ ∀ ρ', ρ' ≤ ρ → IsOpen (Y '' ball 0 ρ') := by
  obtain ⟨Λ, hΛ, hΛ0, hΛi⟩ := exists_inv_Xi (Lc := Lc) U h hU
  obtain ⟨e, he⟩ := exists_equiv_det (Lc := Lc) h U hU
  obtain ⟨c₁, hc₁, hc₁e⟩ := abs_dt_eq (Lc := Lc) (tg := tg) (G := G) h hU hr σ e
  set T := Fintype.card {e : Link (Torus L) // inTreeT b e}
  set d₀ := |dt e (fromCols (dMat b U 0) (jMat b L N))|
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  have hd₀ : 0 < d₀ := abs_pos.2 he
  have hpos : 0 < H.J 0 ^ T * d₀ := by positivity
  set Y := Aabs (b := b) U ∘ wT U tg G Λ with hYdef
  -- the limits at `0`
  have hl : Tendsto (lfld b tg G U) (𝓝 0) (𝓝 0) :=
    (lfld b tg G U).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)
  have hw0 : wT U tg G Λ 0 = 0 := by simp [wT, hΛ0]
  have hwc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (wT U tg G Λ) 0 := by
    have hΛ' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ
        ((LinearMap.toContinuousLinearMap (lfld b tg G U)) 0) := by rw [map_zero]; exact hΛ
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Λ (lfld b tg G U t)) 0 :=
      hΛ'.comp 0 (LinearMap.toContinuousLinearMap (lfld b tg G U)).contDiff.contDiffAt
    exact (ContinuousLinearMap.snd ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).contDiff.contDiffAt.comp 0 h1
  have hjw : Tendsto (fun t => jfld b L N (wT U tg G Λ t)) (𝓝 0) (𝓝 0) := by
    have := ((jfld b L N).continuous_of_finiteDimensional.tendsto (wT U tg G Λ 0)).comp hwc.continuousAt.tendsto
    rwa [hw0, map_zero] at this
  have hUO' : ∀ e, 1 * expSU ((0 : Field (Torus L) (Lie N)) e) * U e ∈ Og N := fun e => by
    simpa [YMFlow.Lib.SUChart.expSU_zero'] using hUO e
  have E1 : ∀ᶠ t in 𝓝 0, ∀ e, ‖lfld b tg G U t e‖ < H.r := by
    filter_upwards [hl.eventually (ball_mem_nhds 0 H.r_pos)] with t ht e
    exact (norm_le_pi_norm _ e).trans_lt (mem_ball_zero_iff.1 ht)
  have E2 : ∀ᶠ t in 𝓝 0, ∀ e, ‖jfld b L N (wT U tg G Λ t) e‖ < H.r := by
    filter_upwards [hjw.eventually (ball_mem_nhds 0 H.r_pos)] with t ht e
    exact (norm_le_pi_norm _ e).trans_lt (mem_ball_zero_iff.1 ht)
  have hje : ∀ e, Tendsto (fun t => jfld b L N (wT U tg G Λ t) e) (𝓝 0) (𝓝 0) := fun e =>
    ((continuous_apply e).tendsto 0).comp hjw
  have E4 : ∀ᶠ t in 𝓝 0, ∀ e, 1 * expSU (jfld b L N (wT U tg G Λ t) e) * U e ∈ Og N :=
    eventually_all.2 fun e => ((continuous_mulExp 1 (U e)).continuousAt.tendsto.comp (hje e)).eventually
      (isOpen_Og.mem_nhds (hUO' e))
  have E5 : ∀ᶠ t in 𝓝 0, ∀ e, ‖lgam 1 (U e) (jfld b L N (wT U tg G Λ t) e)‖ < H.r := by
    refine eventually_all.2 fun e => ?_
    have h1 := ((contDiffAt_lgam (hUO' e)).continuousAt.tendsto.comp (hje e)).norm
    have h2 : ‖lgam 1 (U e) ((0 : Field (Torus L) (Lie N)) e)‖ < H.r := by
      simpa [lgam, YMFlow.Lib.SUChart.expSU_zero'] using hUr e
    exact h1.eventually (gt_mem_nhds h2)
  have hP : ∀ᶠ t in 𝓝 (0 : FreeLinkT b L N → ℝ), HasFDerivAt Y (fderiv ℝ Y t) t ∧
      (∏ f : FreeT b L, H.J (jfld b L N (Y t) f.1)) * |(fderiv ℝ Y t).det| =
        c₁ / (H.J 0 ^ T * d₀) * ((∏ e, H.J (lfld b tg G U t e)) *
          |((kMat tg G U * dMat b U (lfld b tg G U t)).submatrix σ id).det|) ∧
      expField (jfld b L N (Y t)) = gaugeAct (YMFlow.Lib.Laplace.gT U tg G Λ t) (expMul (lfld b tg G U t) U) ∧
      ∀ x, InCoarseT b x → YMFlow.Lib.Laplace.gT U tg G Λ t x = 1 := by
    filter_upwards [chi_local (tg := tg) (G := G) hΛ hΛ0 hΛi, eventually_good (tg := tg) (G := G) hΛ hΛ0 hΛi,
      E1, E2, E4, E5] with t c1 c2 e1 e2 e4 e5
    obtain ⟨hwd, hR1, a6, a3, hdet⟩ := c1
    obtain ⟨-, -, -, a4, -, -⟩ := c2
    have hA : DifferentiableAt ℝ (Aabs (b := b) U) (wT U tg G Λ t) :=
      (contDiffAt_Aabs U fun f => e4 f.1).differentiableAt (by simp)
    have hYd : DifferentiableAt ℝ Y t := hA.comp t hwd
    refine ⟨hYd.hasFDerivAt, ?_, ?_, ?_⟩
    · have key : H.J 0 ^ T * d₀ * ((∏ f : FreeT b L, H.J (jfld b L N (Y t) f.1)) * |(fderiv ℝ Y t).det|) =
          c₁ * ((∏ e, H.J (lfld b tg G U t e)) *
            |((kMat tg G U * dMat b U (lfld b tg G U t)).submatrix σ id).det|) :=
        jac_point H σ e hc₁e hwd hR1 a6 a3 (hdet e) a4 e1 e2 e4 e5
      calc _ = (H.J 0 ^ T * d₀)⁻¹ * (H.J 0 ^ T * d₀ *
            ((∏ f : FreeT b L, H.J (jfld b L N (Y t) f.1)) * |(fderiv ℝ Y t).det|)) := by
            field_simp
        _ = _ := by rw [key]; ring
    · show expField (jfld b L N (Aabs U (wT U tg G Λ t))) = _
      rw [expField_jfld_Aabs U hU _ e4, ← hR1, expMul_gam U fun e => expSU_logSU_of_Og (a6 e)]
    · intro x hx
      show gexp (-(gfld b L N (phT U tg G Λ t))) x = 1
      rw [gexp_neg_apply, gfld_coarse _ hx, YMFlow.Lib.SUChart.expSU_zero']
  have hYc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y 0 :=
    (contDiffAt_Aabs U (w := wT U tg G Λ 0) fun f => by rw [hw0, map_zero]; exact hUO' f.1).comp 0 hwc
  have hdet0 : (fderiv ℝ Y 0).det ≠ 0 := by
    intro h0
    have k := hP.self_of_nhds.2.1
    rw [h0, abs_zero, mul_zero, map_zero] at k
    have hR : 0 < c₁ / (H.J 0 ^ T * d₀) * ((∏ e : Link (Torus L), H.J ((0 : Field (Torus L) (Lie N)) e)) *
        |((kMat tg G U * dMat b U 0).submatrix σ id).det|) := by
      refine mul_pos (div_pos hc₁ hpos) (mul_pos (Finset.prod_pos fun e _ => hJ0) (abs_pos.2 (det_kD0_ne σ hr)))
    linarith
  set f' := (fderiv ℝ Y 0).toContinuousLinearEquivOfDetNeZero hdet0
  have hf' : HasFDerivAt Y (f' : (FreeLinkT b L N → ℝ) →L[ℝ] (FreeLinkT b L N → ℝ)) 0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hYc.differentiableAt (by simp)).hasFDerivAt
  set Φ := hYc.toOpenPartialHomeomorph Y hf' (by simp)
  have hsrc : (0 : FreeLinkT b L N → ℝ) ∈ Φ.source := hYc.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hcoe : (Φ : (FreeLinkT b L N → ℝ) → (FreeLinkT b L N → ℝ)) = Y := hYc.toOpenPartialHomeomorph_coe hf' (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds hsrc) hP)
  refine ⟨Y, YMFlow.Lib.Laplace.gT U tg G Λ, c₁ / (H.J 0 ^ T * d₀), ρ, div_pos hc₁ hpos, hρ, ?_, hYc.continuousAt,
    fun t ht => (hball ht).2, ?_, fun ρ' hρ' => ?_⟩
  · show Aabs U (wT U tg G Λ 0) = _
    rw [hw0]
  · rw [← hcoe]; exact Φ.injOn.mono fun t ht => (hball ht).1
  · rw [← hcoe]
    exact (Φ.isOpen_image_iff_of_subset_source fun t ht => (hball (ball_subset_ball hρ' ht)).1).2 isOpen_ball

end YMFlow.M3.Proofs.VacuumGraphs
