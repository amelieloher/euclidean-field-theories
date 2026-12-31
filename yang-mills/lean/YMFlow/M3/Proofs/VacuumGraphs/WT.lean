module

public import YMFlow.M3.Proofs.VacuumGraphs.ChiD
public import YMFlow.M3.Proofs.VacuumGraphs.KProj
public import YMFlow.M3.Proofs.VacuumGraphs.GaugeInv
public import YMFlow.M3.Proofs.VacuumGraphs.HessComp
public import YMFlow.Lib.Laplace.RY1

/-!
# The gauge-fixed free coordinates `w(t)` near `0`

`Ξ(Λ X) = X` near `0` and `Π_𝔨 j t = Ξ'(0)(-𝒩 j t, t)`, so `w'(0) = id`; by gauge invariance
`Φ(e^{Π_𝔨 j t}U, V) = Φ(e^{j w(t)}U, V)` near `0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (expSU_logSU_of_Og jMat crdE jfld)
open YMFlow.Lib.Laplace (Comp IntLab crdE_jfld kMat lMat lfld wT)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}

variable (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
  {Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)}

/-- `Π_𝔨 j t = Ξ'(0)(-𝒩 j t, t)`. -/
theorem lfld_eq_fderiv_Xi [Fintype (Comp tg)] (y : FreeLinkT b L N → ℝ) :
    lfld b tg G U y = fderiv ℝ (Xi U b) 0 (-((invMat b tg G U * kMat tg G U * jMat b L N) *ᵥ y), y) := by
  apply crdE.injective
  rw [fderiv_Xi]
  simp only [map_add, map_neg]
  rw [crdE_DL_gfld, crdE_jfld]
  simp only [lfld, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply,
    Matrix.toLin'_apply, lMat, proj_eq]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  abel

variable {U tg G}

/-- `Λ'(0)(Π_𝔨 j t) = (-𝒩 j t, t)`. -/
theorem fderiv_Λ_lfld (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) [Fintype (Comp tg)]
    (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0) (hΛi : ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X)
    (y : FreeLinkT b L N → ℝ) :
    fderiv ℝ Λ 0 (lfld b tg G U y) = (-((invMat b tg G U * kMat tg G U * jMat b L N) *ᵥ y), y) := by
  set T := fderiv ℝ (Xi U b) 0
  set S := fderiv ℝ Λ 0
  have hXd : DifferentiableAt ℝ (Xi U b) (Λ 0) := by
    rw [hΛ0]; exact (contDiffAt_Xi U b).differentiableAt (by simp)
  have hΛd : DifferentiableAt ℝ Λ 0 := hΛ.differentiableAt (by simp)
  have hTS : T.comp S = ContinuousLinearMap.id ℝ _ := by
    have hev : (Xi U b ∘ Λ) =ᶠ[𝓝 0] id := hΛi.mono fun X hX => hX
    have e1 : fderiv ℝ (Xi U b ∘ Λ) 0 = fderiv ℝ id 0 := hev.fderiv_eq
    rw [fderiv_comp 0 hXd hΛd, fderiv_id, hΛ0] at e1
    exact e1
  have hT := fderiv_Xi_injective (L := L) (Lc := Lc) U h hU
  rw [lfld_eq_fderiv_Xi]
  apply hT
  change (T.comp S) (T _) = T _
  rw [hTS, ContinuousLinearMap.id_apply]

/-- **`w'(0) = id`**. -/
theorem hasFDerivAt_wT (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) [Fintype (Comp tg)]
    (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0) (hΛi : ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X) :
    HasFDerivAt (wT U tg G Λ) (ContinuousLinearMap.id ℝ (FreeLinkT b L N → ℝ)) 0 := by
  set lC := LinearMap.toContinuousLinearMap (lfld b tg G U)
  have hl : lC 0 = 0 := map_zero _
  have hΛ' : HasFDerivAt Λ (fderiv ℝ Λ 0) (lC 0) := by
    rw [hl]; exact (hΛ.differentiableAt (by simp)).hasFDerivAt
  have hc := ((ContinuousLinearMap.snd ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).hasFDerivAt.comp 0
    (hΛ'.comp 0 lC.hasFDerivAt))
  have e : (ContinuousLinearMap.snd ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).comp
      ((fderiv ℝ Λ 0).comp lC) = ContinuousLinearMap.id ℝ _ := by
    ext y : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply]
    exact congrArg Prod.snd (fderiv_Λ_lfld h hU hΛ hΛ0 hΛi y)
  rw [e] at hc
  exact hc

theorem contDiffAt_wT (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (wT U tg G Λ) 0 := by
  set lC := LinearMap.toContinuousLinearMap (lfld b tg G U)
  have hΛ' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ (lC 0) := by rw [map_zero]; exact hΛ
  exact contDiffAt_snd.comp 0 (hΛ'.comp 0 lC.contDiff.contDiffAt)

theorem gT_coarse (t : FreeLinkT b L N → ℝ) {x : Pt (Torus L)} (hx : InCoarseT b x) : YMFlow.Lib.Laplace.gT U tg G Λ t x = 1 := by
  rw [YMFlow.Lib.Laplace.gT, gexp_neg_apply, gfld_coarse _ hx]
  exact YMFlow.Lib.SUChart.expSU_zero'

/-- **Gauge invariance**: `e^{j w(t)}U = g(t)·(e^{Π_𝔨 j t}U)` near `0`. -/
theorem expMul_jfld_wT (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0)
    (hΛi : ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X) :
    ∀ᶠ t in 𝓝 (0 : FreeLinkT b L N → ℝ),
      expMul (jfld b L N (wT U tg G Λ t)) U = gaugeAct (YMFlow.Lib.Laplace.gT U tg G Λ t) (expMul (lfld b tg G U t) U) := by
  filter_upwards [eventually_good (tg := tg) (G := G) hΛ hΛ0 hΛi] with t ht
  obtain ⟨h1, -, -, h4, h5, h6⟩ := ht
  rw [← gam_gT U tg G Λ h1 h4 h5]
  exact expMul_gam U fun e => expSU_logSU_of_Og (h6 e)

end YMFlow.M3.Proofs.VacuumGraphs
