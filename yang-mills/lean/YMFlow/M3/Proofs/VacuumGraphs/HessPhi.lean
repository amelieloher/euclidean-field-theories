module

public import YMFlow.M3.Proofs.VacuumGraphs.WT
public import YMFlow.M3.Proofs.VacuumGraphs.Vert
public import YMFlow.Lib.Laplace.RY1

/-!
# The first two Taylor coefficients of `Φ̃ ∘ Π_𝔨 j`

`Φ̃(Π_𝔨 j t) = Ψ(w(t))` near `0` with `Ψ = Φ̃ ∘ j` and `w'(0) = id` (gauge invariance); `DΨ(0) = 0` (the
critical point among the fields which are one on the tree), so the gradient vanishes and the Hessian is
`D²Ψ(0)`, the matrix `critHessT`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jfld)
open YMFlow.Lib.Laplace (Comp IntLab jfld_eq_sum lfld wT)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- `D²F(0)[j v, j v] = Σ v_p v_{p'} ∂²F(0)[p, p']`. -/
theorem iteratedFDeriv_two_jfld (F : Field (Torus L) (Lie N) → ℝ) (hF : ContDiffAt ℝ 2 F 0)
    (v : FreeLinkT b L N → ℝ) :
    iteratedFDeriv ℝ 2 F 0 (fun _ => jfld b L N v) = ∑ p, ∑ p', v p * v p' *
      dirDeriv F 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2] := by
  rw [jfld_eq_sum, ContinuousMultilinearMap.map_sum]
  rw [← (piFinTwoEquiv fun _ => FreeLinkT b L N).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Fin.prod_univ_two]
  have e : (fun i : Fin 2 => atLink (((piFinTwoEquiv fun _ => FreeLinkT b L N).symm (p, p') i).1.1)
      (lieBasis N ((piFinTwoEquiv fun _ => FreeLinkT b L N).symm (p, p') i).1.2)) =
      fun i => atLink (![p.1.1, p'.1.1] i) (![lieBasis N p.1.2, lieBasis N p'.1.2] i) := by
    funext i; fin_cases i <;> rfl
  rw [e, iteratedFDeriv_atLink F hF]
  rfl

variable (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)

/-- `Ψ = F ∘ j` is critical at `0` when `F` is critical in the free directions. -/
theorem fderiv_jfld_zero {F : Field (Torus L) (Lie N) → ℝ} (hF : DifferentiableAt ℝ F 0)
    (hcrit : ∀ e, ¬ inTreeT b e → ∀ X : Lie N, HasDerivAt (fun s : ℝ => F (s • atLink e X)) 0 0) :
    fderiv ℝ (F ∘ jfld b L N) 0 = 0 := by
  set jC := LinearMap.toContinuousLinearMap (jfld b L N)
  have hd : DifferentiableAt ℝ F (jC 0) := by rw [map_zero]; exact hF
  have e1 : fderiv ℝ (F ∘ jfld b L N) 0 = (fderiv ℝ F 0).comp jC := by
    have := fderiv_comp (0 : FreeLinkT b L N → ℝ) hd jC.differentiableAt
    rw [jC.fderiv, map_zero] at this
    exact this
  rw [e1]
  ext v
  rw [ContinuousLinearMap.comp_apply, _root_.zero_apply]
  show fderiv ℝ F 0 (jfld b L N v) = 0
  rw [jfld_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul]
  have h1 : HasDerivAt (fun s : ℝ => F (s • atLink p.1.1 (lieBasis N p.1.2)))
      (fderiv ℝ F 0 (atLink p.1.1 (lieBasis N p.1.2))) 0 := by
    have hl : HasDerivAt (fun s : ℝ => s • atLink p.1.1 (lieBasis N p.1.2)) (atLink p.1.1 (lieBasis N p.1.2)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (atLink p.1.1 (lieBasis N p.1.2))
    have hF' : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • atLink p.1.1 (lieBasis N p.1.2)) := by
      rw [zero_smul]; exact hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hl
  rw [h1.unique (hcrit p.1.1 p.2 _), smul_zero]

variable {U tg G} {Lc : ℕ+} {Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)}

/-- **The first two Taylor coefficients of `F ∘ Π_𝔨 j`** for a gauge invariant `F` critical in the free
directions: the gradient vanishes and the Hessian is `∂²F(0)` on the free coordinates. -/
theorem tcoef_one_two (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) [Fintype (Comp tg)]
    (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0) (hΛi : ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X)
    {F : Field (Torus L) (Lie N) → ℝ} (hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F 0)
    (hcrit : ∀ e, ¬ inTreeT b e → ∀ X : Lie N, HasDerivAt (fun s : ℝ => F (s • atLink e X)) 0 0)
    (hinv : ∀ᶠ t in 𝓝 (0 : FreeLinkT b L N → ℝ), F (lfld b tg G U t) = F (jfld b L N (wT U tg G Λ t))) :
    (∀ y, tcoef (F ∘ lE b tg G U) 1 y = 0) ∧
    ∀ y, tcoef (F ∘ lE b tg G U) 2 y = 2⁻¹ * ∑ p, ∑ p', y.ofLp p * y.ofLp p' *
      dirDeriv F 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2] := by
  set lC := LinearMap.toContinuousLinearMap (lfld b tg G U)
  set jC := LinearMap.toContinuousLinearMap (jfld b L N)
  set eqv := (EuclideanSpace.equiv (FreeLinkT b L N) ℝ).toContinuousLinearMap
  have hFl : F ∘ lE b tg G U = (F ∘ lC) ∘ eqv := rfl
  set Ψ : (FreeLinkT b L N → ℝ) → ℝ := F ∘ jC
  have hev : (F ∘ lC) =ᶠ[𝓝 0] (Ψ ∘ wT U tg G Λ) := hinv
  have hw0 : wT U tg G Λ 0 = 0 := by
    show (Λ (lfld b tg G U 0)).2 = 0
    rw [map_zero, hΛ0]; rfl
  have hΨ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ (wT U tg G Λ 0) := by
    rw [hw0]
    have hF' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (jC 0) := by rw [map_zero]; exact hF
    exact hF'.comp 0 jC.contDiff.contDiffAt
  have hw := contDiffAt_wT (U := U) (tg := tg) (G := G) hΛ
  have hcΨ : fderiv ℝ Ψ (wT U tg G Λ 0) = 0 := by
    rw [hw0]; exact fderiv_jfld_zero (hF.differentiableAt (by simp)) hcrit
  have hfw : fderiv ℝ (wT U tg G Λ) 0 = ContinuousLinearMap.id ℝ _ :=
    (hasFDerivAt_wT h hU hΛ hΛ0 hΛi).fderiv
  have hFlC : ∀ i : ℕ, ContDiffAt ℝ i (F ∘ lC) (eqv 0) := fun i => by
    rw [map_zero]
    have hF' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (lC 0) := by rw [map_zero]; exact hF
    exact (hF'.comp 0 lC.contDiff.contDiffAt).of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
  have key : ∀ i : ℕ, ∀ y : EuclideanSpace ℝ (FreeLinkT b L N),
      tcoef (F ∘ lE b tg G U) i y = (i.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ i (Ψ ∘ wT U tg G Λ) 0 (fun _ => y.ofLp) := fun i y => by
    unfold tcoef
    rw [hFl, YMFlow.Lib.Poly.iteratedFDeriv_comp_clm_at eqv (hFlC i),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
      (hev.iteratedFDeriv ℝ i).self_of_nhds]
    rfl
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [key, iteratedFDeriv_one_apply, fderiv_comp_crit (hΨ.differentiableAt (by simp)) (hw.differentiableAt (by simp)) hcΨ]
    simp
  · rw [key, iteratedFDeriv_two_comp_crit (hΨ.of_le (WithTop.coe_le_coe.2 le_top))
      (hw.of_le (WithTop.coe_le_coe.2 le_top)) hcΨ, hfw, hw0]
    simp only [ContinuousLinearMap.id_apply]
    have hF' : ContDiffAt ℝ 2 F (jC 0) := by
      rw [map_zero]; exact hF.of_le (WithTop.coe_le_coe.2 le_top)
    rw [show Ψ = F ∘ jC from rfl, YMFlow.Lib.Poly.iteratedFDeriv_comp_clm_at jC hF',
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
    rw [show (fun _ : Fin 2 => jC y.ofLp) = fun _ => jfld b L N y.ofLp from rfl,
      iteratedFDeriv_two_jfld F (hF.of_le (WithTop.coe_le_coe.2 le_top))]
    norm_num

end YMFlow.M3.Proofs.VacuumGraphs
