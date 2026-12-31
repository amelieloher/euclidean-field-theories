module

public import SigmaModel.Proofs.Del.SampleJoin.MoveProfile
public import SigmaModel.Proofs.Del.SampleJoin.SpatialDerivative

/-!
# Uniform derivatives when rounding a centre in DelSampleJoin

Allow the centre to vary in a compact ball while the cutoff ratio changes.
The common time-speed and spatial derivative bounds apply to all of the lattice
centres chosen after the spacing is known, P2:L4509–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set

theorem profileMove_contDiffOn {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D D' t R : ℝ} (ht : 0 < t)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : E2)
    {v : JoinContField} (hv : JoinContRegular R v) :
    let J : Set ℝ := {u | 0 < D' + u * (D - D')}
    ContDiffOn ℝ 2 (fun p : (ℝ × E2) × E2 => profileMove ψ D D' t A O z p.1.2 v p.1.1 p.2)
      ((J ×ˢ univ) ×ˢ joinContRegion R) := by
  intro J
  let ratio (u : ℝ) := D' + u * (D - D')
  let domain := (J ×ˢ (univ : Set E2)) ×ˢ joinContRegion R
  have hr : ContDiff ℝ (↑(⊤ : ENat)) ratio :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hJ : IsOpen J := isOpen_lt continuous_const hr.continuous
  have hf := InsertionProfileFamily.proof ψ hψ J hJ (fun u => ratio u * t) (fun _ => t)
    (fun _ => A.toContinuousLinearEquiv) (hr.mul contDiff_const).contDiffOn
    contDiff_const.contDiffOn contDiffOn_const (fun u hu => mul_pos hu ht)
  let g (p : (ℝ × E2) × E2) := (p.1.1, p.2 - (z + p.1.1 • (p.1.2 - z)))
  have hu : ContDiff ℝ (↑(⊤ : ENat)) (fun p : (ℝ × E2) × E2 => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hq : ContDiff ℝ (↑(⊤ : ENat)) (fun p : (ℝ × E2) × E2 => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hg : ContDiff ℝ (↑(⊤ : ENat)) g :=
    hu.prodMk (contDiff_snd.sub (contDiff_const.add (hu.smul (hq.sub contDiff_const))))
  have hmap : MapsTo g domain (J ×ˢ {s : E2 | 0 < t ∨ s ≠ 0}) := fun p hp =>
    ⟨hp.1.1, Or.inl ht⟩
  have hP := O.contDiff.comp_contDiffOn (hf.1.comp hg.contDiffOn hmap)
  have hP₂ := hP.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hV := hv.1.comp contDiff_snd.contDiffOn (fun p (hp : p ∈ domain) => hp.2)
  exact hV.add (hP₂.sub contDiffOn_const)

theorem profileMove_uniform {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D D' t R : ℝ} (hD : 1 ≤ D) (hDD : D ≤ D') (ht : 0 < t)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : E2)
    {v : JoinContField} (hv : JoinContRegular (R + 1) v) :
    let I := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z (D' * t / 2)
    let P (p : ℝ × E2) := profileMove ψ D D' t A O z p.2 v p.1
    ContinuousOn (fun p : (ℝ × E2) × E2 => fderiv ℝ (P p.1) p.2)
      (I ×ˢ joinContDisk (R + 2)) ∧
    ∃ K ≥ (0 : ℝ), ∀ b ∈ Metric.closedBall z (D' * t / 2),
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ a' ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContDisk (R + 2),
        ‖P (a, b) x - P (a', b) x‖ ≤ K * |a - a'| := by
  intro I P
  let ratio (u : ℝ) := D' + u * (D - D')
  let J : Set ℝ := {u | 0 < ratio u}
  let Q := (J ×ˢ (univ : Set E2)) ×ˢ joinContRegion (R + 1)
  have hJ : IsOpen J :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hQ : IsOpen Q := (hJ.prod isOpen_univ).prod Metric.isOpen_ball
  have hI : Icc (0 : ℝ) 1 ⊆ J := by
    intro u hu
    change 0 < D' + u * (D - D')
    nlinarith only [hD, mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hDD)]
  have hsub : I ×ˢ joinContDisk (R + 2) ⊆ Q :=
    prod_mono (prod_mono hI (subset_univ _)) (Metric.closedBall_subset_ball (by linarith))
  let F (p : (ℝ × E2) × E2) := P p.1 p.2
  have hF : ContDiffOn ℝ 2 F Q := profileMove_contDiffOn hψ ht A O z hv
  refine ⟨(spatial_fderiv_continuousOn hQ hF).mono hsub, ?_⟩
  have hder := hF.continuousOn_fderiv_of_isOpen hQ (by norm_num : (1 : WithTop ENat) ≤ 2)
  have hcomp : IsCompact (I ×ˢ joinContDisk (R + 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := (hcomp.image_of_continuousOn (hder.norm.mono hsub)).bddAbove
  refine ⟨max 0 K, le_max_left _ _, fun b hb a ha a' ha' x hx => ?_⟩
  have hc : Convex ℝ (I ×ˢ joinContDisk (R + 2)) :=
    ((convex_Icc _ _).prod (convex_closedBall _ _)).prod (convex_closedBall _ _)
  have hd (p : (ℝ × E2) × E2) (hp : p ∈ I ×ˢ joinContDisk (R + 2)) : DifferentiableAt ℝ F p :=
    ((hF p (hsub hp)).contDiffAt (hQ.mem_nhds (hsub hp))).differentiableAt (by norm_num)
  have hB (p : (ℝ × E2) × E2) (hp : p ∈ I ×ˢ joinContDisk (R + 2)) :
      ‖fderiv ℝ F p‖ ≤ max 0 K := (hK (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  have ha₁ : ((a, b), x) ∈ I ×ˢ joinContDisk (R + 2) := ⟨⟨ha, hb⟩, hx⟩
  have ha₂ : ((a', b), x) ∈ I ×ˢ joinContDisk (R + 2) := ⟨⟨ha', hb⟩, hx⟩
  simpa only [F, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    Real.norm_eq_abs, max_eq_left (abs_nonneg (a - a'))]
    using hc.norm_image_sub_le_of_norm_fderiv_le hd hB ha₂ ha₁

end SigmaModel.DelSampleJoin
