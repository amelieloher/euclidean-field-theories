module

public import SigmaModel.Proofs.Del.SampleJoin.SmoothHomotopy
public import SigmaModel.Proofs.Del.SampleJoin.FlatPatch
public import SigmaModel.Proofs.Del.SampleJoin.ProfileEnergy
public import SigmaModel.Proofs.Geom.Profile.Family

/-!
# Changing the cutoff and rounding the centre for DelSampleJoin

A positive-scale profile can interpolate its cutoff ratio and centre inside the
flat disk with energy at most 4π plus the common tail error, P2:L4509–4511.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set

@[expose] noncomputable def profileMove (ψ : ℝ → ℝ) (D D' t : ℝ)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z z' : E2)
    (v : JoinContField) (u : ℝ) : JoinContField :=
  flatPatch v (fun x => O (insertionProfile ψ ((D' + u * (D - D')) * t) t
    A.toContinuousLinearEquiv (x - (z + u • (z' - z))))) (O (EuclideanSpace.single 2 1))

private theorem moving_profile_smooth {J : Set ℝ} {ψ ratio : ℝ → ℝ} {t : ℝ}
    {A : E2 ≃ₗᵢ[ℝ] E2} (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) {center : ℝ → E2}
    (hcenter : ContDiff ℝ (↑(⊤ : ENat)) center)
    (hprofile : ContDiffOn ℝ (↑(⊤ : ENat))
      (fun p : ℝ × E2 => insertionProfile ψ (ratio p.1 * t) t A.toContinuousLinearEquiv p.2)
      (J ×ˢ univ)) :
    ContDiffOn ℝ (↑(⊤ : ENat))
      (fun p : ℝ × E2 =>
        O (insertionProfile ψ (ratio p.1 * t) t A.toContinuousLinearEquiv (p.2 - center p.1)))
      (J ×ˢ univ) := by
  let g : ℝ × E2 → ℝ × E2 := fun p => (p.1, p.2 - center p.1)
  let f : ℝ × E2 → Amb 3 := fun p =>
    insertionProfile ψ (ratio p.1 * t) t A.toContinuousLinearEquiv p.2
  have hg : ContDiff ℝ (↑(⊤ : ENat)) g :=
    contDiff_fst.prodMk (contDiff_snd.sub (hcenter.comp contDiff_fst))
  have hmap : MapsTo g (J ×ˢ univ) (J ×ˢ univ) := fun p hp => ⟨hp.1, trivial⟩
  have hfg : ContDiffOn ℝ (↑(⊤ : ENat)) (f ∘ g) (J ×ˢ univ) :=
    hprofile.comp hg.contDiffOn hmap
  change ContDiffOn ℝ (↑(⊤ : ENat)) (O ∘ f ∘ g) _
  exact O.contDiff.comp_contDiffOn hfg

theorem profile_move_homotopy {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) :
    ∃ C > (0 : ℝ), ∀ {D D' t : ℝ}, 1 ≤ D → D ≤ D' → 0 < t →
    ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) {z z' : E2},
    ‖z' - z‖ ≤ D' * t / 2 →
    ∀ {R : ℝ} {S : Set E2} {v : JoinContField},
    Metric.closedBall z (3 * (D' * t)) ⊆ S →
    JoinContRegular (R + 1) v →
    EqOn v (fun _ => O (EuclideanSpace.single 2 1)) (Metric.ball z (3 * (D' * t))) →
    JoinContHomotopy R S (joinContEnergy v (joinContDisk R) + (4 * Real.pi + C / D ^ 2))
      (flatPatch v (fun x => O (insertionProfile ψ (D' * t) t A.toContinuousLinearEquiv (x - z)))
        (O (EuclideanSpace.single 2 1)))
      (flatPatch v (fun x => O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (x - z')))
        (O (EuclideanSpace.single 2 1))) (profileMove ψ D D' t A O z z' v) := by
  obtain ⟨C, hC, henergy⟩ := profile_energy_upper hψ
  refine ⟨C, hC, fun {D D' t} hD hDD ht A O {z z'} hzz {R S v} hS hv hflat => ?_⟩
  let ratio (u : ℝ) := D' + u * (D - D')
  let center (u : ℝ) := z + u • (z' - z)
  let J := {u | 0 < ratio u}
  let b := O (EuclideanSpace.single 2 1)
  let w (u : ℝ) (x : E2) :=
    O (insertionProfile ψ (ratio u * t) t A.toContinuousLinearEquiv (x - center u))
  let F (p : ℝ × E2) := flatPatch v (w p.1) b p.2
  have hd' : 0 < D' := by linarith
  have hratio (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : D ≤ ratio u ∧ ratio u ≤ D' := by
    dsimp [ratio]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hDD)]
    · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.1 (sub_nonpos.mpr hDD))
  have hr_cont : ContDiff ℝ (↑(⊤ : ENat)) ratio :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hc_cont : ContDiff ℝ (↑(⊤ : ENat)) center :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hJ : IsOpen J := isOpen_lt continuous_const hr_cont.continuous
  have htJ : Icc (0 : ℝ) 1 ⊆ J := fun u hu => (zero_lt_one.trans_le hD).trans_le (hratio u hu).1
  have hfamily := InsertionProfileFamily.proof ψ hψ J hJ (fun u => ratio u * t) (fun _ => t)
    (fun _ => A.toContinuousLinearEquiv) (hr_cont.mul contDiff_const).contDiffOn
    contDiff_const.contDiffOn contDiff_const.contDiffOn (fun u hu => mul_pos hu ht)
  have hwF : ContDiffOn ℝ (↑(⊤ : ENat)) (fun p : ℝ × E2 => w p.1 p.2) (J ×ˢ univ) :=
    moving_profile_smooth O hc_cont (hfamily.1.mono (fun p hp => ⟨hp.1, Or.inl ht⟩))
  have hF : ContDiffOn ℝ 2 F (J ×ˢ joinContRegion (R + 1)) := by
    have hv' := hv.1.comp contDiff_snd.contDiffOn (fun (p : ℝ × E2)
        (hp : p ∈ J ×ˢ joinContRegion (R + 1)) => hp.2)
    have hw' := (hwF.mono (prod_mono_right (subset_univ (joinContRegion (R + 1))))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
    exact hv'.add (hw'.sub contDiffOn_const)
  let ρ := 3 * (D' * t)
  let r := 5 * (D' * t) / 2
  have hr : r < ρ := by dsimp [r, ρ]; nlinarith only [mul_pos hd' ht]
  have hfar (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      EqOn (w u) (fun _ => b) (Metric.closedBall z r)ᶜ := by
    intro x hx
    have hx' : r < ‖x - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hcent : ‖center u - z‖ ≤ D' * t / 2 := by
      change ‖z + u • (z' - z) - z‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_mul hu.2 hzz (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hn := norm_sub_le (x - center u) (z - center u)
    rw [sub_sub_sub_cancel_right, norm_sub_rev z (center u)] at hn
    have hrad := mul_le_mul_of_nonneg_right (hratio u hu).2 ht.le
    have hsep : 2 * (ratio u * t) ≤ ‖x - center u‖ := by dsimp [r] at hx'; linarith
    exact congrArg O ((hfamily.2 u (htJ hu) (x - center u)).2 hsep)
  have hunit (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : E2) : ‖w u x‖ = 1 := by
    change ‖O (insertionProfile ψ (ratio u * t) t A.toContinuousLinearEquiv (x - center u))‖ = 1
    rw [O.norm_map]
    exact (hfamily.2 u (htJ hu) (x - center u)).1 (Or.inl ht)
  have hwreg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : JoinContRegular (R + 1) (w u) := by
    let g : E2 → ℝ × E2 := fun x => (u, x)
    have hg : ContDiffOn ℝ (↑(⊤ : ENat)) g (joinContRegion (R + 1)) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hmap : MapsTo g (joinContRegion (R + 1)) (J ×ˢ univ) :=
      fun _ _ => ⟨htJ hu, trivial⟩
    have hw : ContDiffOn ℝ (↑(⊤ : ENat)) ((fun p : ℝ × E2 => w p.1 p.2) ∘ g)
        (joinContRegion (R + 1)) := hwF.comp hg hmap
    refine ⟨hw.of_le ?_, fun x _ => hunit u hu x⟩
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)
  have hfreg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
    flatPatch_regular hr hv (hwreg u hu) hflat (hfar u hu)
  have hpatch (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : EqOn (flatPatch v (w u) b) v Sᶜ :=
    (flatPatch_eqOn_outside (hfar u hu)).mono
      (compl_subset_compl.2 ((Metric.closedBall_subset_closedBall hr.le).trans hS))
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      joinContEnergy (flatPatch v (w u) b) (joinContDisk R) ≤
        joinContEnergy v (joinContDisk R) + (4 * Real.pi + C / D ^ 2) := by
    rw [flatPatch_energy hr (by linarith : R < R + 1 + 2) hv (hwreg u hu) hflat (hfar u hu)]
    have he' := henergy (hD.trans (hratio u hu).1) ht A O (-center u) (joinContDisk R)
    have hb : C / (ratio u)^2 ≤ C / D^2 :=
      div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by linarith) (hratio u hu).1 2)
    have he'' : joinContEnergy (w u) (joinContDisk R) ≤ 4 * Real.pi + C / (ratio u)^2 := by
      simpa only [w, sub_eq_add_neg] using he'
    linarith only [he'', hb]
  have hhom := joinContHomotopy_of_jointSmooth hJ htJ hF
    (fun u hu x hx => (hfreg u hu).2 x (Metric.ball_subset_ball (by linarith) hx))
    (fun u hu => (hpatch u hu).trans (hpatch 0 (by simp)).symm) he
  have hratio₀ : ratio 0 = D' := by simp [ratio]
  have hratio₁ : ratio 1 = D := by dsimp [ratio]; ring
  have hc₀ : center 0 = z := by simp [center]
  have hc₁ : center 1 = z' := by simp [center]
  change JoinContHomotopy _ _ _ _ _ (fun a x => F (a, x))
  simpa only [F, w, hratio₀, hratio₁, hc₀, hc₁] using hhom

end SigmaModel.DelSampleJoin
