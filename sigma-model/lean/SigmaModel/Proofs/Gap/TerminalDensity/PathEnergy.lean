module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Energy change along a Lipschitz spin path
The path estimate for `GapTerminalDensity`, P2:L6209–6216.
-/

public section

namespace SigmaModel.GapTerminalDensity

open Compact MeasureTheory Set
open scoped ENat NNReal

/-- A uniform bound on unit single-site derivatives controls the change along a Lipschitz
path. The bound counts the sites allowed to move. -/
theorem abs_energy_sub_le_of_spin_path {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {f : Config X n → ℝ} {U : Set (Config X n)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (normalizedExtension f) (ambientChart U))
    (I : Finset X) {M : ℝ}
    (hsite : ∀ q ∈ U, ∀ x ∈ I, ∀ v : Amb n, ‖v‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension f) ((fun x => (q x : Amb n))) (Pi.single x v)‖ ≤ M)
    (γ : ℝ → Config X n) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    {V : ℝ≥0}
    (hlip : ∀ x, LipschitzOnWith V (fun t => γ t x) (Icc 0 1))
    (hfixed : ∀ x ∉ I, ∀ t ∈ Icc (0 : ℝ) 1, γ t x = γ 0 x) :
    |f (γ 1) - f (γ 0)| ≤ M * I.card * V := by
  by_cases hz : V = 0
  · have he : γ 1 = γ 0 := by
      funext x
      apply dist_eq_zero.mp
      refine le_antisymm ?_ dist_nonneg
      simpa [hz] using (hlip x).dist_le_mul 1 (by simp) 0 (by simp)
    simp [he, hz]
  have hv : 0 < V := lt_of_le_of_ne zero_le (Ne.symm hz)
  let u : ℝ → X → Amb n := fun t x => (γ t x : Amb n)
  let F := normalizedExtension f
  have hux (x : X) : LipschitzOnWith V (fun t => u t x) (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs => (hlip x).dist_le_mul t ht s hs
  have hu : LipschitzOnWith V u (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs =>
      (dist_pi_le_iff (by positivity)).2 fun x => (hux x).dist_le_mul t ht s hs
  have hO := CompactLocalCentres.isOpen_ambientChart U hU
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u t ∈ ambientChart U :=
    CompactLocalCentres.ambientChart_coe U (γ t) (hγ t ht)
  have hloc : LocallyLipschitzOn (u '' Icc (0 : ℝ) 1) F := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨L, s, hs, hL⟩ := (hf.contDiffAt (hO.mem_nhds (hmem t ht))).exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hu.continuousOn)
  have hFu := hL.comp hu (mapsTo_image _ _)
  have hac : AbsolutelyContinuousOnInterval (F ∘ u) 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L * V)
    rwa [uIcc_of_le zero_le_one]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖deriv (F ∘ u) t‖ ≤ M * I.card * V := by
    have ha := (hu.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_real measurableSet_Ioo
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with t ht hti
    have hnh : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds hti.1 hti.2
    have hd := (ht.differentiableAt (isOpen_Ioo.mem_nhds hti)).hasDerivAt
    have hCd : ContDiffAt ℝ 1 F (u t) := hf.contDiffAt (hO.mem_nhds
      (hmem t (Ioo_subset_Icc_self hti)))
    have hFd := (hCd.differentiableAt one_ne_zero).hasFDerivAt
    rw [(hFd.comp_hasDerivAt t hd).deriv]
    let w := deriv u t
    have hw (x : X) : HasDerivAt (fun s => u s x) (w x) t := hasDerivAt_pi.mp hd x
    have hw0 (x : X) (hx : x ∉ I) : w x = 0 := by
      have he : (fun s => u s x) =ᶠ[nhds t] fun _ => u 0 x := by
        filter_upwards [hnh] with s hs
        exact congrArg Subtype.val (hfixed x hx s hs)
      exact (hw x).unique ((hasDerivAt_const t (u 0 x)).congr_of_eventuallyEq he)
    have hsum : (∑ x ∈ I, Pi.single x (w x)) = w := by
      funext x
      classical
      simp only [Finset.sum_apply, Pi.single_apply, eq_comm (a := x)]
      rw [Finset.sum_ite_eq']
      split_ifs with hx
      · rfl
      · exact (hw0 x hx).symm
    have hone (x : X) (hx : x ∈ I) :
        ‖fderiv ℝ F (u t) (Pi.single x (w x))‖ ≤ M * V := by
      have hv' : 0 < (V : ℝ) := hv
      have hn := (hw x).le_of_lipschitzOn hnh (hux x)
      have hs : ‖(V : ℝ)⁻¹ • w x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv'.le)]
        simpa [hv'.ne'] using mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hv'.le)
      have hh := hsite (γ t) (hγ t (Ioo_subset_Icc_self hti)) x hx _ hs
      have he : w x = (V : ℝ) • ((V : ℝ)⁻¹ • w x) := by simp [smul_smul, hv'.ne']
      rw [he, Pi.single_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hv']
      exact (mul_le_mul_of_nonneg_left hh hv'.le).trans_eq (mul_comm _ _)
    change ‖fderiv ℝ F (u t) w‖ ≤ _
    rw [← hsum, map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hone).trans_eq (by simp; ring))
  have hftc := hac.integral_deriv_eq_sub
  have h0 (t : ℝ) : F (u t) = f (γ t) := CompactLocalCentres.normalizedExtension_coe f (γ t)
  simp only [Function.comp_apply, h0] at hftc
  rw [← hftc, ← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := hac.intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  refine (integral_mono_ae hi.norm (integrable_const _) hbound).trans_eq ?_
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

end SigmaModel.GapTerminalDensity
