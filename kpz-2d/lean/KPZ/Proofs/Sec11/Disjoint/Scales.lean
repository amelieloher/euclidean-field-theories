module

import KPZ.Proofs.Sec11.Derivative.AreaScale
import KPZ.Proofs.Sec11.Kernels.GridCut
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Sec11.Kernels.Scale
import KPZ.Proofs.Sec11.Units.Scale
public import KPZ.Statements.Sec10.Boxes
public import KPZ.Statements.Sec11.PrelimitKernel
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Growth and variance estimates for the torus approximation in Lemma 11.8. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.DisjointPaths

variable {η : Mollifier} {Cw δ cs G : ℝ}

theorem radius_square (S : KernelScale Cw) (hT : 0 ≤ S.T) :
    S.radius η ^ 2 = S.T * S.size η S.T :=
  Real.sq_sqrt (mul_nonneg hT (Units.size_pos S _).le)

theorem slice_apply (S : KernelScale Cw) (st : OrderedTimes)
    (h : 2 ≤ S.T * (st.1.2 - st.1.1)) (p : Plane × Plane) (ω : S.Ω) :
    S.continuousSlice η st ω p = S.landscape η st.1.1 st.1.2 p.1 p.2 ω := by
  have he : S.T * st.1.2 - S.T * st.1.1 = S.T * (st.1.2 - st.1.1) := by ring
  have ht : S.T * st.1.1 + 2 ≤ S.T * st.1.2 := by linarith only [he, h]
  have hcont := (Foundations.twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (KernelEstimates.cutoff_le_side S) S.Ω S.P S.ξ S.white.toIsWhiteNoise _ _ ht).2.2.2 ω
  let u := S.T * (st.1.2 - st.1.1)
  have hu : 0 < u := zero_lt_two.trans_le h
  have hheat : Continuous (fun z : Plane => Real.log (heatKernel u z)) := by
    have hc : Continuous (heatKernel u) := by
      unfold heatKernel
      exact continuous_const.mul (Real.continuous_exp.comp ((continuous_id.norm.pow 2).neg.div_const _))
    exact hc.log fun z => by unfold heatKernel; positivity
  have hmap : Continuous (fun z : Plane × Plane => (S.radius η • z.1, S.radius η • z.2)) :=
    (continuous_fst.const_smul (S.radius η)).prodMk (continuous_snd.const_smul (S.radius η))
  have hdiff : Continuous (fun z : Plane × Plane => S.radius η • z.2 - S.radius η • z.1) :=
    (continuous_snd.const_smul (S.radius η)).sub (continuous_fst.const_smul (S.radius η))
  have hs : Continuous (fun z : Plane × Plane => S.landscape η st.1.1 st.1.2 z.1 z.2 ω) := by
    unfold KernelScale.landscape freeHeight
    rw [he]
    exact (((hcont.comp hmap).add (hheat.comp hdiff)).sub continuous_const).div_const _
  unfold KernelScale.continuousSlice
  rw [ite_eq_left h, dite_eq_left hs]
  rfl

theorem size_ratio_lower (hG : HasUniformGrowthBounds η Cw δ cs G) (S : KernelScale Cw)
    {w : ℝ} (hw : 1 ≤ w) (hT : 2 ≤ S.T / w) :
    G⁻¹ * w ^ δ ≤ S.size η S.T / S.size η (S.T / w) := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hT0 : 0 < S.T := by
    have h := (le_div_iff₀ hw0).1 hT
    exact (mul_pos zero_lt_two hw0).trans_le h
  have hle : S.T / w ≤ S.T := div_le_self hT0.le hw
  have hr : S.T / (S.T / w) = w := by field_simp
  have h := (hG.2.2.2.2 S.Ωp S.Pp S.ξp S.whiteP S.d S.v S.window _ _ hT hle).1
  rwa [hr] at h

theorem radius_short_le (hG : HasUniformGrowthBounds η Cw δ cs G) (S : KernelScale Cw)
    {w : ℝ} (hw : 1 ≤ w) (hT : 2 ≤ S.T / w) :
    growthRadius η S.d S.v S.Pp S.ξp (S.T / w) ≤ Real.sqrt G * S.radius η := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hTp : 0 < S.T / w := by linarith
  have ht : 0 < S.T := (div_pos_iff.mp hTp).resolve_right (by simp [not_lt_of_ge hw0.le]) |>.1
  have hG0 : 0 < G := zero_lt_one.trans_le hG.2.2.2.1
  have h := size_ratio_lower hG S hw hT
  have h' : G⁻¹ ≤ S.size η S.T / S.size η (S.T / w) :=
    (le_mul_of_one_le_right (inv_nonneg.2 hG0.le) (Real.one_le_rpow hw hG.1.le)).trans h
  have hsize : S.size η (S.T / w) ≤ G * S.size η S.T := by
    rw [inv_eq_one_div, div_le_div_iff₀ hG0 (Units.size_pos S _)] at h'
    simpa [mul_comm] using h'
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Units.radius_pos S
    ht).le)).1
  rw [mul_pow, Real.sq_sqrt hG0.le, radius_square S ht.le]
  change (Real.sqrt (S.T / w * S.size η (S.T / w))) ^ 2 ≤ _
  rw [Real.sq_sqrt (mul_nonneg hTp.le (Units.size_pos S _).le)]
  exact (mul_le_mul (div_le_self ht.le hw) hsize (Units.size_pos S _).le ht.le).trans_eq (by ring)

theorem box_size_le (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧ ∀ (S : KernelScale Cw) (t : ℝ), 2 ≤ t →
      K * growthRadius η S.d S.v S.Pp S.ξp t ≤ S.side.toReal →
      twoEndedGrowthSize η S.d S.v S.P S.ξ t ≤ (1 + C) * S.size η t := by
  obtain ⟨K, hK, hbox⟩ := hbox η Cw hCw
  obtain ⟨C, hC, hbox⟩ := hbox 1 2 zero_lt_one (by norm_num)
  refine ⟨K, C, hK, hC, ?_⟩
  intro S t ht hl
  let F := twoEndedHeight η S.d S.v S.ξ 0 t 0 0
  let D := velocity η S.d S.v S.Pp S.ξp * t
  let f := fun ω => F ω - D
  let r := growthRadius η S.d S.v S.Pp S.ξp t
  let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η S.d S.v S.ξ 0 (0 + t) (r • x) (r • y) ω - D| /
      (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ))
  have hF : Measurable F := (Foundations.twoEndedConvex η S.d S.v S.side
    S.window.d_pos S.window.v_pos.le (KernelEstimates.cutoff_le_side S) S.Ω S.P S.ξ
      S.white.toIsWhiteNoise
    0 t (by simpa only [zero_add] using ht)).2.1 0 0
  have hf : Measurable f := hF.sub_const _
  have hx : ∀ ω, ‖f ω‖ₑ ≤ X ω := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs]
    have he : ENNReal.ofReal (|twoEndedHeight η S.d S.v S.ξ 0 (0 + t) (r • (0 : Plane))
        (r • (0 : Plane)) ω - D| / (1 + ‖(0 : Plane)‖ + ‖(0 : Plane)‖) ^ (1 : ℝ)) ≤ X ω :=
      le_iSup₂_of_le (0 : Plane) (0 : Plane) le_rfl
    simpa only [f, F, norm_zero, smul_zero, zero_add, add_zero, Real.rpow_one, div_one] using he
  have hbox' := (hbox S.side S.side_ge S.side_lt S.Ωp S.Pp S.ξp S.whiteP
    S.Ω S.P S.ξ S.white S.d S.v S.window 0 t ht hl).2
  have hn : eLpNorm f 2 S.P ≤ ENNReal.ofReal (C * S.size η t) :=
    (eLpNorm_mono_enorm (g := X) hf.aestronglyMeasurable (by simpa using hx)).trans (by simpa [X, D, r, KernelScale.size] using hbox')
  have hfLp : MemLp f 2 S.P := hn.trans_lt ENNReal.ofReal_lt_top
  have hCS : 0 ≤ C * S.size η t := mul_nonneg hC.le (Units.size_pos S _).le
  have hev : evariance f S.P ≤ eLpNorm f 2 S.P ^ 2 := by
    rw [evariance_def' hfLp.aestronglyMeasurable]
    apply tsub_le_self.trans
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hfLp.aestronglyMeasurable]
    have he := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := S.P) (f := f) (q := 2) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using he.le
  have hv : variance f S.P ≤ (C * S.size η t) ^ 2 := by
    rw [variance]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_pow hCS]
    exact hev.trans (by gcongr)
  have hs : Real.sqrt (variance f S.P) ≤ C * S.size η t :=
    (Real.sqrt_le_iff.2 ⟨hCS, hv⟩)
  rw [variance_sub_const hF.aestronglyMeasurable] at hs
  change 1 + Real.sqrt (variance F S.P) ≤ _
  nlinarith only [hs, Units.size_one_le (η := η) S t]

end KPZ.DisjointPaths
