module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S7.RefZ4Kernels.Volume
import Phi44.Proofs.S7.RefZ4Kernels.MassSmooth
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.Tannery
import Phi44.Proofs.S7.RefZ4Limit.LevelsKernels

/-!
# The mass derivative on the lattice

The finite-volume identities in paper lines 635 and 652 pass to the limit
in integrated form. The contracted columns have a summable exponential
majorant, and continuity of the contraction gives the derivative at zero.
-/

open Filter MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs.RefZ4MassDerivative

open RefZ4Volume

private theorem product_limit (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site)
    (hx : Summable (fun z => condMeanZ4 b 0 m ν t z x))
    (hy : Summable (fun z => condMeanZ4 b 0 m ν t z y)) :
    Tendsto (fun n => ((condMean b 0 m (side n) ν t)ᵀ * condMean b 0 m (side n) ν t)
      (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop
      (𝓝 (∑' z, condMeanZ4 b 0 m ν t z x * condMeanZ4 b 0 m ν t z y)) := by
  let M (n : ℕ) := b ^ m * side n
  have hM : Tendsto M atTop atTop := refZ4_tendsto_side _
  have hh := tendsto_periodized_pair _ _ hx hy M hM
  apply hh.congr'
  filter_upwards [refZ4_eventually_coord x side_tendsto, refZ4_eventually_coord y side_tendsto] with n hxn hyn
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hT := ((h b hb ho m ν hν).2.1 (side n) (refZ4_side_even n) t ht).2.2.2.2 0 (Nat.zero_le m)
  have ex := (hT a (refZ4Reduce _ x)).tsum_eq
  have ey := (hT a (refZ4Reduce _ y)).tsum_eq
  rw [refZ4_torusLift_reduce x hxn] at ex
  rw [refZ4_torusLift_reduce y hyn] at ey
  simpa only [M, Nat.sub_zero, Matrix.transpose_apply] using congrArg₂ (· * ·) ex ey

/-- The mass derivative is the contraction of the two lattice columns.
A bound for the torus mass derivative carries over to the derivative within
the nonnegative half-line. -/
public theorem mass_contraction (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (Hmean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Site,
      |condMeanZ4 b 0 m ν t x y| ≤ A * Real.exp (-a * siteNorm (x - ((b ^ m : ℕ) : ℤ) • y)))
    (x y : Site) {B₀ B : ℝ}
    (HT : ∀ n : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun u => (refCov b m (side n) ν u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y))
        ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m (side n) ν t)ᵀ * condMean b 0 m (side n) ν t)
          (refZ4Reduce _ x) (refZ4Reduce _ y)) t)
    (HB : ∀ n : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |deriv (fun u => (refCov b m (side n) ν u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)) t| ≤ B₀)
    (Htail : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |deriv (fun u => (refCov b m (side n) ν u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)) t| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun z => condMeanZ4 b 0 m ν t z x * condMeanZ4 b 0 m ν t z y) ∧
      HasDerivWithinAt (fun u => refInvZ4 b m ν u (x - y))
        ((((b : ℝ) ^ m) ^ 2)⁻¹ * ∑' z, condMeanZ4 b 0 m ν t z x * condMeanZ4 b 0 m ν t z y)
        (Set.Ici 0) t ∧
      |derivWithin (fun u => refInvZ4 b m ν u (x - y)) (Set.Ici 0) t| ≤ B := by
  let F (u : ℝ) := refInvZ4 b m ν u (x - y)
  let J (u : ℝ) := condMeanZ4 b 0 m ν u
  let d := (((b : ℝ) ^ m) ^ 2)⁻¹
  let D (u : ℝ) := d * ∑' z, J u z x * J u z y
  let Fn (n : ℕ) (u : ℝ) := (refCov b m (side n) ν u)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)
  let Dn (n : ℕ) (u : ℝ) := d * ((condMean b 0 m (side n) ν u)ᵀ * condMean b 0 m (side n) ν u)
    (refZ4Reduce _ x) (refZ4Reduce _ y)
  let G (w z : Site) := A * Real.exp (-a * siteNorm (z - ((b ^ m : ℕ) : ℤ) • w))
  have hsG (w : Site) : Summable (G w) := (refZ4_exp_summable ha _).mul_left _
  have hJ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (z w : Site) : |J u z w| ≤ A := by
    exact (Hmean u hu z w).trans (mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (refZ4_siteNorm_nonneg _))))
  have hdom (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : Site) :
      ‖J u z x * J u z y‖ ≤ G x z * A := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (Hmean u hu z x) (hJ u hu z y) (abs_nonneg _) (by positivity)
  have hsum (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      Summable (fun z => J u z x * J u z y) := ((hsG x).mul_right A).of_norm_bounded (hdom u hu)
  have hf (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (fun n => Fn n u) atTop (𝓝 (F u)) :=
    inv h hb ho m hν hu x y
  have hd (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (fun n => Dn n u) atTop (𝓝 (D u)) :=
    (product_limit h hb ho m hν hu x y
      ((hsG x).of_norm_bounded fun z => by rw [Real.norm_eq_abs]; exact Hmean u ⟨hu.1.le, hu.2⟩ z x)
      ((hsG y).of_norm_bounded fun z => by rw [Real.norm_eq_abs]; exact Hmean u ⟨hu.1.le, hu.2⟩ z y)).const_mul _
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hjc (z w : Site) : ContinuousOn (fun u => J u z w) (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    by_cases h0 : u = 0
    · subst u
      apply ContinuousWithinAt.mono _ Set.Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici]
      exact (h b hb ho m ν hν).2.2 z w |>.2.2.2.2 0 (Nat.zero_le m)
    · exact (RefZ4MassSmooth.mean_continuousAt ho 0 m hν'.le (lt_of_le_of_ne hu.1 (Ne.symm h0)) z w).continuousWithinAt
  have hDc : ContinuousOn D (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    apply Tendsto.const_mul
    refine tendsto_tsum_of_dominated_convergence ((hsG x).mul_right A) (fun z => ?_) ?_
    · exact (hjc z x u hu).mul (hjc z y u hu)
    · filter_upwards [self_mem_nhdsWithin] with v hv using hdom v hv
  have hDb (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) : |D u| ≤ B :=
    le_of_tendsto (hd u hu).abs (Htail.mono fun n hn => by
      dsimp only [Dn, d]
      rw [← (HT n u hu).deriv]
      exact hn u hu)
  let E (u : ℝ) := D (max 0 (min 1 u))
  have hE : Continuous E :=
    hDc.comp_continuous (f := fun u => max 0 (min 1 u))
      (continuous_const.max (continuous_const.min continuous_id))
      (fun u => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have hED (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : E u = D u := by
    simp only [E, min_eq_right hu.2, max_eq_right hu.1]
  have hDcont (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : |D u| ≤ B := by
    rcases eq_or_lt_of_le hu.1 with h0 | hp
    · subst u
      have hc0 : Tendsto E (𝓝[>] 0) (𝓝 (D 0)) := by
        rw [← hED 0 hu]
        exact hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply refZ4_le_at_zero _ hDb
      apply (hc0.congr' _).abs
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu' using hED u ⟨hu'.1.le, hu'.2⟩
    · exact hDb u ⟨hp, hu.2⟩
  have hDn (n : ℕ) : ContinuousOn (Dn n) (Set.Ioi 0) := by
    unfold Dn
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply ContinuousOn.const_mul
    refine continuousOn_finsetSum _ fun z _ => ContinuousOn.mul ?_ ?_ <;>
      exact ((referenceMatricesContDiff b (side n) m).2 0 (Nat.zero_le _) z _).continuousOn.comp
        (f := fun u => (ν, u)) (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hν', hu⟩)
  have hEq (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
      (∫ s in u..v, E s) = F v - F u := by
    have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.trans_le huv, hv⟩
    have hcont (n : ℕ) : ContinuousOn (Dn n) (Set.uIcc u v) :=
      (hDn n).mono (by rw [Set.uIcc_of_le huv]; exact fun z hz => hu.trans_le hz.1)
    have hftc (n : ℕ) : (∫ s in u..v, Dn n s) = Fn n v - Fn n u := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((hcont n).intervalIntegrable)
      rw [Set.uIcc_of_le huv]
      exact fun q hq => HT n q ⟨hu.trans_le hq.1, hq.2.trans hv⟩
    have hInt : Tendsto (fun n => ∫ s in u..v, Dn n s) atTop (𝓝 (∫ s in u..v, E s)) := by
      rw [intervalIntegral.integral_of_le huv]
      simp_rw [intervalIntegral.integral_of_le huv]
      let μ := volume.restrict (Set.Ioc u v)
      have hIoc : ∀ᵐ s ∂μ, s ∈ Set.Ioc u v := self_mem_ae_restrict measurableSet_Ioc
      have : IsFiniteMeasure μ := by
        exact ⟨by rw [show μ Set.univ = volume (Set.Ioc u v) from Measure.restrict_apply_univ _,
          Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => B₀)
      · exact Eventually.of_forall fun n =>
          ((hDn n).mono (fun s hs => hu.trans hs.1) :
            ContinuousOn (Dn n) (Set.Ioc u v)).aestronglyMeasurable measurableSet_Ioc
      · exact Eventually.of_forall fun n => hIoc.mono fun s hs => by
          have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.trans hs.1, hs.2.trans hv⟩
          dsimp only [Dn, d]
          rw [Real.norm_eq_abs, ← (HT n s hs').deriv]
          exact HB n s hs'
      · exact integrable_const _
      · filter_upwards [hIoc] with s hs
        have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.trans hs.1, hs.2.trans hv⟩
        rw [hED s ⟨hs'.1.le, hs'.2⟩]
        exact hd s hs'
    simp only [hftc] at hInt
    exact tendsto_nhds_unique hInt ((hf v hv').sub (hf u hu'))
  have hpos (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (D u) u := by
    let l := u / 2
    have hl := half_pos hu.1
    have hder := intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable l u)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt
    rw [hED u ⟨hu.1.le, hu.2.le⟩] at hder
    apply (hder.const_add (F l)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (half_lt_self hu.1) hu.2] with v hv
    rw [hEq l v hl hv.1 hv.2]
    ring
  have hf0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := ((h b hb ho m ν hν).2.2 (x - y) 0).2.1
  have hD0 : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) := by
    have hc : Tendsto E (𝓝[>] 0) (𝓝 (D 0)) := by
      rw [← hED 0 ⟨le_rfl, zero_le_one⟩]
      exact hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hc.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu using hED u ⟨hu.1.le, hu.2⟩
  have hD1 : Tendsto D (𝓝[<] 1) (𝓝 (D 1)) := by
    have hc : Tendsto E (𝓝[<] 1) (𝓝 (D 1)) := by
      rw [← hED 1 ⟨zero_le_one, le_rfl⟩]
      exact hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hc.congr'
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu using hED u ⟨hu.1, hu.2.le⟩
  have hf' : DifferentiableOn ℝ F (Set.Ioo 0 1) := fun u hu => (hpos u hu).differentiableAt.differentiableWithinAt
  have hzero : HasDerivWithinAt F (D 0) (Set.Ici 0) 0 := by
    have hs : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
    apply hasDerivWithinAt_Ici_of_tendsto_deriv hf' (hf0.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Ioi_self)) hs
    apply hD0.congr'
    filter_upwards [hs] with u hu using (hpos u hu).deriv.symm
  have hone : HasDerivAt F (D 1) 1 := by
    have hh := RefZ4MassSmooth.inv_differentiableAt ho m hν'.le zero_lt_one (x - y)
    have hs : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
    have hleft : HasDerivWithinAt F (D 1) (Set.Iic 1) 1 := by
      apply hasDerivWithinAt_Iic_of_tendsto_deriv hf' hh.continuousAt.continuousWithinAt hs
      apply hD1.congr'
      filter_upwards [hs] with u hu using (hpos u hu).deriv.symm
    rw [← hleft.derivWithin (uniqueDiffWithinAt_Iic 1), hh.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)]
    exact hh.hasDerivAt
  have hfD : HasDerivWithinAt F (D t) (Set.Ici 0) t := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst t
      exact hzero
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst t
      exact hone.hasDerivWithinAt
    · exact (hpos t ⟨h0, h1⟩).hasDerivWithinAt
  refine ⟨hsum t ht, hfD, ?_⟩
  change |derivWithin F (Set.Ici 0) t| ≤ B
  rw [hfD.derivWithin (uniqueDiffOn_Ici _ _ ht.1)]
  exact hDcont t ht

end Phi44.Proofs.RefZ4MassDerivative
