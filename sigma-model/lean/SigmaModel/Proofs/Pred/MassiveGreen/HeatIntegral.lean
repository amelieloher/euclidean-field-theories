module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Heat integral for the massive Green function
P2:L2423. Laplace transform of the heat equation from the auxiliary CutHeatKernel.
-/

public section

namespace SigmaModel.MassiveGreen

open MeasureTheory Set Filter SigmaModel.Pred
open scoped Topology

structure HeatData (κ : Lattice → ℝ) (δ C : ℝ) where
  p : ℝ → Lattice → ℝ
  initial : ∀ x, p 0 x = if x = 0 then 1 else 0
  even : ∀ t, 0 ≤ t → ∀ x, p t (-x) = p t x
  deriv : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun t => p t x)
    (-∑' y, κ y * p t (x - y)) (Ici 0) t
  bound : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → s ≤ δ →
    ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x,
      |latticeDiff ds (p t) x| ≤ C / (1 + t) *
        ((Real.sqrt (1 + t))⁻¹ + s) ^ ds.length *
        Real.exp (-s * stepNorm x + C * t * s ^ 2)

variable {κ : Lattice → ℝ} {δ C m : ℝ} (H : HeatData κ δ C)

theorem HeatData.continuousOn (x : Lattice) : ContinuousOn (fun t => H.p t x) (Ici 0) :=
  fun t ht => (H.deriv t ht x).continuousWithinAt

theorem HeatData.uniform (hδ : 0 ≤ δ) (hC : 0 ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (x : Lattice) : |H.p t x| ≤ C := by
  have h := H.bound t 0 ht le_rfl hδ [] (by simp) x
  simp [latticeDiff] at h
  exact h.trans (div_le_self hC (by linarith))

@[expose] noncomputable def HeatData.green (m : ℝ) (x : Lattice) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-m * t) * H.p t x

theorem HeatData.integrable (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hm : 0 < m) (x : Lattice) :
    IntegrableOn (fun t => Real.exp (-m * t) * H.p t x) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -m) (neg_lt_zero.mpr hm) 0).const_mul C
  apply hi.mono'
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (H.continuousOn x |>.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (H.uniform hδ hC ht.le x) (Real.exp_nonneg _)

theorem HeatData.green_bound (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hm : 0 < m) (x : Lattice) :
    |H.green m x| ≤ C / m := by
  have hi := (integrableOn_exp_mul_Ioi (a := -m) (neg_lt_zero.mpr hm) 0).const_mul C
  calc
    _ ≤ ∫ t in Ioi 0, ‖Real.exp (-m * t) * H.p t x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi 0, C * Real.exp (-m * t) := by
      apply integral_mono_ae (H.integrable hδ hC hm x).norm hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (H.uniform hδ hC ht.le x) (Real.exp_nonneg _)
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hm)]; simp; ring

theorem HeatData.green_even (x : Lattice) : H.green m (-x) = H.green m x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [H.even t ht.le]

theorem HeatData.green_equation (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hm : 0 < m)
    (hκ : Summable κ) (x : Lattice) :
    HasSum (fun y => κ y * H.green m (x - y))
      ((if x = 0 then 1 else 0) - m * H.green m x) := by
  let f (y : Lattice) (t : ℝ) := κ y * (Real.exp (-m * t) * H.p t (x - y))
  have hf (y : Lattice) : IntegrableOn (f y) (Ioi 0) :=
    (H.integrable hδ hC hm (x - y)).const_mul _
  have hmass : Summable (fun y => ∫ t in Ioi 0, ‖f y t‖) := by
    apply (hκ.abs.mul_right (C/m)).of_nonneg_of_le
    · exact fun y => integral_nonneg fun _ => norm_nonneg _
    intro y
    have hi := (integrableOn_exp_mul_Ioi (a := -m) (neg_lt_zero.mpr hm) 0).const_mul
      (|κ y| * C)
    calc
      _ ≤ ∫ t in Ioi 0, (|κ y| * C) * Real.exp (-m * t) := by
        apply integral_mono_ae (hf y).norm hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ |κ y| * (Real.exp (-m*t) * C) := by
            gcongr
            exact H.uniform hδ hC ht.le _
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hm)]; simp; ring
  have hsint : IntegrableOn (fun t => ∑' y, f y t) (Ioi 0) := by
    have hi := (integrableOn_exp_mul_Ioi (a := -m) (neg_lt_zero.mpr hm) 0).const_mul
      ((∑' y, |κ y|) * C)
    apply hi.mono'
    · exact (AEMeasurable.tsum (fun y => (hf y).aemeasurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hb (y : Lattice) : ‖f y t‖ ≤ |κ y| * (C * Real.exp (-m*t)) := by
        simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [mul_comm C]
        gcongr
        exact H.uniform hδ hC ht.le _
      have hs := (hκ.abs.mul_right (C * Real.exp (-m*t))).of_nonneg_of_le
        (fun y => norm_nonneg (f y t)) hb
      calc
        _ ≤ ∑' y, ‖f y t‖ := norm_tsum_le_tsum_norm hs
        _ ≤ ∑' y, |κ y| * (C * Real.exp (-m*t)) :=
          hs.tsum_le_tsum hb (hκ.abs.mul_right _)
        _ = _ := by rw [tsum_mul_right]; ring
  have hs : Summable (fun y => κ y * H.green m (x-y)) := by
    apply (hκ.abs.mul_right (C/m)).of_norm_bounded
    intro y
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    exact H.green_bound hδ hC hm _
  convert hs.hasSum using 1
  -- Convert the derivative integral to the resolvent equation.
  have hsum : (∑' y, κ y * H.green m (x-y)) = ∫ t in Ioi 0, ∑' y, f y t := by
    rw [← integral_tsum_of_summable_integral_norm hf hmass]
    simp only [f, HeatData.green, integral_const_mul]
  let F (t : ℝ) := Real.exp (-m*t) * H.p t x
  let D (t : ℝ) := -(m * F t) - ∑' y, f y t
  have hD : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt F (D t) (Ici 0) t := by
    intro t ht
    have hd := (((hasDerivAt_id t).const_mul (-m)).exp.hasDerivWithinAt).mul
      (H.deriv t ht x)
    have he : (∑' y, f y t) = Real.exp (-m*t) * ∑' y, κ y * H.p t (x-y) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro y
      dsimp only [f]
      ring
    convert hd using 1
    · rfl
    · simp only [D, F, he, id_eq]
      ring
  have hDi : IntegrableOn D (Ioi 0) :=
    ((H.integrable hδ hC hm x).const_mul m).neg.sub hsint
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => C * Real.exp (-m*t))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, show F t = _ by rfl, abs_mul, abs_of_pos (Real.exp_pos _),
        mul_comm C]
      exact mul_le_mul_of_nonneg_left (H.uniform hδ hC ht x) (Real.exp_nonneg _)
    · simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hm)).2 tendsto_id)).const_mul C
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := D) (a := 0)
    (hD 0 self_mem_Ici).continuousWithinAt
    (fun t ht => (hD t (Ioi_subset_Ici_self ht)).hasDerivAt (Ici_mem_nhds ht)) hDi hlim
  rw [show (∫ t in Ioi 0, D t) = -(m * H.green m x) -
      (∑' y, κ y * H.green m (x-y)) by
    have hneg : IntegrableOn (fun t => -(m * F t)) (Ioi 0) :=
      ((H.integrable hδ hC hm x).const_mul m).neg
    dsimp only [D]
    rw [integral_sub hneg hsint, integral_neg, integral_const_mul, ← hsum]
    rfl] at heq
  simp only [F, mul_zero, Real.exp_zero, one_mul, H.initial] at heq
  linarith

theorem HeatData.isPlaneInverse (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hm : 0 < m)
    (hκ : Summable κ) (heven : ∀ x, κ (-x) = κ x) :
    IsPlaneInverse (convKer κ + m • kerOne) (convKer (H.green m)) := by
  let G := H.green m
  let A : Lattice → Lattice → ℝ := convKer κ + m • kerOne
  have hleft (x y : Lattice) :
      HasSum (fun z => A x z * convKer G z y) (kerOne x y) := by
    have h : HasSum (fun z : Lattice => κ z * G (y-x-z))
        ((if y-x = 0 then 1 else 0) - m * G (y-x)) :=
      H.green_equation hδ hC hm hκ (y-x)
    have h' : HasSum (fun z : Lattice => κ (z-x) * G (y-z))
        ((if y-x = 0 then 1 else 0) - m * G (y-x)) := by
      have ht := (Equiv.subRight x).hasSum_iff.mpr h
      convert ht using 1
      funext z
      change κ (z-x) * G (y-z) = κ (z-x) * G (y-x-(z-x))
      rw [sub_sub_sub_cancel_right]
    have hd : HasSum (fun z : Lattice => (if x = z then m * G (y-z) else 0))
        (m * G (y-x)) := by
      convert hasSum_ite_eq x (m * G (y-x)) using 1
      ext z
      by_cases he : x = z
      · subst z; simp
      · simp [he, Ne.symm he]
    have hxy : (if y-x = 0 then (1:ℝ) else 0) = kerOne x y := by
      simp [kerOne, sub_eq_zero, eq_comm]
    convert h'.add hd using 1
    · funext z
      simp only [A, convKer, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kerOne, add_mul]
      split <;> simp_all
    · rw [sub_add_cancel, hxy]
  intro x y
  refine ⟨hleft x y, ?_⟩
  convert hleft y x using 1
  · funext z
    have hk : κ (z-y) = κ (y-z) := by rw [← neg_sub, heven]
    have hg : G (z-x) = G (x-z) := by
      rw [← neg_sub]
      exact H.green_even _
    change G (z-x) * (κ (y-z) + m * kerOne z y) =
      (κ (z-y) + m * kerOne y z) * G (x-z)
    rw [hk, hg, show kerOne z y = kerOne y z by simp [kerOne, eq_comm], mul_comm]
  · simp [kerOne, eq_comm]

end SigmaModel.MassiveGreen
