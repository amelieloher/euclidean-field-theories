module

public import KPZ.Proofs.Sec05.Free.Heat
public import KPZ.Statements.Sec05.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import KPZ.Proofs.Common.GaussianKernels

/-!
# The free transfer derivative

We complete the square on the plane and fold the nonnegative majorant
over the period cell, as in Section 5.1 and the proof of Lemma 5.12.
-/

namespace KPZ

open Set Filter MeasureTheory
open scoped ENNReal Topology

public theorem freeTransfer_contDiff {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    ContDiff ℝ 1 (fun zy : Plane × Plane => transferDensity l r t zy.1 zy.2) := by
  have ht := hr.trans hrt
  unfold transferDensity
  exact (((freeHeat_periodized_spatial hl (sub_pos.mpr hrt)).1.comp
    (contDiff_snd.sub contDiff_fst)).mul
    ((freeHeat_periodized_spatial hl hr).1.comp contDiff_snd)).div
    ((freeHeat_periodized_spatial hl ht).1.comp contDiff_fst)
      (fun zy => (freeHeat_periodized_pos hl ht zy.1).ne')

public theorem freeTransfer_deriv_integrable {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z : Plane) :
    IntegrableOn (fun y => ‖fderiv ℝ (fun z' => transferDensity l r t z' y) z‖) (cell l) := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  let F : Plane × Plane → ℝ := fun zy => transferDensity l r t zy.1 zy.2
  let L : Plane →L[ℝ] Plane × Plane := (ContinuousLinearMap.id ℝ Plane).prod 0
  have hs : ContDiff ℝ 1 F := freeTransfer_contDiff ha.ne' hr hrt
  have he (y : Plane) :
      fderiv ℝ (fun z' => transferDensity l r t z' y) z = (fderiv ℝ F (z, y)).comp L := by
    have hpair : HasFDerivAt (fun z' : Plane => (z', y)) L z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
    exact ((hs.differentiable (by norm_num) (z, y)).hasFDerivAt.comp z hpair).fderiv
  simp_rw [he]
  have hc : Continuous fun y : Plane => ‖(fderiv ℝ F (z, y)).comp L‖ :=
    (((ContinuousLinearMap.compL ℝ Plane (Plane × Plane) ℝ).flip L).continuous.comp
      ((hs.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))).norm
  refine (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Plane) (2 * l.toReal))).mono_set ?_
  intro x hx
  have hh (i : Fin 2) : |x i| ≤ l.toReal := by
    have hi := ENNReal.toReal_mono hlt.ne (le_of_lt (hx i))
    rw [ENNReal.toReal_ofReal (by positivity)] at hi
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hh 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hh 1) 2
  rw [sq_abs] at h0 h1
  nlinarith only [h0, h1, sq_nonneg l.toReal]

private theorem freeHeat_gradient_envelope {v : ℝ} (hv : 0 < v) (u : Plane) :
    heatKernel v u * ‖u‖ ≤ (4 * Real.sqrt v) * heatKernel (2 * v) u := by
  have hv' : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  let a := ‖u‖ / Real.sqrt v
  have harg : ‖u‖ ^ 2 / (4 * v) = a ^ 2 / 4 := by
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt hv.le]
    ring
  have ha : a ≤ 2 * Real.exp (a ^ 2 / 4) := by
    have hh := Real.add_one_le_exp (a ^ 2 / 4)
    nlinarith only [hh, sq_nonneg (a - 1)]
  have he : heatKernel v u = (2 * Real.exp (-a ^ 2 / 4)) * heatKernel (2 * v) u := by
    have hh : -‖u‖ ^ 2 / (2 * v) = -a ^ 2 / 4 + -‖u‖ ^ 2 / (2 * (2 * v)) := by
      simp only [neg_div]
      rw [← harg]
      ring
    unfold heatKernel
    rw [hh, Real.exp_add]
    field_simp
  rw [he]
  have hb : Real.exp (-a ^ 2 / 4) * a ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left ha (Real.exp_pos (-a ^ 2 / 4)).le
    rw [← mul_left_comm, ← Real.exp_add] at h
    have hz : -a ^ 2 / 4 + a ^ 2 / 4 = 0 := by ring
    rwa [hz, Real.exp_zero, mul_one] at h
  have hnorm : ‖u‖ = Real.sqrt v * a := by
    dsimp only [a]
    field_simp
  rw [hnorm]
  calc
    _ = (2 * Real.sqrt v * heatKernel (2 * v) u) *
        (Real.exp (-a ^ 2 / 4) * a) := by ring
    _ ≤ (2 * Real.sqrt v * heatKernel (2 * v) u) * 2 := by
      apply mul_le_mul_of_nonneg_left hb
      unfold heatKernel
      positivity
    _ = _ := by ring

private noncomputable def freeHeat_weighted (s A : ℝ) (x : Plane) : ℝ :=
  heatKernel s x * (A + ‖x‖ / s)

private theorem freeHeat_weighted_summable {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {s : ℝ} (hs : 0 < s) (A : ℝ) (x : Plane) :
    Summable (fun β : lattice l => freeHeat_weighted s A (x - β)) := by
  have hpSum := (freeHeat_summable hl hs x).mul_left A
  have hdSum := freeHeat_spaceSummable hl hs x
  refine (hpSum.add hdSum).congr fun β => ?_
  rw [freeHeatSpaceDeriv_norm hs, freeHeat_weighted]
  ring

private theorem freeHeat_weighted_planar {r s A : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : 0 ≤ A) (x : Plane) :
    (∫⁻ y : Plane, ENNReal.ofReal (freeHeat_weighted s A (y - x) * heatKernel r y)) ≤
      ENNReal.ofReal (heatKernel (r + s) x * (A + ‖x‖ / (r + s) + 4 / Real.sqrt s)) := by
  let t := r + s
  let v := r * s / t
  let m := (r / t) • x
  let B := A + ‖x‖ / t
  let K := 4 / Real.sqrt s
  have ht : 0 < t := add_pos hr hs
  have hv : 0 < v := by dsimp only [v]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hm : m - x = (-(s / t)) • x := by
    conv_lhs => arg 2; rw [← one_smul ℝ x]
    rw [← sub_smul]
    congr 1
    dsimp only [t]
    field_simp
    ring
  have hnorm (y : Plane) : ‖y - x‖ / s ≤ ‖y - m‖ / s + ‖x‖ / t := by
    have h := norm_add_le (y - m) (m - x)
    rw [sub_add_sub_cancel, hm, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hs.le ht.le)] at h
    have h' := div_le_div_of_nonneg_right h hs.le
    convert h' using 1
    field_simp
  have hcoeff : (4 * Real.sqrt v) / s ≤ K := by
    have hvs : v ≤ s := (div_le_iff₀ ht).mpr (by dsimp only [t]; nlinarith only [sq_nonneg s])
    calc
      _ ≤ (4 * Real.sqrt s) / s := by gcongr
      _ = K := by
        dsimp only [K]
        have hsq := Real.sq_sqrt hs.le
        have hne := (Real.sqrt_pos.mpr hs).ne'
        field_simp
        linarith
  have hn (w : ℝ) (hw : 0 < w) (y : Plane) : 0 ≤ heatKernel w y := by unfold heatKernel; positivity
  let g : ℝ → Plane → ℝ≥0∞ := fun w y => ENNReal.ofReal (heatKernel w (y - m))
  have hg (w : ℝ) : Measurable (g w) := by dsimp only [g, heatKernel]; fun_prop
  calc
    _ ≤ ∫⁻ y : Plane, ENNReal.ofReal (heatKernel t x) *
        (ENNReal.ofReal B * g v y + ENNReal.ofReal K * g (2 * v) y) := by
      apply lintegral_mono
      intro y
      dsimp only [g]
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hK,
        ← ENNReal.ofReal_add (mul_nonneg hB (hn _ hv _))
          (mul_nonneg hK (hn _ (by positivity) _)), ← ENNReal.ofReal_mul (hn _ ht _)]
      apply ENNReal.ofReal_le_ofReal
      unfold freeHeat_weighted
      rw [mul_right_comm, mul_comm (heatKernel s (y - x)), KPZ.heatKernel_mul_sub hr hs]
      calc
        _ ≤ heatKernel t x * (B * heatKernel v (y - m) +
            (heatKernel v (y - m) * ‖y - m‖) / s) := by
          have h := mul_le_mul_of_nonneg_left (add_le_add_right (hnorm y) A)
            (hn _ hv (y - m))
          have h' := mul_le_mul_of_nonneg_left h (hn _ ht x)
          dsimp only [B]
          linarith only [h', show heatKernel t x * (heatKernel v (y - m) *
              (‖y - m‖ / s + ‖x‖ / t + A)) =
              heatKernel t x * ((A + ‖x‖ / t) * heatKernel v (y - m) +
                heatKernel v (y - m) * ‖y - m‖ / s) by ring]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (hn _ ht x)
          refine (div_le_div_of_nonneg_right (freeHeat_gradient_envelope hv (y - m)) hs.le).trans ?_
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right hcoeff (hn _ (by positivity) _)
    _ = _ := by
      have hsum : Measurable (fun y => ENNReal.ofReal B * g v y +
          ENNReal.ofReal K * g (2 * v) y) := ((hg v).const_mul _).add ((hg (2 * v)).const_mul _)
      rw [lintegral_const_mul _ hsum, lintegral_add_left ((hg v).const_mul _),
        lintegral_const_mul _ (hg v), lintegral_const_mul _ (hg (2 * v))]
      have h₁ : ∫⁻ y, g v y = 1 := KPZ.lintegral_heatKernel_sub_right hv m
      have h₂ : ∫⁻ y, g (2 * v) y = 1 := KPZ.lintegral_heatKernel_sub_right (by positivity) m
      rw [h₁, h₂, mul_one, mul_one, ← ENNReal.ofReal_add hB hK,
        ← ENNReal.ofReal_mul (hn _ ht _)]

private theorem freeHeat_weighted_cell {l : ℝ≥0∞} (hl : 0 < l) (ha : 1 ≤ l.toReal)
    {r t A : ℝ} (hr : 0 < r) (hrt : r < t) (ht : 1 ≤ t) (hA : 0 ≤ A) (z : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal
      (periodize l (freeHeat_weighted (t - r) A) (y - z) * periodize l (heatKernel r) y)) ≤
      ENNReal.ofReal ((A + 4 / Real.sqrt (t - r) + freeHeatBound * (1 + torusNorm l z)) *
        periodize l (heatKernel t) z) := by
  let s := t - r
  have hs : 0 < s := sub_pos.mpr hrt
  have ha₀ : l.toReal ≠ 0 := (zero_lt_one.trans_le ha).ne'
  let F : Plane → ℝ := fun y => freeHeat_weighted s A (y - z)
  let G := heatKernel r
  have hF (y : Plane) : 0 ≤ F y := by dsimp only [F, freeHeat_weighted, heatKernel]; positivity
  have hG (y : Plane) : 0 ≤ G y := by dsimp only [G, heatKernel]; positivity
  have hf : Measurable (fun y => ENNReal.ofReal (F y)) := by
    dsimp only [F, freeHeat_weighted, heatKernel]; fun_prop
  have hg : Measurable (fun y => ENNReal.ofReal (G y)) := by dsimp only [G, heatKernel]; fun_prop
  have hFsum (y : Plane) : Summable (fun β : lattice l => F (y - β)) := by
    have h := freeHeat_weighted_summable ha₀ hs A (y - z)
    simpa only [F, sub_right_comm] using h
  have he (y : Plane) : periodize l (freeHeat_weighted s A) (y - z) = periodize l F y := by
    unfold periodize
    simp only [F, sub_right_comm]
  have : Countable (lattice l) := (freeLatticeEquiv l ha₀).surjective.countable
  have hp (y : Plane) : 0 ≤ periodize l F y := tsum_nonneg fun β => hF (y - β)
  have hfold : (∫⁻ y in cell l, ENNReal.ofReal
      (periodize l (freeHeat_weighted s A) (y - z) * periodize l G y)) =
      ∫⁻ y in cell l, moments_periodizeENN l (fun y => ENNReal.ofReal (G y)) y *
        moments_periodizeENN l (fun y => ENNReal.ofReal (F y)) y := by
    apply lintegral_congr
    intro y
    rw [he y, ENNReal.ofReal_mul (hp y), moments_periodizeENN_ofReal l hF (hFsum y),
      moments_periodizeENN_ofReal l hG (freeHeat_summable ha₀ hr y), mul_comm]
  rw [hfold]
  rw [moments_lintegral_periodize_mul hl hg hf]
  simp only [moments_periodizeENN, ← ENNReal.tsum_mul_left]
  have hm (β : lattice l) :
      Measurable (fun y : Plane => ENNReal.ofReal (G y) * ENNReal.ofReal (F (y + β))) :=
    hg.mul (hf.comp (measurable_id.add_const (β : Plane)))
  rw [lintegral_tsum (fun β => (hm β).aemeasurable)]
  let P := fun β : lattice l => heatKernel t (z - β)
  let c := A + 4 / Real.sqrt s
  have hPn (β : lattice l) : 0 ≤ P β := by dsimp only [P, heatKernel]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsumP : Summable P := freeHeat_summable ha₀ (hr.trans hrt) z
  have h₁ := freeHeat_firstMoment ha ht z
  have hterm (β : lattice l) :
      (∫⁻ y : Plane, ENNReal.ofReal (G y) * ENNReal.ofReal (F (y + β))) ≤
        ENNReal.ofReal (P β * c + P β * (‖z - β‖ / t)) := by
    have hh := freeHeat_weighted_planar hr hs hA (z - β)
    have hrt' : r + s = t := by dsimp only [s]; ring
    rw [hrt'] at hh
    convert hh using 2
    · funext y
      rw [← ENNReal.ofReal_mul (hG y)]
      congr 1
      rw [mul_comm]
      dsimp only [F, G]
      congr 2
      abel
    · dsimp only [c, P]
      ring
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun β => add_nonneg (mul_nonneg (hPn β) hc) (mul_nonneg (hPn β) (by positivity)))
    ((hsumP.mul_right c).add h₁.1), (hsumP.mul_right c).tsum_add h₁.1, tsum_mul_right]
  apply ENNReal.ofReal_le_ofReal
  change periodize l (heatKernel t) z * c + _ ≤ _
  linarith only [h₁.2]

public theorem freeTransfer_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (ha : 1 ≤ l.toReal) {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (z : Plane) :
    (∫ y in cell l, ‖fderiv ℝ (fun z' => transferDensity l r t z' y) z‖) ≤
      (2 * freeHeatBound + 4) * (1 + torusNorm l z + (Real.sqrt (t - r))⁻¹) := by
  let s := t - r
  let p := fun w => periodize l (heatKernel w)
  let A := freeHeatBound * (1 + torusNorm l z)
  have ha₀ : l.toReal ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hr₀ := zero_lt_one.trans_le hr
  have ht := hr.trans hrt.le
  have hs : 0 < s := sub_pos.mpr hrt
  have hpt : 0 < p t z := freeHeat_periodized_pos ha₀ (hr₀.trans hrt) z
  have hdz : 0 ≤ torusNorm l z := Metric.infDist_nonneg
  have hA : 0 ≤ A := mul_nonneg freeHeatBound_pos.le (by positivity)
  let D := fun (w : ℝ) (x : Plane) => ∑' β : lattice l, freeHeatSpaceDeriv w (x - β)
  have hDt := (freeHeat_periodized_spatial ha₀ (hr₀.trans hrt)).2 z
  have hnorm (w : ℝ) (hw : 0 < w) (x : Plane) :
      ‖D w x‖ ≤ ∑' β : lattice l, heatKernel w (x - β) * (‖x - β‖ / w) := by
    simpa only [D, freeHeatSpaceDeriv_norm hw] using
      norm_tsum_le_tsum_norm (freeHeat_spaceSummable ha₀ hw x)
  have htB : ‖D t z‖ ≤ A * p t z := (hnorm t (hr₀.trans hrt) z).trans
    (freeHeat_firstMoment ha ht z).2
  have hpoint (y : Plane) :
      ‖fderiv ℝ (fun z' => transferDensity l r t z' y) z‖ ≤
        (p t z)⁻¹ * (periodize l (freeHeat_weighted s A) (y - z) * p r y) := by
    have hpr : 0 < p r y := freeHeat_periodized_pos ha₀ hr₀ y
    have hps : 0 < p s (y - z) := freeHeat_periodized_pos ha₀ hs (y - z)
    have hsub : HasFDerivAt (fun z' : Plane => y - z') (-(ContinuousLinearMap.id ℝ Plane)) z :=
      (hasFDerivAt_id z).const_sub y
    have hc := ((freeHeat_periodized_spatial ha₀ hs).2 (y - z)).comp z hsub
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hc
    have hinv := (hasDerivAt_inv hpt.ne').comp_hasFDerivAt z hDt
    have he := (hc.mul_const (p r y)).mul hinv
    have he' : HasFDerivAt (fun z' => transferDensity l r t z' y)
        ((p s (y - z) * p r y) • (-((p t z) ^ 2)⁻¹ • D t z) +
          (p t z)⁻¹ • (p r y • -D s (y - z))) z := by
      exact he.congr_of_eventuallyEq (Eventually.of_forall fun z' => by
        simp only [transferDensity, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
        rfl)
    have hsplit : periodize l (freeHeat_weighted s A) (y - z) =
        A * p s (y - z) + ∑' β : lattice l,
          heatKernel s (y - z - β) * (‖y - z - β‖ / s) := by
      let g := fun β : lattice l => heatKernel s (y - z - β)
      let f := fun β : lattice l => g β * (‖y - z - β‖ / s)
      have hg := (freeHeat_summable ha₀ hs (y - z)).mul_left A
      have hf : Summable f := by
        have h := freeHeat_weighted_summable ha₀ hs A (y - z)
        have hh := h.sub hg
        refine hh.congr fun β => ?_
        dsimp only [freeHeat_weighted, f, g]
        ring
      have hh (β : lattice l) : freeHeat_weighted s A (y - z - β) = A * g β + f β := by
        dsimp only [freeHeat_weighted, g, f]
        ring
      unfold periodize
      simp_rw [hh]
      rw [hg.tsum_add hf, tsum_mul_left]
      rfl
    rw [he'.fderiv, hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hps.le, abs_of_nonneg hpr.le, abs_of_nonneg (inv_nonneg.mpr hpt.le),
      abs_of_nonneg (show 0 ≤ ((p t z) ^ 2)⁻¹ by positivity)]
    calc
      _ ≤ (p s (y - z) * p r y) * (((p t z) ^ 2)⁻¹ * (A * p t z)) +
          (p t z)⁻¹ * (p r y * ∑' β : lattice l,
            heatKernel s (y - z - β) * (‖y - z - β‖ / s)) := by gcongr; exact hnorm s hs (y - z)
      _ = _ := by field_simp
  have H := freeHeat_weighted_cell hl ha hr₀ hrt ht hA z
  have hL : (∫⁻ y in cell l, ENNReal.ofReal
      ‖fderiv ℝ (fun z' => transferDensity l r t z' y) z‖) ≤
      ENNReal.ofReal (A + 4 / Real.sqrt s + A) := by
    calc
      _ ≤ ∫⁻ y in cell l, ENNReal.ofReal ((p t z)⁻¹ *
          (periodize l (freeHeat_weighted s A) (y - z) * p r y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint y)
      _ ≤ _ := by
        have hmeas : Measurable fun y => ENNReal.ofReal
            (periodize l (freeHeat_weighted s A) (y - z) * p r y) := by
          have : Countable (lattice l) := (freeLatticeEquiv l ha₀).surjective.countable
          have h₁ : Measurable (fun y => periodize l (freeHeat_weighted s A) (y - z)) := by
            unfold periodize
            apply Measurable.tsum
            intro β
            unfold freeHeat_weighted heatKernel
            fun_prop
          exact ENNReal.measurable_ofReal.comp
            (h₁.mul (freeHeat_periodized_spatial ha₀ hr₀).1.continuous.measurable)
        simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpt.le)]
        rw [lintegral_const_mul _ hmeas]
        calc
          _ ≤ ENNReal.ofReal ((p t z)⁻¹) * ENNReal.ofReal
              ((A + 4 / Real.sqrt s + A) * p t z) := by gcongr
          _ = _ := ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpt.le)]
        congr 1
        change (p t z)⁻¹ * ((A + 4 / Real.sqrt s + A) * p t z) = _
        field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal
    (freeTransfer_deriv_integrable hl hlt hr₀ hrt z) (Eventually.of_forall fun y => norm_nonneg _)]
    at hL
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A + 4 / Real.sqrt s + A)).mp hL).trans ?_
  change A + 4 / Real.sqrt s + A ≤ (2 * freeHeatBound + 4) *
    (1 + torusNorm l z + (Real.sqrt s)⁻¹)
  dsimp only [A]
  rw [div_eq_mul_inv]
  nlinarith only [freeHeatBound_pos.le, hdz,
    show 0 ≤ (Real.sqrt s)⁻¹ by positivity,
    mul_nonneg freeHeatBound_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg s))]

end KPZ
