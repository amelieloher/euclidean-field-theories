module

public import KPZ.Proofs.Sec05.Trial.Transfer
public import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
The one-coordinate weight bound in Step 2 of the proof of Lemma 6.6.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.OneStep

private theorem freeHeat_bridgeProduct {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : Plane) :
    heatKernel r y * heatKernel s (y - x) =
      heatKernel (r + s) x * heatKernel (r * s / (r + s)) (y - (r / (r + s)) • x) := by
  have ht : 0 < r + s := add_pos hr hs
  unfold heatKernel
  have hexp : -‖y‖ ^ 2 / (2 * r) + -‖y - x‖ ^ 2 / (2 * s) =
      -‖x‖ ^ 2 / (2 * (r + s)) +
        -‖y - (r / (r + s)) • x‖ ^ 2 / (2 * (r * s / (r + s))) := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change -(y 0 ^ 2 + y 1 ^ 2) / (2 * r) +
      -((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / (2 * s) =
      -(x 0 ^ 2 + x 1 ^ 2) / (2 * (r + s)) +
      -((y 0 - (r / (r + s)) * x 0) ^ 2 + (y 1 - (r / (r + s)) * x 1) ^ 2) /
        (2 * (r * s / (r + s)))
    field_simp
    ring
  calc
    _ = ((2 * Real.pi * r)⁻¹ * (2 * Real.pi * s)⁻¹) *
        (Real.exp (-‖y‖ ^ 2 / (2 * r)) * Real.exp (-‖y - x‖ ^ 2 / (2 * s))) := by ring
    _ = _ := by
      rw [← Real.exp_add, hexp, Real.exp_add]
      field_simp

private theorem freeHeat_lintegral_translate {t : ℝ} (ht : 0 < t) (m : Plane) :
    (∫⁻ y : Plane, ENNReal.ofReal (heatKernel t (y - m))) = 1 := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    ((measurePreserving_add_right volume (-m)).lintegral_comp
      (f := fun y : Plane => ENNReal.ofReal (heatKernel t y))
      (by unfold heatKernel; fun_prop)).trans (resolvent_lintegral_heatKernel ht)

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
      rw [mul_right_comm, mul_comm (heatKernel s (y - x)), freeHeat_bridgeProduct hr hs]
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
      have h₁ : ∫⁻ y, g v y = 1 := freeHeat_lintegral_translate hv m
      have h₂ : ∫⁻ y, g (2 * v) y = 1 := freeHeat_lintegral_translate (by positivity) m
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

public theorem torusNorm_periodic (l : ℝ≥0∞) {b : Plane} (hb : b ∈ lattice l) (x : Plane) :
    torusNorm l (x + b) = torusNorm l x := by
  have hadd {x y : Plane} (hx : x ∈ lattice l) (hy : y ∈ lattice l) : x + y ∈ lattice l := by
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    refine ⟨m + n, ?_⟩
    ext i
    simp only [Pi.add_apply, Int.cast_add, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
    ring
  unfold torusNorm
  have himg : (fun y : Plane => y+b) '' lattice l = lattice l := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hadd hz hb
    · intro hy
      exact ⟨y + -b, hadd hy (WeightAux.neg_mem_lattice hb), by abel_nf⟩
  nth_rw 1 [← himg]
  exact Metric.infDist_image (isometry_add_right b)

public theorem torusNorm_le_side {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (x : Plane) :
    torusNorm l x ≤ l.toReal := by
  have hb := WeightAux.torusRep_sub_mem l x
  have hh := torusNorm_periodic l hb x
  rw [add_sub_cancel] at hh
  rw [← hh]
  exact ((Metric.infDist_le_dist_of_mem (WeightAux.zero_mem_lattice l)).trans_eq (dist_zero_right _)).trans
    (Foundations.Tools.norm_torusRep_le hl hlt x)

public theorem transferRow_torusNorm {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1) (z : Plane) :
    (∫⁻ y, ENNReal.ofReal (torusNorm l y) ∂
      ((volume.restrict (cell l)).withDensity (fun y =>
        ENNReal.ofReal (transferDensity l r t z y)))) ≤
      ENNReal.ofReal ((5 + freeHeatBound) * (1 + torusNorm l z)) := by
  let s := t-r
  have hs : 0 < s := sub_pos.mpr hrt
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith only [hgap]
  have hr₀ := zero_lt_one.trans_le hr
  have ht := hr.trans hrt.le
  have hL : 1 ≤ l.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  have ha : l.toReal ≠ 0 := (zero_lt_one.trans_le hL).ne'
  let P := periodize l (heatKernel t) z
  have hP : 0 < P := freeHeat_periodized_pos ha (hr₀.trans hrt) _
  let W := freeHeat_weighted s (torusNorm l z / s)
  have hZ : 0 ≤ torusNorm l z := Metric.infDist_nonneg
  have hI (y : Plane) :
      torusNorm l y * periodize l (heatKernel s) (y-z) ≤ s * periodize l W (y-z) := by
    unfold periodize
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply (freeHeat_summable ha hs (y-z)).mul_left _ |>.tsum_le_tsum _
      ((freeHeat_weighted_summable ha hs _ (y-z)).mul_left _)
    intro β
    have hβ := torusNorm_periodic l β.property (z + ((y-z) - (β : Plane)))
    have hh : z + ((y-z) - (β : Plane)) + β = y := by abel
    rw [hh] at hβ
    have hdist : torusNorm l y ≤ torusNorm l z + ‖(y-z) - (β : Plane)‖ := by
      have he : ‖(y-z) - (β : Plane)‖ = dist (z + ((y-z) - (β : Plane))) z := by
        rw [dist_eq_norm, add_sub_cancel_left]
      rw [hβ, he]
      exact Metric.infDist_le_infDist_add_dist
    dsimp [W, freeHeat_weighted]
    have hheat : 0 ≤ heatKernel s ((y-z) - (β : Plane)) := by unfold heatKernel; positivity
    calc
      _ ≤ (torusNorm l z + ‖(y-z) - (β : Plane)‖) *
          heatKernel s ((y-z) - (β : Plane)) := mul_le_mul_of_nonneg_right hdist hheat
      _ = _ := by field_simp
  have hK : Measurable (fun y => ENNReal.ofReal (torusNorm l y)) :=
    (Metric.continuous_infDist_pt (s := lattice l)).measurable.ennreal_ofReal
  have hdens : Measurable (transferDensity l r t z) :=
    (KPZ.Foundations.Killing.measurable_transferDensity l).comp
      (show Measurable (fun y : Plane => ((r,t),(z,y))) from
        measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens.ennreal_ofReal hK]
  let F (y : Plane) := ENNReal.ofReal (periodize l W (y-z) * periodize l (heatKernel r) y)
  have hFm : Measurable F := by
    have : Countable (lattice l) := (freeLatticeEquiv l ha).surjective.countable
    unfold F W periodize freeHeat_weighted heatKernel
    fun_prop
  have hbound := freeHeat_weighted_cell (zero_lt_one.trans_le hl) hL hr₀ hrt ht
    (show 0 ≤ torusNorm l z / s by positivity) z
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsqrt₁ : Real.sqrt s ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs₁
  calc
    _ ≤ ∫⁻ y in cell l, ENNReal.ofReal (s/P) * F y := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (transferDensity l r t z y) * ENNReal.ofReal (torusNorm l y) ≤
        ENNReal.ofReal (s/P) * ENNReal.ofReal (periodize l W (y-z) * periodize l (heatKernel r) y)
      rw [← ENNReal.ofReal_mul (KPZ.Foundations.Killing.transferDensity_nonneg hr₀ hrt _ _),
        ← ENNReal.ofReal_mul (div_nonneg hs.le hP.le)]
      apply ENNReal.ofReal_le_ofReal
      unfold transferDensity
      have hh := mul_le_mul_of_nonneg_right (hI y)
        (show 0 ≤ periodize l (heatKernel r) y / P from div_nonneg
          (freeHeat_periodized_pos ha hr₀ y).le hP.le)
      change _ ≤ (s/P) * (periodize l W (y-z) * periodize l (heatKernel r) y)
      convert hh using 1 <;> ring
    _ ≤ ENNReal.ofReal ((s/P) * ((torusNorm l z/s + 4/Real.sqrt s +
        freeHeatBound * (1 + torusNorm l z)) * P)) := by
      rw [lintegral_const_mul _ hFm, ENNReal.ofReal_mul (div_nonneg hs.le hP.le)]
      exact mul_le_mul_right hbound _
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (s/P) * ((torusNorm l z/s + 4/Real.sqrt s +
        freeHeatBound * (1 + torusNorm l z)) * P) =
        torusNorm l z + 4 * Real.sqrt s + s * (freeHeatBound * (1 + torusNorm l z)) by
          field_simp
          nlinarith only [Real.sq_sqrt hs.le]]
      have hb : 0 ≤ freeHeatBound * (1 + torusNorm l z) :=
        mul_nonneg freeHeatBound_pos.le (by positivity)
      nlinarith only [mul_le_of_le_one_left hb hs₁, hsqrt₁, hZ]

end KPZ.OneStep
