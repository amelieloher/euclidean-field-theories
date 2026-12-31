module

public import SigmaModel.Statements.Bg.Kernels.ContourShift
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Periodic contour shift and strip estimates

`ContourShift`, `StripCoefficientDecay`, and `StripCauchy` supply the estimates used at
L847–L871, L970–L993, and L6695–L6727.
The coordinate rectangle argument follows the approach in the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Contour.lean` (no licence found in the checkout).


-/

public section

open Complex MeasureTheory Set
open scoped BigOperators Interval

namespace SigmaModel.Bg

private theorem periodicRectangle {a t : ℝ} (ht : |t| < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | |z.im| < a})
    (hp : Function.Periodic F ((2 * Real.pi : ℝ) : ℂ)) :
    (∫ x : ℝ in -Real.pi..Real.pi, F x) =
      ∫ x : ℝ in -Real.pi..Real.pi, F (x + t * I) := by
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨-Real.pi, 0⟩ ⟨Real.pi, t⟩ (hF.mono fun z hz => by
      have h : z.im ∈ [[(0 : ℝ), t]] := hz.2
      have hlo : -|t| ≤ min 0 t := le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)
      have hhi : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
      exact (abs_le.mpr ⟨hlo.trans h.1, h.2.trans hhi⟩).trans_lt ht)
  have hside (y : ℝ) : F ((Real.pi : ℂ) + y * I) = F ((-Real.pi : ℝ) + y * I) := by
    convert hp (((-Real.pi : ℝ) : ℂ) + y * I) using 2
    push_cast
    ring
  change (∫ x : ℝ in -Real.pi..Real.pi, F (x + (0 : ℝ) * I)) -
    (∫ x : ℝ in -Real.pi..Real.pi, F (x + t * I)) +
    I • (∫ y : ℝ in 0..t, F ((Real.pi : ℂ) + y * I)) -
    I • (∫ y : ℝ in 0..t, F ((-Real.pi : ℝ) + y * I)) = 0 at hrect
  simp only [ofReal_zero, zero_mul, add_zero, hside, add_sub_cancel_right,
    sub_eq_zero] at hrect
  exact hrect

private theorem normalizedRectangle {a t : ℝ} (ht : |t| < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | |z.im| < a})
    (hp : Function.Periodic F ((2 * Real.pi : ℝ) : ℂ)) :
    (∫ x in Icc (-1 / 2 : ℝ) (1 / 2), F ((2 * Real.pi * x : ℝ) : ℂ)) =
      ∫ x in Icc (-1 / 2 : ℝ) (1 / 2), F (((2 * Real.pi * x : ℝ) : ℂ) + t * I) := by
  have hc : (2 * Real.pi) ≠ 0 := by positivity
  have hlo : 2 * Real.pi * (-1 / 2) = -Real.pi := by ring
  have hhi : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => F x) hc,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => F (x + t * I)) hc,
    hlo, hhi, periodicRectangle ht hF hp]

private noncomputable def shiftedMomentum (v u : Fin 2 → ℝ) : Fin 2 → ℂ :=
  fun i => ((2 * Real.pi * u i : ℝ) : ℂ) + v i * I

private theorem shiftedMomentum_mem {a : ℝ} {v : Fin 2 → ℝ} (hv : ∀ i, |v i| < a)
    (u : Fin 2 → ℝ) : shiftedMomentum v u ∈ momentumStrip a := by
  intro i
  simpa [shiftedMomentum, add_im, mul_im] using hv i

private theorem integrable_shifted {a : ℝ} {F : (Fin 2 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (momentumStrip a)) {v : Fin 2 → ℝ} (hv : ∀ i, |v i| < a) :
    IntegrableOn (fun u => F (shiftedMomentum v u)) unitMomentumCube := by
  have hc : Continuous (fun u => F (shiftedMomentum v u)) :=
    hF.continuousOn.comp_continuous (by unfold shiftedMomentum; fun_prop) (shiftedMomentum_mem hv)
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

private theorem cube_measure :
    (volume : Measure (Fin 2 → ℝ)).restrict unitMomentumCube =
      Measure.pi (fun _ => volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) := by
  rw [volume_pi, ← Measure.restrict_pi_pi]
  congr 1
  ext u
  simp [unitMomentumCube, Pi.le_def]

private theorem cube_coordinate (i : Fin 2) {F : (Fin 2 → ℝ) → ℂ}
    (hF : IntegrableOn F unitMomentumCube) :
    (∫ u in unitMomentumCube, F u) =
      ∫ v, (∫ s in Icc (-1 / 2 : ℝ) (1 / 2), F (i.insertNth s v))
        ∂(Measure.pi fun _ : Fin 1 => volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) := by
  let μ := volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))
  rw [cube_measure]
  have hF' : Integrable F (Measure.pi fun _ : Fin 2 => μ) := cube_measure ▸ hF
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) i
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => μ) i).symm e
  have hcomp := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hF'
  exact (he.integral_comp' F).symm.trans (integral_prod_symm _ hcomp)

private theorem shifted_coordinate (i : Fin 2) (v : Fin 2 → ℝ) (u : Fin 1 → ℝ)
    (s t : ℝ) :
    shiftedMomentum (Function.update v i t) (i.insertNth s u) =
      i.insertNth (((2 * Real.pi * s : ℝ) : ℂ) + t * I)
        (fun j => shiftedMomentum v (i.insertNth 0 u) (i.succAbove j)) := by
  funext k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
  · simp [shiftedMomentum]
  · simp [shiftedMomentum, Fin.succAbove_ne]

private theorem update_in_strip {a : ℝ} {v : Fin 2 → ℝ} (hv : ∀ i, |v i| < a)
    (i : Fin 2) {t : ℝ} (ht : |t| < a) : ∀ j, |Function.update v i t j| < a := by
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simpa [Function.update_of_ne h] using hv j

private theorem periodic_coordinate_shift {a : ℝ} (ha : 0 < a)
    {F : (Fin 2 → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (momentumStrip a))
    (hp : MomentumPeriodic F) (i : Fin 2) {v : Fin 2 → ℝ} (hv : ∀ j, |v j| < a)
    {t : ℝ} (ht : |t| < a) :
    (∫ u in unitMomentumCube, F (shiftedMomentum (Function.update v i 0) u)) =
      ∫ u in unitMomentumCube, F (shiftedMomentum (Function.update v i t) u) := by
  have hz : |(0 : ℝ)| < a := by simpa using ha
  rw [cube_coordinate i (integrable_shifted hF (update_in_strip hv i hz)),
    cube_coordinate i (integrable_shifted hF (update_in_strip hv i ht))]
  apply integral_congr_ae
  filter_upwards with u
  let rest := fun j => shiftedMomentum v (i.insertNth 0 u) (i.succAbove j)
  let slice := fun z => F (i.insertNth z rest)
  have hd : DifferentiableOn ℂ slice {z | |z.im| < a} := by
    refine hF.comp (differentiable_pi.mpr fun k => ?_).differentiableOn ?_
    · rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
      · simp only [Fin.insertNth_apply_same]
        fun_prop
      · simpa only [Fin.insertNth_apply_succAbove] using differentiable_const (rest j)
    · intro z hz k
      rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
      · simpa only [Fin.insertNth_apply_same, mem_ofPred_eq] using hz
      · simpa only [Fin.insertNth_apply_succAbove] using
          shiftedMomentum_mem hv (i.insertNth 0 u) (i.succAbove j)
  have hperiod : Function.Periodic slice ((2 * Real.pi : ℝ) : ℂ) := by
    intro z
    simpa [slice, Fin.update_insertNth] using hp i (i.insertNth z rest)
  simpa only [shifted_coordinate, ofReal_zero, zero_mul, add_zero, rest, slice] using
    normalizedRectangle ht hd hperiod

private theorem shift_all_coordinates {a : ℝ} (ha : 0 < a) {J : (Fin 2 → ℝ) → ℂ}
    {v : Fin 2 → ℝ} (hv : ∀ i, |v i| < a)
    (hstep : ∀ (i : Fin 2) (w : Fin 2 → ℝ), (∀ j, |w j| < a) →
      ∀ t, |t| < a → J (Function.update w i 0) = J (Function.update w i t)) :
    J 0 = J v := by
  classical
  let w (s : Finset (Fin 2)) (j : Fin 2) := if j ∈ s then v j else 0
  suffices h : ∀ s, J 0 = J (w s) by simpa [w] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [w]; rfl
  | insert i s hi ih =>
    have hw (j : Fin 2) : |w s j| < a := by
      by_cases hj : j ∈ s
      · simpa [w, hj] using hv j
      · simpa [w, hj] using ha
    have hzero : Function.update (w s) i 0 = w s := by simp [w, hi]
    have hnext : Function.update (w s) i (v i) = w (insert i s) := by
      funext j
      by_cases hj : j = i
      · simp [hj, w]
      · simp [w, hj]
    exact ih.trans (by simpa only [hzero, hnext] using hstep i (w s) hw (v i) (hv i))

private theorem negativeWave_periodic (x : Lattice) :
    MomentumPeriodic (fun p => latticeWave (-p) x) := by
  intro i p
  simp only [latticeWave, Pi.neg_apply]
  have hexponent :
      I * (∑ j, -Function.update p i (p i + (2 * Real.pi : ℝ)) j * (x j : ℂ)) =
        I * (∑ j, -p j * (x j : ℂ)) + ((-x i : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [i.sum_univ_succAbove, i.sum_univ_succAbove]
    simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
    push_cast
    ring
  rw [hexponent, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem ContourShift.proof : ContourShift.Stmt := by
  intro a B ha _ f hf x v hv
  let F := fun p => f p * latticeWave (-p) x
  have hw : Differentiable ℂ (fun p : Fin 2 → ℂ => latticeWave (-p) x) := by
    unfold latticeWave
    fun_prop
  have hF : DifferentiableOn ℂ F (momentumStrip a) := hf.2.1.mul hw.differentiableOn
  have hp : MomentumPeriodic F := fun i p => by
    dsimp only [F]
    rw [hf.1 i p]
    exact congrArg (f p * ·) (negativeWave_periodic x i p)
  refine ⟨integrable_shifted hF hv, ?_⟩
  change planeCoeff (fun q => f (fun i => (q i : ℂ))) x =
    ∫ u in unitMomentumCube, F (shiftedMomentum v u)
  rw [← shift_all_coordinates (J := fun w => ∫ u in unitMomentumCube,
    F (shiftedMomentum w u)) ha hv (fun i w hw t ht =>
      periodic_coordinate_shift ha hF hp i hw ht)]
  apply integral_congr_ae
  filter_upwards with u
  have hz : shiftedMomentum 0 u = fun i => ((2 * Real.pi * u i : ℝ) : ℂ) := by
    funext i
    simp [shiftedMomentum]
  simp only [F, hz]
  rfl

private theorem norm_negativeShiftedWave (u v : Fin 2 → ℝ) (x : Lattice) :
    ‖latticeWave (-shiftedMomentum v u) x‖ = Real.exp (∑ i, v i * (x i : ℝ)) := by
  rw [latticeWave, norm_exp, mul_re]
  simp only [I_re, I_im, zero_mul, one_mul, zero_sub, im_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [shiftedMomentum, Pi.neg_apply, mul_im, add_im]

private theorem stripCoefficientBound {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {f : (Fin 2 → ℂ) → ℂ} (hf : StripSymbol a B f) (x : Lattice)
    {t : ℝ} (ht : 0 ≤ t) (hta : t < a) :
    ‖planeCoeff (fun q => f (fun i => (q i : ℂ))) x‖ ≤
      B * Real.exp (-t * ∑ i, |(x i : ℝ)|) := by
  let v (i : Fin 2) := if 0 ≤ x i then -t else t
  have hv (i : Fin 2) : |v i| < a := by
    by_cases hi : 0 ≤ x i <;> simp [v, hi, abs_of_nonneg ht, hta]
  have hs : (∑ i, v i * (x i : ℝ)) = -t * ∑ i, |(x i : ℝ)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ x i
    · have hr : 0 ≤ (x i : ℝ) := by exact_mod_cast hi
      simp [v, hi, abs_of_nonneg hr]
    · have hr : (x i : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hi
      simp [v, hi, abs_of_nonpos hr]
  have hvol : (volume : Measure (Fin 2 → ℝ)) unitMomentumCube = 1 := by
    norm_num [unitMomentumCube, Real.volume_Icc_pi]
  rw [(ContourShift.proof a B ha hB f hf x v hv).2]
  change ‖∫ u in unitMomentumCube, f (shiftedMomentum v u) *
    latticeWave (-shiftedMomentum v u) x‖ ≤ _
  refine (norm_setIntegral_le_of_norm_le_const (C := B * Real.exp (-t * ∑ i, |(x i : ℝ)|))
    (by rw [hvol]; exact ENNReal.one_lt_top) (fun u _ => ?_)).trans_eq ?_
  · change ‖f (shiftedMomentum v u) * latticeWave (-shiftedMomentum v u) x‖ ≤ _
    rw [norm_mul, norm_negativeShiftedWave, hs]
    exact mul_le_mul_of_nonneg_right (hf.2.2 _ (shiftedMomentum_mem hv u)) (Real.exp_pos _).le
  · simp [Measure.real, hvol]

private theorem summable_latticeExponential {c : ℝ} (hc : c < 0) :
    Summable (fun x : Lattice => Real.exp (c * ∑ i, |(x i : ℝ)|)) := by
  let g := fun n : ℤ => Real.exp (c * |(n : ℝ)|)
  have hn : Summable (fun n : ℕ => Real.exp c ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hc)
  have hg : Summable g := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [g, ← Real.exp_nat_mul, mul_comm c] using hn
  have hp := hg.mul_of_nonneg hg (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hprod := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => g p.1 * g p.2)).mpr hp
  simpa [Function.comp_def, g, finTwoArrowEquiv, Fin.sum_univ_two, mul_add, Real.exp_add]
    using hprod

theorem StripCoefficientDecay.proof : StripCoefficientDecay.Stmt := by
  intro a b hb hab
  let t := (a + b) / 2
  have hbt : b < t := by dsimp [t]; linarith
  have hta : t < a := by dsimp [t]; linarith
  let d (x : Lattice) := Real.exp ((b - t) * ∑ i, |(x i : ℝ)|)
  have hd : Summable d := summable_latticeExponential (sub_neg.mpr hbt)
  have hpos (x : Lattice) : 0 < d x := Real.exp_pos _
  refine ⟨∑' x, d x, hd.tsum_pos (fun x => (hpos x).le) 0 (hpos 0), ?_⟩
  intro B hB f hf K size
  have hK (x : Lattice) (r : ℝ) (hr : 0 ≤ r) (hra : r < a) :
      ‖K x‖ ≤ B * Real.exp (-r * size x) :=
    stripCoefficientBound (hb.trans_lt hab) hB hf x hr hra
  have hdom (x : Lattice) : Real.exp (b * size x) * ‖K x‖ ≤ d x * B := by
    calc
      _ ≤ Real.exp (b * size x) * (B * Real.exp (-t * size x)) :=
        mul_le_mul_of_nonneg_left (hK x t (hb.trans hbt.le) hta) (Real.exp_pos _).le
      _ = d x * B := by
        change _ = Real.exp ((b - t) * size x) * B
        rw [mul_left_comm, ← Real.exp_add, mul_comm B]
        congr 2
        ring
  have hsum := (hd.mul_right B).of_nonneg_of_le (fun x => by positivity) hdom
  refine ⟨hK, hsum, (hsum.tsum_le_tsum hdom (hd.mul_right B)).trans_eq ?_⟩
  rw [tsum_mul_right]

private theorem slice_mem_strip {a a' ρ : ℝ} {p v : Fin 2 → ℂ}
    (hp : p ∈ momentumStrip a') (hρ : ρ * ‖v‖ ≤ a - a') :
    MapsTo (fun z : ℂ => p + z • v) (Metric.closedBall 0 ρ) (momentumStrip a) := by
  intro z hz i
  have hpi := hp i
  have hzi : |((z • v) i).im| ≤ ‖z‖ * ‖v‖ := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (abs_im_le_norm _).trans (by rw [norm_mul]; gcongr; exact norm_le_pi_norm v i)
  have hwidth : ‖z‖ * ‖v‖ ≤ a - a' :=
    (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)).trans hρ
  change |((p + z • v) i).im| < a
  rw [Pi.add_apply, add_im]
  exact (abs_add_le _ _).trans_lt (by linarith)

private theorem slice_cauchy {a a' B : ℝ} (ha : a' < a)
    {f : (Fin 2 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (momentumStrip a))
    (hfB : ∀ p ∈ momentumStrip a, ‖f p‖ ≤ B) {p : Fin 2 → ℂ}
    (hp : p ∈ momentumStrip a') (v : Fin 2 → ℂ) :
    ∀ j : ℕ, ‖iteratedDeriv j (fun z : ℂ => f (p + z • v)) 0‖ ≤
      j.factorial * B * (‖v‖ / (a - a')) ^ j := by
  have hd : 0 < a - a' := sub_pos.mpr ha
  let slice := fun z : ℂ => f (p + z • v)
  have hdisc (ρ : ℝ) (hρ : 0 < ρ) (hw : ρ * ‖v‖ ≤ a - a') (j : ℕ) :
      ‖iteratedDeriv j slice 0‖ ≤ j.factorial * B / ρ ^ j := by
    have hmap := slice_mem_strip hp hw
    have hdiff : DifferentiableOn ℂ slice (Metric.closedBall 0 ρ) :=
      hf.comp (by fun_prop) hmap
    exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ
      (hdiff.diffContOnCl_ball subset_rfl) fun z hz =>
        hfB _ (hmap (Metric.sphere_subset_closedBall hz))
  intro j
  by_cases hzero : ‖v‖ = 0
  · rcases j with _ | j
    · simpa [slice] using hdisc 1 one_pos (by simpa [hzero] using hd.le) 0
    · have hv : v = 0 := norm_eq_zero.mp hzero
      have hslice : slice = fun _ => f p := by ext z; simp [slice, hv]
      change ‖iteratedDeriv (j + 1) slice 0‖ ≤ _
      rw [hslice, iteratedDeriv_const]
      simp [hv]
  · have hv : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have h := hdisc ((a - a') / ‖v‖) (by positivity) (by rw [div_mul_cancel₀ _ hzero]) j
    refine h.trans (le_of_eq ?_)
    rw [div_pow, div_pow]
    field_simp

private theorem geometric_taylor_tail {B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1 / 2) {c : ℕ → ℂ} {z : ℂ} (hs : HasSum c z)
    (hc : ∀ j, ‖c j‖ ≤ B * θ ^ j) (k : ℕ) :
    ‖z - ∑ j ∈ Finset.range k, c j‖ ≤ 2 * B * θ ^ k := by
  have hgeo : HasSum (fun j : ℕ => B * θ ^ (j + k)) (B * θ ^ k * (1 - θ)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one hθ (by linarith)).mul_left (B * θ ^ k)
    simpa only [pow_add, mul_assoc, mul_comm (θ ^ k)] using h
  have htail := (hasSum_nat_add_iff' (f := c) k).mpr hs
  rw [← htail.tsum_eq]
  refine (tsum_of_norm_bounded hgeo fun j => hc (j + k)).trans ?_
  have hinv : (1 - θ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    B * θ ^ k * (1 - θ)⁻¹ ≤ B * θ ^ k * 2 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * B * θ ^ k := by ring

theorem StripCauchy.proof : StripCauchy.Stmt := by
  intro a a' B ha hB f hf hbound p hp v slice
  have hder := slice_cauchy ha hf hbound hp v
  refine ⟨hder, fun hv k => ?_⟩
  let θ := ‖v‖ / (a - a')
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 / 2 := by
    dsimp [θ]
    exact (div_le_iff₀ (sub_pos.mpr ha)).mpr (by linarith)
  have hmap := slice_mem_strip hp (show 2 * ‖v‖ ≤ a - a' by linarith)
  have hdiff : DifferentiableOn ℂ slice (Metric.ball 0 2) :=
    hf.comp (by fun_prop) (hmap.mono_left Metric.ball_subset_closedBall)
  have hsum : HasSum (fun j : ℕ => (j.factorial : ℂ)⁻¹ * iteratedDeriv j slice 0)
      (f (p + v)) := by
    simpa [slice] using Complex.hasSum_taylorSeries_on_ball hdiff (z := 1) (by simp)
  refine geometric_taylor_tail hB hθ hθ' hsum (fun j => ?_) k
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  simpa [slice, θ, mul_assoc] using hder j

end SigmaModel.Bg

