module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Shifting Fourier contours

Cauchy's theorem on one-coordinate rectangles gives the contour identities used in
paper lines 660–663 and 777–779.
-/

open MeasureTheory Set Complex Filter
open scoped Interval Topology ENNReal

namespace Phi44.Proofs

private theorem abs_le_of_mem_vertical {r t y : ℝ} (ht : |t| ≤ r) (hy : y ∈ [[0, t]]) :
    |y| ≤ r := by
  have hr := (abs_nonneg t).trans ht
  exact abs_le.mpr
    ⟨(le_min (by linarith) (abs_le.mp ht).1).trans hy.1,
      hy.2.trans (max_le hr (abs_le.mp ht).2)⟩

private theorem rectangle_identity {r t : ℝ} (ht : |t| ≤ r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | |z.im| ≤ r}) (a b : ℝ) :
    (∫ x : ℝ in a..b, F x) - (∫ x : ℝ in a..b, F (x + t * I)) =
      I • (∫ y : ℝ in 0..t, F (a + y * I)) -
      I • (∫ y : ℝ in 0..t, F (b + y * I)) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, 0⟩ ⟨b, t⟩
    (hF.mono fun _ hz => abs_le_of_mem_vertical ht hz.2)
  change (∫ x : ℝ in a..b, F ((x : ℂ) + (0 : ℝ) * I)) -
    (∫ x : ℝ in a..b, F (x + t * I)) +
    I • (∫ y : ℝ in 0..t, F (b + y * I)) -
    I • (∫ y : ℝ in 0..t, F (a + y * I)) = 0 at h
  simp only [ofReal_zero, zero_mul, add_zero] at h
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)

private theorem shifted_mem_strip {r : ℝ} (hr : 0 < r) (x v : Fin 4 → ℝ)
    (hv : ∀ k, |v k| ≤ r) : shiftedMomentum x v ∈ complexStrip (2 * r) := by
  intro k
  have hk := hv k
  simp only [shiftedMomentum, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, zero_mul,
    add_zero, zero_add]
  linarith

private theorem shifted_zero (x : Fin 4 → ℝ) :
    shiftedMomentum x 0 = fun k => (x k : ℂ) := by
  funext k
  simp [shiftedMomentum]

private theorem continuousOn_shift {r : ℝ} (hr : 0 < r) {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexStrip (2 * r))) {v : Fin 4 → ℝ}
    (hv : ∀ k, |v k| ≤ r) : Continuous (fun x => F (shiftedMomentum x v)) :=
  hF.continuousOn.comp_continuous (by unfold shiftedMomentum; fun_prop)
    (fun x => shifted_mem_strip hr x v hv)

private theorem slice_diff {r : ℝ} (hr : 0 < r) {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexStrip (2 * r))) (i : Fin 4)
    (x : Fin 3 → ℝ) {v : Fin 4 → ℝ} (hv : ∀ k, |v k| ≤ r) :
    DifferentiableOn ℂ (fun w => F (i.insertNth w
      (fun j => shiftedMomentum (i.insertNth 0 x) v (i.succAbove j)))) {w | |w.im| ≤ r} := by
  refine hF.comp (differentiable_pi.mpr fun k => ?_).differentiableOn ?_
  · rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      fun_prop
    · simp only [Fin.insertNth_apply_succAbove]
      exact differentiable_const _
  · intro w hw k
    rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      exact lt_of_le_of_lt hw (by linarith)
    · simpa only [Fin.insertNth_apply_succAbove] using
        shifted_mem_strip hr (i.insertNth 0 x) v hv (i.succAbove j)

private theorem shifted_insert (i : Fin 4) (x : Fin 3 → ℝ) (s t : ℝ)
    (v : Fin 4 → ℝ) :
    shiftedMomentum (i.insertNth s x) (Function.update v i t) =
      i.insertNth ((s : ℂ) + t * I)
        (fun j => shiftedMomentum (i.insertNth 0 x) v (i.succAbove j)) := by
  funext k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
  · simp [shiftedMomentum]
  · simp [shiftedMomentum, Fin.succAbove_ne]

private theorem update_bounded {r : ℝ} {v : Fin 4 → ℝ} (hv : ∀ k, |v k| ≤ r)
    (i : Fin 4) {t : ℝ} (ht : |t| ≤ r) : ∀ k, |Function.update v i t k| ≤ r := by
  intro k
  by_cases hk : k = i
  · simpa [hk] using ht
  · simpa [Function.update_of_ne hk] using hv k

private theorem integral_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [SigmaFinite μ] (i : Fin 4) {f : (Fin 4 → ℝ) → E}
    (hf : Integrable f (Measure.pi fun _ => μ)) :
    (∫ q, f q ∂(Measure.pi fun _ => μ)) =
      ∫ x, (∫ s, f (i.insertNth s x) ∂μ) ∂(Measure.pi fun _ : Fin 3 => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) i).symm e
  have hfi := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  exact (he.integral_comp' f).symm.trans (integral_prod_symm _ hfi)

private theorem all_coordinates {r : ℝ} {J : (Fin 4 → ℝ) → ℂ} {v : Fin 4 → ℝ}
    (hr : 0 ≤ r) (hv : ∀ k, |v k| ≤ r)
    (hstep : ∀ (i : Fin 4) (w : Fin 4 → ℝ) (t : ℝ), (∀ k, |w k| ≤ r) → |t| ≤ r →
      J (Function.update w i 0) = J (Function.update w i t)) : J 0 = J v := by
  classical
  have h (S : Finset (Fin 4)) : J 0 = J (fun k => if k ∈ S then v k else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      show J 0 = J (fun k => if k ∈ (∅ : Finset (Fin 4)) then v k else 0)
      simp only [Finset.notMem_empty, ite_false]
      rfl
    | insert i S hi ih =>
      let w : Fin 4 → ℝ := fun k => if k ∈ S then v k else 0
      have hw : ∀ k, |w k| ≤ r := by
        intro k
        by_cases hk : k ∈ S
        · simpa [w, hk] using hv k
        · simpa [w, hk] using hr
      have hz : Function.update w i 0 = w := by simp [w, hi]
      have ht : Function.update w i (v i) = (fun k => if k ∈ insert i S then v k else 0) := by
        funext k
        by_cases hk : k = i
        · simp [hk]
        · simp [w, Finset.mem_insert, hk]
      exact ih.trans (by simpa only [hz, ht] using hstep i w (v i) hw (hv i))
  simpa using h Finset.univ

private theorem phase_norm (x v u : Fin 4 → ℝ) :
    ‖exp ((∑ k, shiftedMomentum x v k * (u k : ℂ)) * I)‖ =
      Real.exp (-(∑ k, v k * u k)) := by
  rw [Complex.norm_exp, Finset.sum_mul, Complex.re_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [shiftedMomentum, mul_re, mul_im]

private theorem sign_shift {r : ℝ} (hr : 0 ≤ r) (u : Fin 4 → ℝ) :
    let v := fun k => if 0 ≤ u k then r else -r
    (∀ k, |v k| ≤ r) ∧ (∑ k, v k * u k) = r * ∑ k, |u k| := by
  dsimp
  constructor
  · intro k
    by_cases hk : 0 ≤ u k <;> simp [hk, abs_of_nonneg hr]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 0 ≤ u k
    · simp [hk, abs_of_nonneg]
    · simp [hk, abs_of_nonpos (le_of_not_ge hk), neg_mul, mul_neg]

private theorem phase_differentiable (u : Fin 4 → ℂ) :
    Differentiable ℂ (fun q : Fin 4 → ℂ => exp ((∑ k, q k * u k) * I)) := by
  fun_prop

private theorem phase_periodic (z : Site) (q : Fin 4 → ℂ) (i : Fin 4) :
    exp ((∑ k, Function.update q i (q i + 2 * Real.pi) k * (z k : ℂ)) * I) =
      exp ((∑ k, q k * (z k : ℂ)) * I) := by
  have he : (∑ k, Function.update q i (q i + 2 * Real.pi) k * (z k : ℂ)) * I =
      (∑ k, q k * (z k : ℂ)) * I + (z i : ℂ) * (2 * Real.pi * I) := by
    rw [i.sum_univ_succAbove (fun k => Function.update q i (q i + 2 * Real.pi) k * (z k : ℂ)),
      i.sum_univ_succAbove (fun k => q k * (z k : ℂ))]
    simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
    ring
  rw [he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem brillouin_measure :
    (volume : Measure (Fin 4 → ℝ)).restrict brillouinZone =
      Measure.pi (fun _ => volume.restrict (Icc (-Real.pi) Real.pi)) := by
  rw [volume_pi, ← Measure.restrict_pi_pi]
  congr 1
  ext x
  simp [brillouinZone, Pi.le_def]

private theorem periodic_integral {r : ℝ} (hr : 0 < r) {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexStrip (2 * r)))
    (hp : ∀ q ∈ complexStrip (2 * r), ∀ i, F (Function.update q i (q i + 2 * Real.pi)) = F q)
    {v : Fin 4 → ℝ} (hv : ∀ k, |v k| ≤ r) :
    (∫ x in brillouinZone, F (shiftedMomentum x 0)) =
      ∫ x in brillouinZone, F (shiftedMomentum x v) := by
  rw [brillouin_measure]
  refine all_coordinates (J := fun v => ∫ x, F (shiftedMomentum x v)
    ∂(Measure.pi fun _ : Fin 4 => volume.restrict (Icc (-Real.pi) Real.pi))) hr.le hv ?_
  intro i w t hw ht
  have hint (s : ℝ) (hs : |s| ≤ r) :
      Integrable (fun x => F (shiftedMomentum x (Function.update w i s)))
        (Measure.pi (fun _ : Fin 4 => volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rw [← brillouin_measure]
    exact (continuousOn_shift hr hF (update_bounded hw i hs)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [integral_coordinate i (hint 0 (by simpa using hr.le)), integral_coordinate i (hint t ht)]
  apply integral_congr_ae
  filter_upwards with x
  let f : ℂ → ℂ := fun a => F (i.insertNth a
    (fun j => shiftedMomentum (i.insertNth 0 x) w (i.succAbove j)))
  have hrect := rectangle_identity ht (slice_diff hr hF i x hw) (-Real.pi) Real.pi
  change _ - _ = (I • ∫ y : ℝ in 0..t, f (((-Real.pi : ℝ) : ℂ) + y * I)) -
    (I • ∫ y : ℝ in 0..t, f ((Real.pi : ℂ) + y * I)) at hrect
  have hside : (∫ y : ℝ in 0..t, f ((Real.pi : ℂ) + y * I)) =
      ∫ y : ℝ in 0..t, f (((-Real.pi : ℝ) : ℂ) + y * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' := abs_le_of_mem_vertical ht hy
    let q := shiftedMomentum (i.insertNth (-Real.pi) x) (Function.update w i y)
    have hq : q ∈ complexStrip (2 * r) :=
      shifted_mem_strip hr _ _ (update_bounded hw i hy')
    have hup : Function.update q i (q i + 2 * Real.pi) =
        i.insertNth ((Real.pi : ℂ) + y * I)
          (fun j => shiftedMomentum (i.insertNth 0 x) w (i.succAbove j)) := by
      dsimp only [q]
      rw [shifted_insert, Fin.insertNth_apply_same, Fin.update_insertNth]
      push_cast
      congr 1
      ring
    change F _ = F _
    rw [← hup, hp q hq i]
    exact congrArg F (shifted_insert i x (-Real.pi) y w)
  rw [hside, sub_self, sub_eq_zero] at hrect
  have hab : -Real.pi ≤ Real.pi := neg_le_self Real.pi_pos.le
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hrect
  simpa only [shifted_insert, ofReal_zero, zero_mul, add_zero, f] using hrect

private theorem normalized_bound {μ : Measure (Fin 4 → ℝ)} {f : (Fin 4 → ℝ) → ℂ}
    {M : (Fin 4 → ℝ) → ℝ} (hM : Integrable M μ) {c : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ c * M x) :
    ‖(((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) * ∫ x, f x ∂μ‖ ≤
      c * ((2 * Real.pi)⁻¹ ^ 4 * ∫ x, M x ∂μ) := by
  let A : ℝ := (2 * Real.pi)⁻¹ ^ 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  change ‖(A : ℂ) * ∫ x, f x ∂μ‖ ≤ c * (A * ∫ x, M x ∂μ)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA, mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ hA
  calc
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, c * M x ∂μ :=
      norm_integral_le_of_norm_le (hM.const_mul c) (Eventually.of_forall hb)
    _ = c * ∫ x, M x ∂μ := integral_const_mul _ _

/-- The periodic contour identity and exponential bound of e.contour (paper lines 660–663). -/
public theorem contourShiftPeriodic : Phi44.ContourShift.periodic.Stmt := by
  intro r h hr hh hp
  have hshift (z : Site) (v : Fin 4 → ℝ) (hv : ∀ k, |v k| ≤ r) :
      let F := fun q : Fin 4 → ℂ => h q * exp ((∑ k, q k * (z k : ℂ)) * I)
      IntegrableOn (fun q => F (shiftedMomentum q v)) brillouinZone ∧
        fourierCoeff4 (fun q => h fun k => (q k : ℂ)) z =
          ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ q in brillouinZone, F (shiftedMomentum q v) := by
    intro F
    have hF : DifferentiableOn ℂ F (complexStrip (2 * r)) :=
      hh.mul (phase_differentiable _).differentiableOn
    have hFp q (hq : q ∈ complexStrip (2 * r)) i :
        F (Function.update q i (q i + 2 * Real.pi)) = F q := by
      simp only [F, hp q hq i, phase_periodic]
    refine ⟨(continuousOn_shift hr hF hv).continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
    rw [← periodic_integral hr hF hFp hv]
    simp only [fourierCoeff4, F, shifted_zero, momentumDot, ofReal_sum, ofReal_mul, ofReal_intCast]
  refine ⟨hshift, ?_⟩
  intro B hB z
  let u : Fin 4 → ℝ := fun k => (z k : ℝ)
  let v : Fin 4 → ℝ := fun k => if 0 ≤ u k then r else -r
  obtain ⟨hv, hsum⟩ := sign_shift hr.le u
  rw [(hshift z v hv).2]
  have hM : IntegrableOn (fun q => ‖h (shiftedMomentum q v)‖) brillouinZone :=
    (continuousOn_shift hr hh hv).norm.continuousOn.integrableOn_compact isCompact_Icc
  refine (normalized_bound hM (fun q => ?_)).trans
    (mul_le_mul_of_nonneg_left (hB v hv) (Real.exp_pos _).le)
  simp only [norm_mul, ← ofReal_intCast, phase_norm]
  change ‖h (shiftedMomentum q v)‖ * Real.exp (-(∑ k, v k * u k)) ≤ _
  rw [show (∑ k, v k * u k) = r * l1Site z from hsum]
  exact le_of_eq (mul_comm _ _)

private theorem exists_small_on_infinite_set {D : ℝ → ℝ} (hD : Integrable D) {S : Set ℝ}
    (hS : MeasurableSet S) (hvol : volume S = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, D x < ε := by
  by_contra! h
  have hc : IntegrableOn (fun _ : ℝ => ε) S :=
    hD.integrableOn.mono' aestronglyMeasurable_const
      ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hx => by
        simpa only [Real.norm_of_nonneg hε.le] using h x hx))
  simp [integrableOn_const_iff, hvol, hε.ne'] at hc

/-- On each integrable slice, choose endpoints independently in the two tails. -/
private theorem real_line_identity {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | |z.im| ≤ r}) {D : ℝ → ℝ} (hD : Integrable D)
    (hbound : ∀ x y : ℝ, |y| ≤ r → ‖F (x + y * I)‖ ≤ D x) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F (x + t * I) := by
  have hint (y : ℝ) (hy : |y| ≤ r) : Integrable (fun x : ℝ => F (x + y * I)) := by
    refine hD.mono' (hF.continuousOn.comp_continuous (by fun_prop) ?_).aestronglyMeasurable
      (Eventually.of_forall fun x => hbound x y hy)
    intro x
    simpa [mul_im] using hy
  have hi0 : Integrable (fun x : ℝ => F x) := by
    simpa only [ofReal_zero, zero_mul, add_zero] using hint 0 (by simpa using hr)
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose a ha hDa using fun n : ℕ =>
    exists_small_on_infinite_set hD (measurableSet_Iio (a := -(n : ℝ))) Real.volume_Iio (hε n)
  choose b hb hDb using fun n : ℕ =>
    exists_small_on_infinite_set hD (measurableSet_Ioi (a := (n : ℝ))) Real.volume_Ioi (hε n)
  have han : Tendsto a atTop atBot := by
    apply tendsto_atBot_mono (fun n => le_of_lt (ha n))
    exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hbn : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun n => le_of_lt (hb n)) tendsto_natCast_atTop_atTop
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (b := (1 : ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hV (p : ℕ → ℝ) (hp : ∀ n, D (p n) < ε n) :
      Tendsto (fun n => ∫ y : ℝ in 0..t, F (p n + y * I)) atTop (𝓝 0) := by
    have hn (n : ℕ) : ‖∫ y : ℝ in 0..t, F (p n + y * I)‖ ≤ ε n * |t| := by
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (fun y hy => (hbound (p n) y (abs_le_of_mem_vertical ht (uIoc_subset_uIcc hy))).trans
          (hp n).le)
    exact squeeze_zero_norm hn (by simpa only [zero_mul] using hεlim.mul_const |t|)
  have hleft := (intervalIntegral_tendsto_integral hi0 han hbn).sub
    (intervalIntegral_tendsto_integral (hint t ht) han hbn)
  have hright := ((hV a hDa).const_smul I).sub ((hV b hDb).const_smul I)
  rw [smul_zero, sub_self] at hright
  exact sub_eq_zero.mp (tendsto_nhds_unique hleft
    (hright.congr fun n => (rectangle_identity ht hF (a n) (b n)).symm))

private theorem euclidean_integral {r : ℝ} (hr : 0 < r) {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexStrip (2 * r))) {D : (Fin 4 → ℝ) → ℝ} (hD : Integrable D)
    (hbound : ∀ x v : Fin 4 → ℝ, (∀ k, |v k| ≤ r) → ‖F (shiftedMomentum x v)‖ ≤ D x)
    {v : Fin 4 → ℝ} (hv : ∀ k, |v k| ≤ r) :
    (∫ x, F (shiftedMomentum x 0)) = ∫ x, F (shiftedMomentum x v) := by
  refine all_coordinates (J := fun v => ∫ x, F (shiftedMomentum x v)) hr.le hv ?_
  intro i w t hw ht
  simp only [volume_pi]
  have hint (s : ℝ) (hs : |s| ≤ r) :
      Integrable (fun x => F (shiftedMomentum x (Function.update w i s)))
        (Measure.pi (fun _ : Fin 4 => volume)) := by
    rw [← volume_pi]
    have hws := update_bounded hw i hs
    exact hD.mono' (continuousOn_shift hr hF hws).aestronglyMeasurable
      (Eventually.of_forall fun x => hbound x _ hws)
  rw [integral_coordinate i (hint 0 (by simpa using hr.le)), integral_coordinate i (hint t ht)]
  apply integral_congr_ae
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm e
  have hDp := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hD
  change Integrable (fun p : ℝ × (Fin 3 → ℝ) => D (i.insertNth p.1 p.2))
    ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => volume)) at hDp
  filter_upwards [hDp.prod_left_ae] with x hx
  have h := real_line_identity hr.le ht (slice_diff hr hF i x hw) hx (fun s y hy => by
    rw [← shifted_insert]
    exact hbound _ _ (update_bounded hw i hy))
  simpa only [shifted_insert, ofReal_zero, zero_mul, add_zero] using h

/-- The Euclidean contour identity used at paper lines 777–779, with its exponential bound. -/
public theorem contourShiftEuclidean : Phi44.ContourShift.euclidean.Stmt := by
  intro r g G hr hg hG hbound
  have hGpos q : 0 ≤ G q :=
    (norm_nonneg _).trans (hbound q 0 fun k => by simpa using hr.le)
  have hshift (u v : Fin 4 → ℝ) (hv : ∀ k, |v k| ≤ r) :
      let F := fun q : Fin 4 → ℂ => g q * exp ((∑ k, q k * (u k : ℂ)) * I)
      Integrable (fun q => F (shiftedMomentum q v)) ∧
        fourierIntegral4 (fun q => g fun k => (q k : ℂ)) u =
          ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ q, F (shiftedMomentum q v) := by
    intro F
    have hF : DifferentiableOn ℂ F (complexStrip (2 * r)) :=
      hg.mul (phase_differentiable _).differentiableOn
    let C := Real.exp (r * ∑ k, |u k|)
    have hCG : Integrable (fun q => C * G q) := hG.const_mul C
    have hFG (x w : Fin 4 → ℝ) (hw : ∀ k, |w k| ≤ r) : ‖F (shiftedMomentum x w)‖ ≤ C * G x := by
      have hsum : -(∑ k, w k * u k) ≤ r * ∑ k, |u k| := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => (neg_le_abs _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _))
      simp only [F, norm_mul, phase_norm, C]
      exact (mul_le_mul (hbound x w hw) (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le
        (hGpos x)).trans_eq (mul_comm _ _)
    refine ⟨hCG.mono' (continuousOn_shift hr hF hv).aestronglyMeasurable
      (Eventually.of_forall fun q => hFG q v hv), ?_⟩
    rw [← euclidean_integral hr hF hCG hFG hv]
    simp only [fourierIntegral4, F, shifted_zero, ofReal_sum, ofReal_mul]
  refine ⟨hshift, ?_⟩
  intro u
  let v : Fin 4 → ℝ := fun k => if 0 ≤ u k then r else -r
  obtain ⟨hv, hsum⟩ := sign_shift hr.le u
  rw [(hshift u v hv).2]
  apply normalized_bound hG
  intro q
  simp only [norm_mul, phase_norm]
  rw [hsum, mul_comm]
  exact mul_le_mul_of_nonneg_left (hbound q v hv) (Real.exp_pos _).le

end Phi44.Proofs
