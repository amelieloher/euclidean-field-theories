module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Heat time estimates

`SpectrumEnergyIntegral` follows from dissipation at L7451 and L7468.
`SpectrumCorrelationDerivative` is the split-time pairing at L7775–L7778,
using the form at L217–L224.
`SpectrumDuhamel` supplies the inhomogeneous heat identity for L7458–L7463
and L7768–L7774.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Interval NNReal ComplexOrder

namespace SigmaModel.Bg

open Spectrum

namespace HeatTime

private theorem heatSymbol_bound (t : ℝ) (r : ℝ≥0) : ‖heatSymbol t r‖ ≤ 1 := by
  rw [heatSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) r.coe_nonneg)

private theorem heatSymbol_isSymbol (t : ℝ) : IsSymbol (heatSymbol t) := by
  refine ⟨?_, 1, heatSymbol_bound t⟩
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))).measurable

private theorem mul_exp_neg_le_inv {a : ℝ} (ha : 0 < a) (r : ℝ) :
    r * Real.exp (-a * r) ≤ a⁻¹ := by
  rw [← one_div, le_div_iff₀ ha, neg_mul, Real.exp_neg]
  calc
    r * (Real.exp (a * r))⁻¹ * a = (a * r) / Real.exp (a * r) := by ring
    _ ≤ 1 := (div_le_one (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp (a * r)])

private theorem sq_mul_exp_neg_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r ^ 2 * Real.exp (-a * r) ≤ ((a / 2)⁻¹) ^ 2 := by
  calc
    r ^ 2 * Real.exp (-a * r) = (r * Real.exp (-(a / 2) * r)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      congr 2
      ring
    _ ≤ ((a / 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_exp_neg_le_inv (by positivity) r) 2

private noncomputable def generatorSymbol (t : ℝ) (r : ℝ≥0) : ℂ :=
  (r : ℂ) * heatSymbol t r

private theorem generatorSymbol_eq {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    generatorSymbol t r = ((r : ℝ) * Real.exp (-t * r) : ℝ) := by
  simp [generatorSymbol, heatSymbol, max_eq_left ht]

private theorem generatorSymbol_isSymbol {t : ℝ} (ht : 0 < t) :
    IsSymbol (generatorSymbol t) := by
  refine ⟨?_, t⁻¹, ?_⟩
  · exact (Complex.continuous_ofReal.comp continuous_subtype_val).measurable.mul
      (heatSymbol_isSymbol t).1
  · intro r
    rw [generatorSymbol_eq ht.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_exp_neg_le_inv ht r

private theorem hasDerivAt_exp_time (r t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s * r)) (-r * Real.exp (-t * r)) t := by
  simpa [id, neg_mul, mul_comm] using ((hasDerivAt_id t).neg.mul_const r).exp

private theorem exp_time_derivative_lipschitz {a r x y : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hx : a ≤ x) (hy : a ≤ y) :
    |(-r * Real.exp (-y * r)) - (-r * Real.exp (-x * r))| ≤ ((a / 2)⁻¹) ^ 2 * |y - x| := by
  have hd (z : ℝ) : HasDerivAt (fun s : ℝ => -r * Real.exp (-s * r))
      (r ^ 2 * Real.exp (-z * r)) z := by
    convert (hasDerivAt_exp_time r z).const_mul (-r) using 1
    ring
  simp only [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Ici a)
    (fun z _ => (hd z).differentiableAt) (fun z hz => ?_) (convex_Ici a) hx hy
  rw [(hd z).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ r ^ 2 * Real.exp (-a * r) := by
      gcongr
      exact hz
    _ ≤ _ := sq_mul_exp_neg_le ha hr

private theorem exp_time_slope_eq {s t : ℝ} (hst : s ≠ t) (r : ℝ) :
    ∃ c ∈ uIcc s t, slope (fun x : ℝ => Real.exp (-x * r)) t s =
      -r * Real.exp (-c * r) := by
  have ordered {a b : ℝ} (hab : a < b) :
      ∃ c ∈ Icc a b, slope (fun x : ℝ => Real.exp (-x * r)) a b =
        -r * Real.exp (-c * r) := by
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope
      (fun x : ℝ => Real.exp (-x * r)) (fun x : ℝ => -r * Real.exp (-x * r))
      hab (by fun_prop) (fun x _ => hasDerivAt_exp_time r x)
    exact ⟨c, Ioo_subset_Icc_self hc, by simpa [slope_fun_def_field] using heq.symm⟩
  rcases lt_or_gt_of_ne hst with h | h
  · obtain ⟨c, hc, heq⟩ := ordered h
    exact ⟨c, by simpa [uIcc_of_le h.le] using hc, (slope_comm _ _ _).trans heq⟩
  · obtain ⟨c, hc, heq⟩ := ordered h
    exact ⟨c, by rwa [uIcc_comm, uIcc_of_le h.le], heq⟩

private theorem exp_time_slope_bound {a s t r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hs : a ≤ s) (ht : a ≤ t) (hst : s ≠ t) :
    |slope (fun x : ℝ => Real.exp (-x * r)) t s + r * Real.exp (-t * r)| ≤
      ((a / 2)⁻¹) ^ 2 * |s - t| := by
  obtain ⟨c, hc, heq⟩ := exp_time_slope_eq hst r
  have hca : a ≤ c := (le_min hs ht).trans hc.1
  have hdist : |c - t| ≤ |s - t| := by
    rcases le_total s t with h | h
    · rw [uIcc_of_le h] at hc
      rw [abs_of_nonpos (sub_nonpos.mpr hc.2), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hc.1]
    · rw [uIcc_comm, uIcc_of_le h] at hc
      rw [abs_of_nonneg (sub_nonneg.mpr hc.1), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hc.2]
  rw [heq]
  calc
    _ = |(-r * Real.exp (-c * r)) - (-r * Real.exp (-t * r))| := by ring_nf
    _ ≤ _ := (exp_time_derivative_lipschitz ha hr ht hca).trans (by gcongr)

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private theorem symbol_add {m n : ℝ≥0 → ℂ} (hm : IsSymbol m) (hn : IsSymbol n) :
    IsSymbol (fun r => m r + n r) := by
  obtain ⟨Mm, hm'⟩ := hm.2
  obtain ⟨Mn, hn'⟩ := hn.2
  exact ⟨hm.1.add hn.1, Mm + Mn, fun r => (norm_add_le _ _).trans (add_le_add (hm' r) (hn' r))⟩

private theorem symbol_smul {m : ℝ≥0 → ℂ} (hm : IsSymbol m) (z : ℂ) :
    IsSymbol (fun r => z * m r) := by
  obtain ⟨M, hM⟩ := hm.2
  refine ⟨measurable_const.mul hm.1, ‖z‖ * M, fun r => ?_⟩
  rw [norm_mul]
  gcongr
  exact hM r

private theorem symbol_sub {m n : ℝ≥0 → ℂ} (hm : IsSymbol m) (hn : IsSymbol n) :
    IsSymbol (fun r => m r - n r) := by
  simpa [sub_eq_add_neg] using symbol_add hm (symbol_smul hn (-1))

private theorem calculus_sub (hP : IsCalculus P) {m n : ℝ≥0 → ℂ}
    (hm : IsSymbol m) (hn : IsSymbol n) :
    P (fun r => m r - n r) = P m - P n := by
  calc
    _ = P (fun r => m r + (-1 : ℂ) * n r) := by simp [sub_eq_add_neg]
    _ = _ := by rw [hP.add _ _ hm (symbol_smul hn (-1)), hP.smul _ _ hn]; simp [sub_eq_add_neg]

private noncomputable def slopeError (s t : ℝ) (r : ℝ≥0) : ℂ :=
  ((s - t)⁻¹ : ℝ) * (heatSymbol s r - heatSymbol t r) + generatorSymbol t r

private theorem slopeError_bound {a s t : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t)
    (hst : s ≠ t) (r : ℝ≥0) :
    ‖slopeError s t r‖ ≤ ((a / 2)⁻¹) ^ 2 * |s - t| := by
  rw [slopeError, heatSymbol, heatSymbol, generatorSymbol_eq (ha.le.trans ht),
    max_eq_left (ha.le.trans hs), max_eq_left (ha.le.trans ht),
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs]
  simpa only [slope_def_module, smul_eq_mul] using
    exp_time_slope_bound ha r.coe_nonneg hs ht hst

private theorem calculus_slopeError (hP : IsCalculus P) {s t : ℝ} (ht : 0 < t) :
    IsSymbol (slopeError s t) ∧
      P (slopeError s t) = slope (heat P) t s + P (generatorSymbol t) := by
  have hd := symbol_sub (heatSymbol_isSymbol s) (heatSymbol_isSymbol t)
  have hg := generatorSymbol_isSymbol ht
  refine ⟨symbol_add (symbol_smul hd _) hg, ?_⟩
  unfold slopeError
  rw [hP.add _ _ (symbol_smul hd _) hg, hP.smul _ _ hd,
    calculus_sub hP (heatSymbol_isSymbol s) (heatSymbol_isSymbol t), slope_def_module, heat]
  rfl

private theorem heat_hasDerivAt (hP : IsCalculus P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heat P) (-P (generatorSymbol t)) t := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ => ((t / 2 / 2)⁻¹) ^ 2 * |s - t|) (𝓝[≠] t) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => ((t / 2 / 2)⁻¹) ^ 2 * |s - t|) t := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show t / 2 < t by linarith)),
    self_mem_nhdsWithin] with s hs hst
  obtain ⟨hm, heq⟩ := calculus_slopeError hP (s := s) ht
  rw [sub_neg_eq_add, ← heq]
  exact hP.norm_le _ hm _ (by positivity)
    (slopeError_bound (by positivity) (le_of_lt hs) (by linarith) hst)

private theorem heat_apply_hasDerivAt (hP : IsCalculus P) {t : ℝ} (ht : 0 < t) (f : E) :
    HasDerivAt (fun s => heat P s f) (-(P (generatorSymbol t) f)) t := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.apply ℂ E f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (heat_hasDerivAt hP ht)

private theorem heat_strongly_continuous (hP : IsCalculus P) (f : E) :
    Continuous (fun t : ℝ => heat P t f) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_seq_tendsto.mpr fun s hs => ?_
  have h (r : ℝ≥0) : Continuous (fun b : ℝ => heatSymbol b r) := by
    unfold heatSymbol
    fun_prop
  exact hP.strong_limit (fun j => heatSymbol (s j)) (heatSymbol t) 1
    (fun j => heatSymbol_isSymbol _) (heatSymbol_isSymbol _)
    (fun j => heatSymbol_bound _) (fun r => (h r).continuousAt.tendsto.comp hs) f

private theorem heat_zero (hP : IsCalculus P) : heat P 0 = 1 := by
  have heq : heatSymbol 0 = fun _ => 1 := by ext r; simp [heatSymbol]
  simpa [heat, heq] using hP.one

private theorem heat_apply_norm_le (hP : IsCalculus P) (t : ℝ) (f : E) :
    ‖heat P t f‖ ≤ ‖f‖ := calc
  _ ≤ ‖heat P t‖ * ‖f‖ := (heat P t).le_opNorm f
  _ ≤ _ := by
    have hn := hP.norm_le _ (heatSymbol_isSymbol t) 1 zero_le_one (heatSymbol_bound t)
    simpa only [heat, one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg f)

private theorem heat_apply_continuousOn (hP : IsCalculus P) {S : Set ℝ}
    {a : ℝ → ℝ} {v : ℝ → E} (ha : ContinuousOn a S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s => heat P (a s) (v s)) S := by
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hv' := tendsto_iff_norm_sub_tendsto_zero.mp (hv x hx)
  have ho := (heat_strongly_continuous hP (v x)).continuousAt.tendsto.comp (ha x hx)
  have ho' := tendsto_iff_norm_sub_tendsto_zero.mp ho
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun s => ?_) (by simpa using hv'.add ho')
  calc
    _ = ‖heat P (a s) (v s - v x) + (heat P (a s) (v x) - heat P (a x) (v x))‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add (heat_apply_norm_le hP (a s) (v s - v x)) le_rfl)

private theorem unitResolvent_eq (r : ℝ≥0) :
    resolventSymbol 1 r = ((1 + (r : ℝ))⁻¹ : ℝ) := by
  simp [resolventSymbol, Complex.ofReal_inv]

private theorem unitResolvent_isSymbol : IsSymbol (resolventSymbol 1) := by
  refine ⟨?_, 1, fun r => ?_⟩
  · have heq : resolventSymbol 1 = fun r : ℝ≥0 => (((1 + (r : ℝ))⁻¹ : ℝ) : ℂ) :=
      funext unitResolvent_eq
    rw [heq]
    have h : Continuous (fun r : ℝ≥0 => 1 + (r : ℝ)) := continuous_const.add continuous_subtype_val
    exact Complex.continuous_ofReal.measurable.comp h.measurable.inv
  · rw [unitResolvent_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right r.coe_nonneg)

private theorem unitResolvent_cancel (r : ℝ≥0) :
    resolventSymbol 1 r * (1 + (r : ℂ)) = 1 := by
  rw [unitResolvent_eq, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity : 1 + (r : ℝ) ≠ 0)]

private theorem heat_resolvent (hP : IsCalculus P) {t : ℝ} (ht : 0 < t) (f : E) :
    P (resolventSymbol 1) (heat P t f + P (generatorSymbol t) f) = heat P t f := by
  have hsym : (fun r => resolventSymbol 1 r * (heatSymbol t r + generatorSymbol t r)) =
      heatSymbol t := by
    funext r
    rw [generatorSymbol, ← one_add_mul, ← mul_assoc, unitResolvent_cancel, one_mul]
  have hm := heatSymbol_isSymbol t
  have hn := generatorSymbol_isSymbol ht
  have he := hP.mul _ _ unitResolvent_isSymbol (symbol_add hm hn)
  rw [hsym, hP.add _ _ hm hn] at he
  exact (congrArg (fun A : E →L[ℂ] E => A f) he).symm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {G : Submodule ℂ (WithLp 2 (E × F))}

private theorem generator_of_resolvent (hP : IsFormCalculus G P) {f h : E}
    (heq : P (resolventSymbol 1) (f + h) = f) : IsGenerator G f h := by
  obtain ⟨w, ⟨hw, hwf⟩, _⟩ := hP.resolvent 1 zero_lt_one (f + h)
  rw [heq] at hwf
  refine ⟨w.snd, ?_, fun v hv => ?_⟩
  · rw [← hwf]
    exact hw.1
  · have hh := hw.2 v hv
    rw [hwf, RCLike.ofReal_one, one_mul, inner_add_left] at hh
    exact (add_left_cancel hh).symm

private theorem resolvent_of_generator (hP : IsFormCalculus G P) {f h : E}
    (hg : IsGenerator G f h) : P (resolventSymbol 1) (f + h) = f := by
  obtain ⟨d, hd, hadj⟩ := hg
  obtain ⟨w, ⟨hw, hwf⟩, _⟩ := hP.resolvent 1 zero_lt_one (f + h)
  let v := w - WithLp.toLp 2 (f, d)
  have hv : v ∈ G := G.sub_mem hw.1 hd
  have hweak := hw.2 v hv
  rw [RCLike.ofReal_one, one_mul, inner_add_left, hadj v hv] at hweak
  have hz : ⟪v.fst, v.fst⟫_ℂ + ⟪v.snd, v.snd⟫_ℂ = 0 := by
    have hf : ⟪v.fst, v.fst⟫_ℂ = ⟪w.fst, v.fst⟫_ℂ - ⟪f, v.fst⟫_ℂ :=
      inner_sub_left _ _ _
    have hd' : ⟪v.snd, v.snd⟫_ℂ = ⟪w.snd, v.snd⟫_ℂ - ⟪d, v.snd⟫_ℂ :=
      inner_sub_left _ _ _
    rw [hf, hd']
    linear_combination hweak
  have hnorm := congrArg Complex.re hz
  rw [Complex.add_re, Complex.zero_re] at hnorm
  change RCLike.re ⟪v.fst, v.fst⟫_ℂ + RCLike.re ⟪v.snd, v.snd⟫_ℂ = 0 at hnorm
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hnorm
  have hfst : v.fst = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.snd‖])
  exact hwf.symm.trans (sub_eq_zero.mp hfst)

private theorem heat_generator_mul (hP : IsCalculus P) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) :
    heat P s * P (generatorSymbol t) = P (generatorSymbol (s + t)) := by
  unfold heat
  rw [← hP.mul _ _ (heatSymbol_isSymbol s) (generatorSymbol_isSymbol ht)]
  congr 1
  funext r
  rw [generatorSymbol, generatorSymbol, heatSymbol, heatSymbol, heatSymbol,
    max_eq_left hs, max_eq_left ht.le, max_eq_left (add_nonneg hs ht.le), mul_left_comm,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

private theorem heat_adjoint (hP : IsCalculus P) (t : ℝ) :
    (heat P t).adjoint = heat P t := by
  rw [heat, ← hP.star _ (heatSymbol_isSymbol t)]
  congr 1
  funext r
  exact Complex.conj_ofReal _

private theorem heat_pairing (hP : IsCalculus P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) (f g : E) :
    ⟪f, P (generatorSymbol (s + t)) g⟫_ℂ =
      ⟪heat P s f, P (generatorSymbol t) g⟫_ℂ := by
  rw [← heat_generator_mul hP hs ht, show (heat P s * P (generatorSymbol t)) g =
      heat P s (P (generatorSymbol t) g) from rfl,
    ← ContinuousLinearMap.adjoint_inner_left, heat_adjoint hP]

private theorem graph_value_unique (hP : IsFormCalculus G P) {f : E} {d d' : F}
    (hd : WithLp.toLp 2 (f, d) ∈ G) (hd' : WithLp.toLp 2 (f, d') ∈ G) : d = d' := by
  have he : WithLp.toLp 2 ((0 : E), d - d') =
      WithLp.toLp 2 (f, d) - WithLp.toLp 2 (f, d') := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
  exact sub_eq_zero.mp (hP.graph.single_valued _ (he ▸ G.sub_mem hd hd'))

private noncomputable def energy (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (f : E) (t : ℝ) : ℝ :=
  RCLike.re ⟪f, P (generatorSymbol (2 * t)) f⟫_ℂ

private noncomputable def dissipationPrimitive
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (f : E) (t : ℝ) : ℝ :=
  -(⟪f, heat P (2 * t) f⟫_ℂ).re / 2

private theorem energy_nonneg (hP : IsCalculus P) (f : E) {t : ℝ} (ht : 0 < t) :
    0 ≤ energy P f t := by
  have ht' : 0 < 2 * t := by positivity
  have hpos := hP.positive _ (generatorSymbol_isSymbol ht') (fun r => by
    rw [generatorSymbol_eq ht'.le, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩)
  exact (Complex.nonneg_iff.mp (hpos.inner_nonneg_right f)).1

private theorem dissipation_hasDerivAt (hP : IsCalculus P) (f : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dissipationPrimitive P f) (energy P f t) t := by
  have horbit := heat_apply_hasDerivAt hP (show 0 < 2 * t by positivity) f
  have htime : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  let L := Complex.reCLM.comp ((innerSL ℂ f).restrictScalars ℝ)
  have h := (L.hasFDerivAt.comp_hasDerivAt t (horbit.scomp t htime)).neg.div_const 2
  convert h using 1
  · rfl
  · rw [map_smul, map_neg, smul_eq_mul, mul_neg, neg_neg]
    change L (P (generatorSymbol (2 * t)) f) = _
    ring

private theorem dissipation_continuous (hP : IsCalculus P) (f : E) :
    Continuous (dissipationPrimitive P f) := by
  have horbit := heat_strongly_continuous hP f
  unfold dissipationPrimitive
  fun_prop

private theorem dissipation_le_zero (hP : IsCalculus P) (f : E) (t : ℝ) :
    dissipationPrimitive P f t ≤ 0 := by
  have hpos := hP.positive (heatSymbol (2 * t)) (heatSymbol_isSymbol _) (fun r => by
    rw [heatSymbol, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨(Real.exp_pos _).le, rfl⟩)
  have hnonneg := (Complex.nonneg_iff.mp (hpos.inner_nonneg_right f)).1
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) (by norm_num)

private theorem dissipation_monotone (hP : IsCalculus P) (f : E) :
    Monotone (dissipationPrimitive P f) := by
  have hmono : MonotoneOn (dissipationPrimitive P f) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (dissipation_continuous hP f).continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (dissipation_hasDerivAt hP f ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(dissipation_hasDerivAt hP f ht).deriv]
      exact energy_nonneg hP f ht
  have hclamp (t : ℝ) : dissipationPrimitive P f (max t 0) = dissipationPrimitive P f t := by
    rcases le_total t 0 with ht | ht
    · have h2t : 2 * t ≤ 0 := by linarith
      have heq : heatSymbol (2 * t) = heatSymbol 0 :=
        funext fun r => by simp [heatSymbol, max_eq_right h2t]
      simp [dissipationPrimitive, heat, max_eq_right ht, heq]
    · rw [max_eq_left ht]
  intro s t hst
  rw [← hclamp s, ← hclamp t]
  exact hmono (le_max_right s 0) (le_max_right t 0) (max_le_max_right _ hst)

private theorem generator_heat_commute (hP : IsFormCalculus G P) {f h : E}
    (hg : IsGenerator G f h) {t : ℝ} (ht : 0 < t) :
    P (generatorSymbol t) f = heat P t h := by
  have hf := resolvent_of_generator hP hg
  have hsym := symbol_add (heatSymbol_isSymbol t) (generatorSymbol_isSymbol ht)
  have hab := hP.calculus.mul _ _ unitResolvent_isSymbol hsym
  have hba := hP.calculus.mul _ _ hsym unitResolvent_isSymbol
  have hcomm : P (resolventSymbol 1) * (heat P t + P (generatorSymbol t)) =
      (heat P t + P (generatorSymbol t)) * P (resolventSymbol 1) := by
    rw [heat, ← hP.calculus.add _ _ (heatSymbol_isSymbol t) (generatorSymbol_isSymbol ht),
      ← hab, ← hba]
    simp only [mul_comm]
  have he := heat_resolvent hP.calculus ht (f + h)
  change (P (resolventSymbol 1) * (heat P t + P (generatorSymbol t))) (f + h) = _ at he
  rw [hcomm] at he
  change heat P t (P (resolventSymbol 1) (f + h)) +
    P (generatorSymbol t) (P (resolventSymbol 1) (f + h)) = heat P t (f + h) at he
  rw [hf, map_add] at he
  exact add_left_cancel he

private theorem duhamel_hasDerivAt (hP : IsFormCalculus G P) {t s : ℝ}
    {u g : ℝ → E} {h : E} (hst : s < t) (hg : IsGenerator G (u s) h)
    (hu : HasDerivAt u (g s - h) s) :
    HasDerivAt (fun x => heat P (t - x) (u x)) (heat P (t - s) (g s)) s := by
  have htime : HasDerivAt (fun x : ℝ => t - x) (-1) s :=
    (hasDerivAt_id s).const_sub t
  have hheat := (heat_hasDerivAt hP.calculus (sub_pos.mpr hst)).scomp s htime
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hL := L.hasFDerivAt.comp_hasDerivAt s hheat
  have hprod := hL.clm_apply hu
  have hcancel := generator_heat_commute hP hg (sub_pos.mpr hst)
  simpa [L, Function.comp_def, hcancel, map_sub] using hprod

end Calculus

end HeatTime
open HeatTime in
theorem SpectrumCorrelationDerivative.proof : SpectrumCorrelationDerivative.Stmt := by
  intro E _ _ _ F _ _ _ G P hP H t f g df dg ht hf hg
  have ht' : 0 < t / 2 := by positivity
  obtain ⟨d, hd, hadj⟩ := generator_of_resolvent hP (heat_resolvent hP.calculus ht' g)
  have hmem := graph_value_unique hP hd hg
  subst d
  have hp := hadj _ hf
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hp
  have hpair : ⟪f, P (generatorSymbol t) g⟫_ℂ = ⟪df, dg⟫_ℂ := by
    have h := heat_pairing hP.calculus ht'.le ht' f g
    rw [show t / 2 + t / 2 = t by ring] at h
    rw [h, ← inner_conj_symm, hp, inner_conj_symm]
  have horbit := heat_apply_hasDerivAt hP.calculus ht g
  have hder := ((innerSL ℂ f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t horbit
  simpa [Function.comp_def, hpair] using hder

open HeatTime in
theorem SpectrumEnergyIntegral.proof : SpectrumEnergyIntegral.Stmt := by
  intro E _ _ _ F _ _ _ G P hP f
  change IntegrableOn (energy P f) (Ioi 0) ∧
    (∫ t in Ioi 0, energy P f t) ≤ ‖f‖ ^ 2 / 2
  have hc := (dissipation_continuous hP.calculus f).continuousWithinAt (s := Ici 0) (x := 0)
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) := dissipation_hasDerivAt hP.calculus f ht
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) := energy_nonneg hP.calculus f ht
  have hle := dissipation_le_zero hP.calculus f
  have hlim := tendsto_atTop_ciSup (dissipation_monotone hP.calculus f)
    (show BddAbove (range (dissipationPrimitive P f)) from ⟨0, by rintro _ ⟨t, rfl⟩; exact hle t⟩)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hlim]
  have hzero : dissipationPrimitive P f 0 = -(‖f‖ ^ 2) / 2 := by
    unfold dissipationPrimitive
    rw [mul_zero, heat_zero hP.calculus]
    change (-RCLike.re ⟪f, f⟫_ℂ : ℝ) / 2 = _
    rw [inner_self_eq_norm_sq]
  rw [hzero]
  linarith [le_of_tendsto' hlim hle]

open HeatTime in
theorem SpectrumDuhamel.proof : SpectrumDuhamel.Stmt := by
  intro E _ _ _ F _ _ _ G P hP H t u g ht hu hg hgen
  have htime : ContinuousOn (fun s : ℝ => t - s) (Icc 0 t) := by fun_prop
  have hstate := heat_apply_continuousOn hP.calculus htime hu
  have hsource := heat_apply_continuousOn hP.calculus htime hg
  have hint : IntervalIntegrable (fun s => heat P (t - s) (g s)) volume 0 t :=
    (uIcc_of_le ht.le ▸ hsource).intervalIntegrable
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun x => heat P (t - x) (u x)) (heat P (t - s) (g s)) s := by
    obtain ⟨h, hG, hh⟩ := hgen s hs
    exact duhamel_hasDerivAt hP hs.2 hG hh
  refine ⟨hint, ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hstate hder hint
  rw [sub_self, sub_zero, heat_zero hP.calculus, one_apply_eq_self] at he
  exact (eq_add_of_sub_eq he.symm).trans (add_comm _ _)

end SigmaModel.Bg
