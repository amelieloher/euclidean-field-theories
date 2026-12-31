module

public import SigmaModel.Statements.Main
public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Proofs.Mass.Sides.Transfer
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Proofs.Model.Plane.PlaneUnique
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation
public import SigmaModel.Proofs.Point.Limit.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Bounded local moment transfers for PointPredict and PointPredictionMean,
L7656–L7661 and L7689–L7694. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory Filter
open scoped ENNReal Topology

theorem read_measurable {n R : ℕ} {E : Type*} [MeasurableSpace E]
    {Q : Finset (Site 0 0)} {F : Config Q n → E} (hF : Measurable F)
    (o : Site R R) : Measurable (fun (q : Config (Site R R) n) =>
      F (fun x => q (o + toTorus R x))) :=
  hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem translate_norm {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    {Q : Finset (Site 0 0)} (F : Config Q n → ℝ) (hF : Measurable F)
    (p : ℝ≥0∞) (o : Site R R) :
    eLpNorm (fun (q : Config (Site R R) n) => F (fun x => q (o + toTorus R x)))
      p (torusLaw β R R n) =
    eLpNorm (massRead (t := R) (w := R) Subtype.val F) p (torusLaw β R R n) := by
  exact eLpNorm_comp_measurePreserving (measurable_massRead _ hF).aestronglyMeasurable
    (MobRadialBounds.torusLaw_translate hn β o)

private theorem bounded_lp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) (p : ℝ≥0∞) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable K (.of_forall hK)

private theorem square_integral_diff {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ]
    (a : Site 0 0) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (htv : SquareTVLe β R μ a m δ)
    (F : Config (square a m) n → ℝ) (hF : Measurable F)
    {K : ℝ} (hK : ∀ q, ‖F q‖ ≤ K) :
    ‖(∫ q, F (fun x => q (toTorus R x)) ∂torusLaw β R R n) -
      ∫ q, F (fun x => q x) ∂μ‖ ≤ 2 * K * δ := by
  let readR (q : Config (Site R R) n) (x : square a m) := q (toTorus R x)
  let readP (q : Config (Site 0 0) n) (x : square a m) := q x
  have hR : Measurable readR := Measurable.of_eval fun _ => measurable_pi_apply _
  have hP : Measurable readP := Measurable.of_eval fun _ => measurable_pi_apply _
  have := isProbabilityMeasure_torusLaw hn β R R
  have : IsProbabilityMeasure ((torusLaw β R R n).map readR) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map readP) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  let νR : ProbabilityMeasure (Config (square a m) n) :=
    ⟨(torusLaw β R R n).map readR, inferInstance⟩
  let νP : ProbabilityMeasure (Config (square a m) n) := ⟨μ.map readP, inferInstance⟩
  have hv := Bg.TotalVariationReal.proof.{0, 0} _ νR νP δ hδ
  have hbound := hv.1.mpr (fun S hS => by
    change |((torusLaw β R R n).map readR).real S - (μ.map readP).real S| ≤ δ
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hR hS, Measure.map_apply hP hS]
    exact htv S hS)
  have hh := hv.2 hbound ℝ F K hF.stronglyMeasurable hK
  change ‖(∫ q, F q ∂(torusLaw β R R n).map readR) - ∫ q, F q ∂μ.map readP‖ ≤ _ at hh
  rw [integral_map hR.aemeasurable hF.aestronglyMeasurable,
    integral_map hP.aemeasurable hF.aestronglyMeasurable] at hh
  exact hh

/-- Local total variation passes bounds of finite positive moments to the plane. -/
theorem plane_lp_bound {n : ℕ} (hn : 0 < n) {β : ℝ}
    (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ]
    {a : Site 0 0} {m : ℕ} (F : Config (square a m) n → ℝ) (hF : Measurable F)
    {K : ℝ} (hbound : ∀ q, ‖F q‖ ≤ K) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (htv : ∀ᶠ R : ℕ in atTop, 0 ≤ δ (R + 3) ∧ SquareTVLe β (R + 3) μ a m (δ (R + 3)))
    (hLp : ∀ᶠ R : ℕ in atTop,
      eLpNorm (massRead (t := R + 3) (w := R + 3) Subtype.val F)
        (ENNReal.ofReal p) (torusLaw β (R + 3) (R + 3) n) ≤ ENNReal.ofReal C) :
    eLpNorm (fun (q : Config (Site 0 0) n) => F (fun x => q x))
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
  let f (q : Config (square a m) n) := ‖F q‖ ^ p
  have hf : Measurable f := hF.norm.pow_const _
  have hb (q : Config (square a m) n) : ‖f q‖ ≤ K ^ p := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hbound q) hp.le
  have hl (R : ℕ) : IsProbabilityMeasure (torusLaw β (R + 3) (R + 3) n) :=
    isProbabilityMeasure_torusLaw hn β _ _
  let IP := ∫ q, f (fun x => q x) ∂μ
  let IR (R : ℕ) := ∫ q, f (fun x => q (toTorus (R + 3) x))
    ∂torusLaw β (R + 3) (R + 3) n
  have hlim : Tendsto IR atTop (𝓝 IP) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := ((hδ.comp (tendsto_add_atTop_nat 3)).const_mul (2 * K ^ p))
    simp only [mul_zero] at h
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h
    filter_upwards [htv] with R hR
    rw [dist_eq_norm]
    exact square_integral_diff hn β μ a m hR.1 hR.2 f hf hb
  have hpow : ∀ᶠ R : ℕ in atTop, IR R ≤ C ^ p := by
    filter_upwards [hLp] with R hR
    have hm := bounded_lp (torusLaw β (R + 3) (R + 3) n)
      (measurable_massRead Subtype.val hF) (fun q => hbound (fun x => q (toTorus _ x)))
      (ENNReal.ofReal p)
    rw [hm.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le] at hR
    have hi : 0 ≤ IR R := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have h' : (IR R) ^ (1 / p) ≤ C := by
      rw [one_div]
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp hR
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hi _) h' hp.le
    rwa [← Real.rpow_mul hi, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hh
  have hIP := le_of_tendsto hlim hpow
  have hm := bounded_lp μ (Measurable.comp hF (Measurable.of_eval
    fun _ => measurable_pi_apply _)) (fun q => hbound (fun x => q x)) (ENNReal.ofReal p)
  change eLpNorm (F ∘ fun q (x : square a m) => q x) _ μ ≤ _
  rw [hm.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  apply ENNReal.ofReal_le_ofReal
  change IP ^ p⁻¹ ≤ C
  rw [← one_div]
  have hh := Real.rpow_le_rpow (integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _) hIP (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one] at hh

/-- Every fixed local moment can be translated and passed to the periodic plane law. -/
theorem model_plane_bound {n : ℕ} (hn : 3 ≤ n)
    {β : ℝ} {μ : Measure (Config (Site 0 0) n)} [IsProbabilityMeasure μ]
    (hμ : IsPlaneLimit β μ)
    {c₀ C₀ β₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hTV : ∀ β ≥ β₀, ∃ (ν : Measure (Config (Site 0 0) n)), IsProbabilityMeasure ν ∧
      IsPlaneLimit β ν ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R → C₀ * rBeta n β ≤ R →
        ∀ (a : Site 0 0) (s : ℕ), 3 * s ≤ R →
          SquareTVLe β R ν a s (C₀ * Real.exp (-(c₀ * R / rBeta n β))))
    (hβ : β₀ ≤ β) {a : Site 0 0} {m : ℕ} (F : Config (square a m) n → ℝ)
    (hF : Measurable F) {K : ℝ} (hbound : ∀ q, ‖F q‖ ≤ K)
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hLp : ∀ᶠ R : ℕ in atTop,
      eLpNorm (massRead (t := R + 3) (w := R + 3) Subtype.val F)
        (ENNReal.ofReal p) (torusLaw β (R + 3) (R + 3) n) ≤ ENNReal.ofReal C)
    (o : Site 0 0) :
    eLpNorm (fun (q : Config (Site 0 0) n) => F (fun x => q (o + x)))
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
  obtain ⟨ν, _, hν, hνTV⟩ := hTV β hβ
  have he := PlaneUnique.proof n (by omega) β μ ν hμ hν
  subst ν
  let e (x : square a m) : square (o + a) m := ⟨o + x, by
    obtain ⟨i, hi, j, hj, hx⟩ := CostTuples.mem_square_coords.mp x.2
    exact CostTuples.mem_square_coords.mpr ⟨i, hi, j, hj, by
      rw [hx, CostTuples.squareCorner, CostTuples.squareCorner, add_assoc]⟩⟩
  let F' (q : Config (square (o + a) m) n) := F (fun x => q (e x))
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  let δ (R : ℕ) := C₀ * Real.exp (-(c₀ * R / rBeta n β))
  have hr : 0 < rBeta n β := by unfold rBeta; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < c₀ / rBeta n β by positivity)
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    have hf := he.const_mul C₀
    rw [mul_zero] at hf
    apply hf.congr
    intro R
    dsimp [δ]
    congr 2
    ring
  have htv : ∀ᶠ R : ℕ in atTop, 0 ≤ δ (R + 3) ∧
      SquareTVLe β (R + 3) μ (o + a) m (δ (R + 3)) := by
    filter_upwards [eventually_ge_atTop (3 * m), eventually_ge_atTop
      ⌈C₀ * rBeta n β⌉₊] with R hR hR'
    refine ⟨by dsimp [δ]; positivity, hνTV (R + 3) (by omega) ?_ _ _ (by omega)⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈C₀ * rBeta n β⌉₊ ≤ R + 3 by omega))
  apply plane_lp_bound (by omega : 0 < n) μ F' hF' (fun q => hbound _)
    hp hC hδ htv
  filter_upwards [hLp] with R hR
  have heq : massRead (t := R + 3) (w := R + 3) Subtype.val F' =
      fun q => F (fun x => q (toTorus (R + 3) o + toTorus (R + 3) x)) := by
    funext q
    apply congrArg F
    funext x
    exact congrArg q (PointLimit.toTorus_add _ _ _)
  rw [heq, translate_norm (by omega : 0 < n) β F hF]
  exact hR

/-- Uniform moment transfer from nearby dyadic periods to every model law.
The input provides a dyadic comparison for each eligible finite period. -/
theorem local_transfer (hwindow : CountWindow.Stmt) (hmass : TheoremA.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (z : Site 0 0) (m : ℕ) (F : Config (square z m) n → ℝ),
      Measurable F → (∃ K : ℝ, ∀ q, ‖F q‖ ≤ K) →
      ∀ p D : ℝ, 1 ≤ p → 0 ≤ D →
      (∀ R : ℕ, 3 ≤ R → a * rBeta n β ≤ R →
        4 * m ≤ R ∧ ∃ (Q : ℕ) (_ : NeZero Q), 3 ≤ Q ∧ IsDyadic Q ∧
          (R : ℝ) / Real.sqrt 2 ≤ Q ∧ (Q : ℝ) ≤ Real.sqrt 2 * R ∧
          eLpNorm (massRead (t := Q) (w := Q) Subtype.val F) (ENNReal.ofReal (4 * p))
            (torusLaw β Q Q n) ≤ ENNReal.ofReal D) →
      ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
        IsModelLaw n a β R μ → ∀ o : Site R R,
          eLpNorm (fun q => F (fun x => q (o + toTorus R x))) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * D) := by
  obtain ⟨C₀, βw, hC₀, hβw, hw⟩ := hwindow n hn a ha
  obtain ⟨c, C₁, βm, hc, hC₁, hβm, hm⟩ := hmass n hn
  obtain ⟨C, hC, htransfer⟩ := MassSides.proof C₀ hC₀.le
  refine ⟨C, max βw βm, hC, hβw.trans_le (le_max_left ..), ?_⟩
  intro β hβ z m F hF hbd p D hp hD hcomp
  have hβpos := hβw.trans_le ((le_max_left ..).trans hβ)
  obtain ⟨pr, hpr⟩ := LocPressureExists.proof n hn β hβpos
  have hfin (R : ℕ) [NeZero R] (hR : 3 ≤ R) (haR : a * rBeta n β ≤ R) :
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal (C * D) := by
    obtain ⟨hfit, Q, _, hQ, hQdy, hlo, hhi, hQnorm⟩ := hcomp R hR haR
    have hwin : MassPressureWindow n β pr C₀ R := fun t w _ _ _ _ =>
      (hw β pr ((le_max_left ..).trans hβ) hpr R haR).2 t w
    have h := (htransfer n hn β pr hβpos hpr R Q hR hQ hQdy hlo hhi hwin z m hfit F hF p hp).1
    exact h.trans ((mul_le_mul' le_rfl hQnorm).trans_eq (ENNReal.ofReal_mul hC.le).symm)
  intro R μ _ hμ o
  cases hμ with
  | torus R hR haR =>
    rw [translate_norm (by omega : 0 < n) β F hF]
    exact hfin R hR haR
  | plane μ hμ =>
    obtain ⟨K, hK⟩ := hbd
    have hTV : ∀ β ≥ βm, ∃ (ν : Measure (Config (Site 0 0) n)), IsProbabilityMeasure ν ∧
        IsPlaneLimit β ν ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R → C₁ * rBeta n β ≤ R →
          ∀ (a : Site 0 0) (s : ℕ), 3 * s ≤ R →
            SquareTVLe β R ν a s (C₁ * Real.exp (-(c * R / rBeta n β))) := by
      intro β' hb
      obtain ⟨ν, _, _, _, _, hprob, hlim, _, _, _, _, _, _, _, _, h⟩ := hm β' hb
      exact ⟨ν, hprob, hlim, fun R _ hR hsize => (h R hR hsize).2.2⟩
    have hLp : ∀ᶠ R : ℕ in atTop,
        eLpNorm (massRead (t := R + 3) (w := R + 3) Subtype.val F) (ENNReal.ofReal p)
          (torusLaw β (R + 3) (R + 3) n) ≤ ENNReal.ofReal (C * D) := by
      filter_upwards [eventually_ge_atTop ⌈a * rBeta n β⌉₊] with R hR
      exact hfin (R + 3) (by omega) ((Nat.le_ceil _).trans (by
        exact_mod_cast (show ⌈a * rBeta n β⌉₊ ≤ R + 3 by omega)))
    have h := model_plane_bound hn hμ hc hC₁ hTV
      ((le_max_right ..).trans hβ) F hF hK (by linarith) (mul_nonneg hC.le hD) hLp o
    have hid (x : Site 0 0) : toTorus 0 x = x := rfl
    simpa only [hid] using h

end SigmaModel.PointPredictAux
