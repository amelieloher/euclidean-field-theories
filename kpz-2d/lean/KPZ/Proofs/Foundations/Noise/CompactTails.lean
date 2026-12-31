module

public import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Mean bounds for noise tails on boxes

Integrating one coordinate at a time bounds the mean supremum of a tail by
the means on a lower face and of the coordinate derivative on parallel slices.
The dimension-zero estimate is the white-noise isometry.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.Noise

/-- The closed box of radius `R` in the parameter space. -/
abbrev ParamBox (n : ℕ) (R : ℝ) :=
  Set.Icc (fun _ : Fin n => -R) (fun _ : Fin n => R)

instance (n : ℕ) (R : ℝ) : CompactSpace (ParamBox n R) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {e : ℕ → NoiseSpace l}

/-- A finite collection of noise coordinates as a continuous function on a compact box. -/
@[expose] def boxSum {n : ℕ} {R : ℝ} (s : Finset ℕ) (e : ℕ → NoiseSpace l)
    (ζ : ℕ → Ω → ℝ) (g : (Fin n → ℝ) → NoiseSpace l) (hg : Continuous g) (ω : Ω) :
    C(ParamBox n R, ℝ) :=
  ∑ i ∈ s, ζ i ω •
    ⟨fun x => ⟪e i, g x.1⟫_ℝ,
      (innerSL ℝ (e i)).continuous.comp (hg.comp continuous_subtype_val)⟩

omit [MeasurableSpace Ω] in
theorem boxSum_apply {n : ℕ} {R : ℝ} (s : Finset ℕ) (e : ℕ → NoiseSpace l)
    (ζ : ℕ → Ω → ℝ) (g : (Fin n → ℝ) → NoiseSpace l) (hg : Continuous g) (ω : Ω)
    (x : ParamBox n R) :
    boxSum s e ζ g hg ω x = ∑ i ∈ s, ⟪e i, g x.1⟫_ℝ * ζ i ω := by
  simp only [boxSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

private theorem continuous_boxSum_param {n : ℕ} {R : ℝ} {D : Type*} [TopologicalSpace D]
    (s : Finset ℕ) (e : ℕ → NoiseSpace l) (g : (Fin n → ℝ) × D → NoiseSpace l)
    (hg : Continuous g) :
    Continuous (fun p : D × (ℕ → ℝ) =>
      boxSum (R := R) s e (fun i (_ : Unit) => p.2 i) (fun x => g (x, p.1))
        (hg.comp (continuous_id.prodMk continuous_const)) ()) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp_rw [Function.uncurry_def, boxSum_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((innerSL ℝ (e i)).continuous.comp
    (hg.comp (continuous_subtype_val.comp continuous_snd |>.prodMk continuous_fst.fst))).mul
      ((continuous_apply i).comp continuous_fst.snd)

private theorem measurable_boxSum_param {n : ℕ} {R : ℝ} {D : Type*}
    [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    (s : Finset ℕ) (e : ℕ → NoiseSpace l) {ζ : ℕ → Ω → ℝ} (hζ : ∀ i, Measurable (ζ i))
    (g : (Fin n → ℝ) × D → NoiseSpace l) (hg : Continuous g) :
    Measurable (fun p : D × Ω =>
      ‖boxSum (R := R) s e ζ (fun x => g (x, p.1))
        (hg.comp (continuous_id.prodMk continuous_const)) p.2‖ₑ) := by
  let f (p : D × (ℕ → ℝ)) := ‖boxSum (R := R) s e (fun i (_ : Unit) => p.2 i)
    (fun x => g (x, p.1)) (hg.comp (continuous_id.prodMk continuous_const)) ()‖ₑ
  have hf : Continuous f := (continuous_boxSum_param (R := R) s e g hg).enorm
  have hm : Measurable (fun ω i => ζ i ω) := Measurable.of_eval hζ
  have hp : Measurable (fun p : D × Ω => (p.1, fun i => ζ i p.2)) :=
    measurable_fst.prodMk (hm.comp measurable_snd)
  convert hf.measurable.comp hp using 1
  rfl

private def vectorSum (s : Finset ℕ) (e : ℕ → NoiseSpace l) (h : NoiseSpace l) :=
  ∑ i ∈ s, ⟪e i, h⟫_ℝ • e i

private theorem norm_vectorSum_le (s : Finset ℕ)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i)) (h : NoiseSpace l) :
    ‖vectorSum s e h‖ ≤ ‖h‖ := by
  classical
  have he' := orthogonal_of_orthonormal_nonzero he
  have hw (i j : ℕ) (hj : j ∈ s) :
      ⟪e j, ⟪e i, h⟫_ℝ • e i⟫_ℝ = if j = i then ⟪e i, h⟫_ℝ else 0 := by
    rw [real_inner_smul_right]
    split_ifs with hji
    · subst j
      by_cases hi : e i = 0
      · simp [hi]
      · rw [orthonormal_iff_ite.mp he ⟨i, hi⟩ ⟨i, hi⟩, ite_eq_left rfl, mul_one]
    · rw [he' hji, mul_zero]
  have hi (i : ℕ) (hi : i ∈ s) : ⟪e i, vectorSum s e h⟫_ℝ = ⟪e i, h⟫_ℝ := by
    simp only [vectorSum, inner_sum, hw _ i hi, Finset.sum_ite_eq, hi, ite_true]
  have hinner : ⟪vectorSum s e h, vectorSum s e h⟫_ℝ = ⟪vectorSum s e h, h⟫_ℝ := by
    conv_lhs => unfold vectorSum; rw [sum_inner]
    conv_rhs => unfold vectorSum; rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi' => ?_
    change ⟪⟪e i, h⟫_ℝ • e i, vectorSum s e h⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_left, hi i hi']
  rw [real_inner_self_eq_norm_sq] at hinner
  have hbound := real_inner_le_norm (vectorSum s e h) h
  by_contra! hbad
  have := mul_lt_mul_of_pos_left hbad (lt_of_le_of_lt (norm_nonneg h) hbad)
  rw [← hinner, pow_two] at hbound
  exact (not_lt_of_ge hbound) this

private theorem vectorSum_sub (s : Finset ℕ) (e : ℕ → NoiseSpace l) (h k : NoiseSpace l) :
    vectorSum s e h - vectorSum s e k = vectorSum s e (h - k) := by
  simp only [vectorSum, inner_sub_right, sub_smul, Finset.sum_sub_distrib]

private theorem uniform_vectorSum_tail (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    {K : Set (NoiseSpace l)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ N M, B ≤ M → M ≤ N → ∀ h ∈ K,
      ‖vectorSum (Finset.Ico M N) e h‖ < ε := by
  classical
  have pointwise (h : NoiseSpace l) :
      ∃ B : ℕ, ∀ N M, B ≤ M → M ≤ N → ‖vectorSum (Finset.Ico M N) e h‖ < ε / 2 := by
    have hc := (summable_inner_smul he h).hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨B, hB⟩ := Metric.cauchySeq_iff.1 hc (ε / 2) (half_pos hε)
    refine ⟨B, fun N M hm hmn => ?_⟩
    simpa only [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hmn, vectorSum] using
      hB N (hm.trans hmn) M hm
  let U (h : K) := Metric.ball h.1 (ε / 2)
  have hc : K ⊆ ⋃ h, U h := fun h hh => mem_iUnion.2 ⟨⟨h, hh⟩, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hc
  choose B hB using pointwise
  refine ⟨s.sup (fun h => B h.1), fun N M hm hmn h hh => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hh)
  obtain ⟨hi', hball⟩ := mem_iUnion.1 hi
  have ha := hB i.1 N M ((Finset.le_sup (f := fun h : K => B h.1) hi').trans hm) hmn
  have hb : ‖h - i.1‖ < ε / 2 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hball
  let Q := vectorSum (Finset.Ico M N) e
  calc
    ‖Q h‖ = ‖(Q h - Q i.1) + Q i.1‖ := by rw [sub_add_cancel]
    _ ≤ ‖Q h - Q i.1‖ + ‖Q i.1‖ := norm_add_le _ _
    _ ≤ ‖h - i.1‖ + ‖Q i.1‖ := by
      rw [vectorSum_sub]
      exact add_le_add_left (norm_vectorSum_le _ he _) _
    _ < ε := by linarith

private def insertParameter {n : ℕ} {D : Type*}
    (p : (Fin n → ℝ) × (ℝ × D)) : (Fin (n + 1) → ℝ) × D :=
  (Fin.cons p.2.1 p.1, p.2.2)

private theorem contDiff_insertParameter {n : ℕ} {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ContDiff ℝ (⊤ : ℕ∞) (insertParameter (n := n) (D := D)) := by
  refine (contDiff_pi.2 fun i => ?_).prodMk contDiff_snd.snd
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_snd.fst
  · exact (contDiff_apply ℝ ℝ j).comp contDiff_fst

private def firstDirection (n : ℕ) (D : Type*) [Zero D] :
    (Fin (n + 1) → ℝ) × D :=
  (Fin.cons 1 0, 0)

private theorem hasDerivAt_insertParameter {n : ℕ} {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] (x : Fin n → ℝ) (u : D) (t : ℝ) :
    HasDerivAt (fun v => insertParameter (x, v, u)) (firstDirection n D) t := by
  have he : (fun v => insertParameter (x, v, u)) =
      (fun v : ℝ => insertParameter (x, 0, u) + v • firstDirection n D) := by
    funext v
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [insertParameter, firstDirection]
    · simp [insertParameter, firstDirection]
  rw [he]
  simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (firstDirection n D)).const_add
    (insertParameter (x, 0, u))

private theorem contDiff_firstDerivative {n : ℕ} {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : (Fin (n + 1) → ℝ) × D → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : (Fin n → ℝ) × (ℝ × D) =>
      fderiv ℝ g (insertParameter p) (firstDirection n D) :=
  (hg.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
    (contDiff_insertParameter.prodMk contDiff_const)

omit [MeasurableSpace Ω] in
private theorem boxSum_step_bound {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : Finset ℕ) (e : ℕ → NoiseSpace l) (ζ : ℕ → Ω → ℝ)
    (g : (Fin (n + 1) → ℝ) × D → NoiseSpace l) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (u : D) (ω : Ω) :
    let a (p : (Fin n → ℝ) × D) := g (insertParameter (p.1, -R, p.2))
    let d (p : (Fin n → ℝ) × (ℝ × D)) :=
      fderiv ℝ g (insertParameter p) (firstDirection n D)
    let ha : ContDiff ℝ (⊤ : ℕ∞) a :=
      hg.comp (contDiff_insertParameter.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    let hd : ContDiff ℝ (⊤ : ℕ∞) d :=
      contDiff_firstDerivative hg
    ‖boxSum (R := R) s e ζ (fun x => g (x, u))
        (hg.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ ≤
      ‖boxSum (R := R) s e ζ (fun x => a (x, u))
        (ha.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ +
      ∫ t in -R..R, ‖boxSum (R := R) s e ζ (fun x => d (x, t, u))
        (hd.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ := by
  dsimp only
  let a (v : ℝ) : C(ParamBox n R, ℝ) :=
    boxSum s e ζ (fun x => g (insertParameter (x, v, u)))
      ((hg.comp (contDiff_insertParameter.comp
        (contDiff_id.prodMk contDiff_const))).continuous) ω
  let d (v : ℝ) : C(ParamBox n R, ℝ) :=
    boxSum s e ζ (fun x => fderiv ℝ g (insertParameter (x, v, u)) (firstDirection n D))
      ((contDiff_firstDerivative hg).continuous.comp
        (continuous_id.prodMk continuous_const)) ω
  change _ ≤ ‖a (-R)‖ + ∫ t in -R..R, ‖d t‖
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp_rw [Function.uncurry_def, d, boxSum_apply]
    have hprofile := (contDiff_firstDerivative hg).continuous
    exact continuous_finsetSum _ fun i _ =>
      ((innerSL ℝ (e i)).continuous.comp (hprofile.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_fst.prodMk continuous_const)))).mul continuous_const
  have hab : -R ≤ R := by linarith
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _))).2
  intro x
  let y : ParamBox n R := ⟨Fin.tail x.1,
    fun j => x.2.1 j.succ, fun j => x.2.2 j.succ⟩
  let t := x.1 0
  have ht₁ : -R ≤ t := x.2.1 0
  have ht₂ : t ≤ R := x.2.2 0
  have hx : Fin.cons t y.1 = x.1 := Fin.cons_self_tail x.1
  have hDeriv (v : ℝ) : HasDerivAt (fun w => a w y) (d v y) v := by
    have ha' (r : ℝ) : a r y =
        ∑ i ∈ s, ⟪e i, g (insertParameter (y.1, r, u))⟫_ℝ * ζ i ω :=
      boxSum_apply s e ζ _ _ ω y
    have hd' : d v y =
        ∑ i ∈ s, ⟪e i, fderiv ℝ g (insertParameter (y.1, v, u))
          (firstDirection n D)⟫_ℝ * ζ i ω := boxSum_apply s e ζ _ _ ω y
    simp_rw [ha', hd']
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (hg.differentiable (by simp) (insertParameter (y.1, v, u))).hasFDerivAt
      |>.comp_hasDerivAt v (hasDerivAt_insertParameter y.1 u v)
    exact (((innerSL ℝ (e i)).hasFDerivAt).comp_hasDerivAt v h).mul_const _
  have hdc : Continuous (fun v => d v y) := (continuous_eval_const y).comp hd
  have hFTC : (∫ v in -R..t, d v y) = a t y - a (-R) y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hDeriv v)
      (hdc.intervalIntegrable _ _)
  have hax : a t y = ∑ i ∈ s, ⟪e i, g (x.1, u)⟫_ℝ * ζ i ω := by
    calc
      a t y = ∑ i ∈ s, ⟪e i, g (Fin.cons t y.1, u)⟫_ℝ * ζ i ω :=
        boxSum_apply s e ζ _ _ ω y
      _ = _ := by rw [hx]
  rw [boxSum_apply, ← hax]
  calc
    ‖a t y‖ ≤ ‖a (-R) y‖ + ‖a t y - a (-R) y‖ := by
      simpa only [sub_add_cancel, add_comm ‖a t y - a (-R) y‖] using
        norm_add_le (a t y - a (-R) y) (a (-R) y)
    _ ≤ ‖a (-R)‖ + ∫ v in -R..R, ‖d v‖ := by
      apply add_le_add (ContinuousMap.norm_coe_le_norm _ _)
      rw [← hFTC]
      calc
        _ ≤ ∫ v in -R..t, ‖d v y‖ := intervalIntegral.norm_integral_le_integral_norm ht₁
        _ ≤ ∫ v in -R..t, ‖d v‖ := intervalIntegral.integral_mono_on ht₁
          (hdc.norm.intervalIntegrable _ _) (hd.norm.intervalIntegrable _ _)
          (fun v _ => ContinuousMap.norm_coe_le_norm (d v) y)
        _ ≤ ∫ v in -R..R, ‖d v‖ := intervalIntegral.integral_mono_interval le_rfl ht₁ ht₂
          (ae_of_all _ fun _ => norm_nonneg _) (hd.norm.intervalIntegrable _ _)

private theorem lintegral_enorm_scalar_sum_le (hξ : IsWhiteNoise l ξ P)
    (s : Finset ℕ) (e : ℕ → NoiseSpace l) (h : NoiseSpace l) :
    (∫⁻ ω, ‖∑ i ∈ s, ⟪e i, h⟫_ℝ * ξ (e i) ω‖ₑ ∂P) ≤
      ENNReal.ofReal ‖vectorSum s e h‖ := by
  let U := whiteNoiseToL2 hξ
  have heq : ⇑(U (vectorSum s e h)) =ᵐ[P] fun ω => ∑ i ∈ s, ⟪e i, h⟫_ℝ * ξ (e i) ω := by
    simp only [vectorSum, map_sum, map_smul]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    refine (eventuallyEq_sum (s := s) (fun i _ =>
      (Lp.coeFn_smul ⟪e i, h⟫_ℝ (U (e i))).trans
        ((whiteNoiseToL2_ae_eval hξ (e i)).const_smul ⟪e i, h⟫_ℝ))).trans ?_
    exact ae_of_all _ fun ω => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [lintegral_congr_ae (heq.mono fun ω hω => congrArg (fun x : ℝ => ‖x‖ₑ) hω.symm),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
  rw [← Lp.enorm_def, ← ofReal_norm, U.norm_map]

private theorem lintegral_step {P : Measure Ω} [IsFiniteMeasure P] {R : ℝ} (hR : 0 ≤ R)
    {F B : Ω → ℝ} {G : ℝ → Ω → ℝ} (hB : ∀ ω, 0 ≤ B ω)
    (hG : ∀ t ω, 0 ≤ G t ω)
    (hBm : Measurable fun ω => ENNReal.ofReal (B ω))
    (hGm : Measurable (Function.uncurry fun t ω => ENNReal.ofReal (G t ω)))
    (hGc : ∀ ω, Continuous fun t => G t ω)
    (hstep : ∀ ω, F ω ≤ B ω + ∫ t in -R..R, G t ω) :
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ (∫⁻ ω, ENNReal.ofReal (B ω) ∂P) +
      ∫⁻ t in Ioc (-R) R, ∫⁻ ω, ENNReal.ofReal (G t ω) ∂P := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-R) R)
  have hab : -R ≤ R := by linarith
  have hs (ω : Ω) : ENNReal.ofReal (F ω) ≤
      ENNReal.ofReal (B ω) + ∫⁻ t, ENNReal.ofReal (G t ω) ∂ν := by
    have hi : Integrable (fun t => G t ω) ν := ((hGc ω).intervalIntegrable _ _).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => hG t ω),
      ← ENNReal.ofReal_add (hB ω) (integral_nonneg fun t => hG t ω)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [intervalIntegral.integral_of_le hab] using hstep ω)
  refine (lintegral_mono hs).trans_eq ?_
  have hm : Measurable (Function.uncurry fun ω t => ENNReal.ofReal (G t ω)) :=
    hGm.comp measurable_swap
  rw [lintegral_add_left hBm, lintegral_lintegral_swap (μ := P) (ν := ν) hm.aemeasurable]

private theorem lintegral_boxSum_step {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [SecondCountableTopology D]
    (s : Finset ℕ) (e : ℕ → NoiseSpace l) {ζ : ℕ → Ω → ℝ} (hζ : ∀ i, Measurable (ζ i))
    (g : (Fin (n + 1) → ℝ) × D → NoiseSpace l) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (u : D) :
    let a (p : (Fin n → ℝ) × D) := g (insertParameter (p.1, -R, p.2))
    let d (p : (Fin n → ℝ) × (ℝ × D)) :=
      fderiv ℝ g (insertParameter p) (firstDirection n D)
    let ha : ContDiff ℝ (⊤ : ℕ∞) a :=
      hg.comp (contDiff_insertParameter.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    let hd : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_firstDerivative hg
    (∫⁻ ω, ‖boxSum (R := R) s e ζ (fun x => g (x, u))
        (hg.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ₑ ∂P) ≤
      (∫⁻ ω, ‖boxSum (R := R) s e ζ (fun x => a (x, u))
        (ha.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ₑ ∂P) +
      ∫⁻ t in Ioc (-R) R, ∫⁻ ω, ‖boxSum (R := R) s e ζ (fun x => d (x, t, u))
        (hd.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ₑ ∂P := by
  let a (p : (Fin n → ℝ) × D) := g (insertParameter (p.1, -R, p.2))
  let d (p : (Fin n → ℝ) × (ℝ × D)) :=
    fderiv ℝ g (insertParameter p) (firstDirection n D)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    hg.comp (contDiff_insertParameter.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_firstDerivative hg
  let F (ω : Ω) : C(ParamBox (n + 1) R, ℝ) :=
    boxSum s e ζ (fun x => g (x, u))
      (hg.continuous.comp (continuous_id.prodMk continuous_const)) ω
  let B (ω : Ω) : C(ParamBox n R, ℝ) :=
    boxSum s e ζ (fun x => a (x, u))
      (ha.continuous.comp (continuous_id.prodMk continuous_const)) ω
  let G (t : ℝ) (ω : Ω) : C(ParamBox n R, ℝ) :=
    boxSum s e ζ (fun x => d (x, t, u))
      (hd.continuous.comp (continuous_id.prodMk continuous_const)) ω
  have hBm : Measurable (fun ω => ‖B ω‖ₑ) := by
    have hB : StronglyMeasurable B := by
      unfold B boxSum
      refine Finset.stronglyMeasurable_fun_sum s fun i _ => ?_
      let f : C(ParamBox n R, ℝ) := ⟨fun x => ⟪e i, a (x.1, u)⟫_ℝ,
        (innerSL ℝ (e i)).continuous.comp
          (ha.continuous.comp (continuous_subtype_val.prodMk continuous_const))⟩
      exact (hζ i).stronglyMeasurable.smul_const f
    exact hB.enorm
  let d' (p : (Fin n → ℝ) × ℝ) := d (p.1, p.2, u)
  have hd' : Continuous d' :=
    hd.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hGm : Measurable (fun p : ℝ × Ω => ‖G p.1 p.2‖ₑ) := by
    have h := measurable_boxSum_param (R := R) s e hζ d' hd'
    change Measurable (fun p : ℝ × Ω =>
      ‖boxSum (R := R) s e ζ (fun x => d' (x, p.1))
        (hd'.comp (continuous_id.prodMk continuous_const)) p.2‖ₑ)
    exact h
  have hGc (ω : Ω) : Continuous (fun t => ‖G t ω‖) := by
    have hc : Continuous (fun t => G t ω) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have heq : ∀ p : ℝ × ParamBox n R,
          G p.1 ω p.2 = ∑ i ∈ s, ⟪e i, d (p.2.1, p.1, u)⟫_ℝ * ζ i ω :=
        fun p => boxSum_apply s e ζ _ _ ω p.2
      simp only [Function.uncurry_def, heq]
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((innerSL ℝ (e i)).continuous.comp (hd.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_fst.prodMk continuous_const)))).mul continuous_const
    exact hc.norm
  have hs (ω : Ω) : ‖F ω‖ ≤ ‖B ω‖ + ∫ t in -R..R, ‖G t ω‖ :=
    boxSum_step_bound hR s e ζ g hg u ω
  change (∫⁻ ω, ‖F ω‖ₑ ∂P) ≤ (∫⁻ ω, ‖B ω‖ₑ ∂P) +
    ∫⁻ t in Ioc (-R) R, ∫⁻ ω, ‖G t ω‖ₑ ∂P
  simp only [← ofReal_norm] at hBm hGm ⊢
  exact lintegral_step hR (fun _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) hBm hGm hGc hs

/-- Mean supremum norms of the tails tend to zero uniformly over compact auxiliary
parameters. This also applies to an incomplete orthonormal system. -/
theorem small_lintegral_boxSum_tail (hξ : IsWhiteNoise l ξ P)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [SecondCountableTopology D]
    (g : (Fin n → ℝ) × D → NoiseSpace l) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {A : Set D} (hA : IsCompact A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ N M, B ≤ M → M ≤ N → ∀ u ∈ A,
      (∫⁻ ω, ‖boxSum (R := R) (Finset.Ico M N) e (ξ ∘ e) (fun x => g (x, u))
        (hg.continuous.comp (continuous_id.prodMk continuous_const)) ω‖ₑ ∂P) <
      ENNReal.ofReal ε := by
  induction n generalizing D ε with
  | zero =>
    let K := (fun u => g (0, u)) '' A
    have hc : IsCompact K := hA.image (hg.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨B, hB⟩ := uniform_vectorSum_tail he hc hε
    refine ⟨B, fun N M hm hmn u hu => ?_⟩
    let x₀ : ParamBox 0 R := ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    let F (ω : Ω) : C(ParamBox 0 R, ℝ) :=
      boxSum (Finset.Ico M N) e (ξ ∘ e) (fun x => g (x, u))
        (hg.continuous.comp (continuous_id.prodMk continuous_const)) ω
    have hF (ω : Ω) : ‖F ω‖ = ‖F ω x₀‖ :=
      le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
        have hx : x = x₀ := Subtype.ext (Subsingleton.elim _ _)
        rw [hx]) (ContinuousMap.norm_coe_le_norm _ _)
    change (∫⁻ ω, ‖F ω‖ₑ ∂P) < _
    simp_rw [← ofReal_norm, hF, ofReal_norm, F, boxSum_apply, Function.comp_apply]
    exact (lintegral_enorm_scalar_sum_le hξ _ e (g (0, u))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (hB N M hm hmn _ ⟨u, hu, rfl⟩))
  | succ n ih =>
    let a (p : (Fin n → ℝ) × D) := g (insertParameter (p.1, -R, p.2))
    let d (p : (Fin n → ℝ) × (ℝ × D)) :=
      fderiv ℝ g (insertParameter p) (firstDirection n D)
    have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
      hg.comp (contDiff_insertParameter.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    have hd : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_firstDerivative hg
    let L := R - -R
    have hL : 0 ≤ L := by dsimp [L]; linarith
    let δ := ε / (2 * (1 + L))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨B₁, hB₁⟩ := ih a ha hA hδ
    obtain ⟨B₂, hB₂⟩ := ih d hd (isCompact_Icc.prod hA) hδ
    refine ⟨max B₁ B₂, fun N M hm hmn u hu => ?_⟩
    let s := Finset.Ico M N
    let B (ω : Ω) : C(ParamBox n R, ℝ) :=
      boxSum s e (ξ ∘ e) (fun x => a (x, u))
        (ha.continuous.comp (continuous_id.prodMk continuous_const)) ω
    let G (t : ℝ) (ω : Ω) : C(ParamBox n R, ℝ) :=
      boxSum s e (ξ ∘ e) (fun x => d (x, t, u))
        (hd.continuous.comp (continuous_id.prodMk continuous_const)) ω
    let ν := (volume : Measure ℝ).restrict (Ioc (-R) R)
    refine (lintegral_boxSum_step hR s e (fun i => measurable_eval hξ (e i)) g hg u).trans_lt ?_
    have hGb : (∫⁻ t, ∫⁻ ω, ‖G t ω‖ₑ ∂P ∂ν) ≤
          ENNReal.ofReal δ * ENNReal.ofReal L := by
      calc
        _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal δ ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (hB₂ N M ((le_max_right _ _).trans hm) hmn (t, u)
            ⟨⟨ht.1.le, ht.2⟩, hu⟩).le
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    have hBb : (∫⁻ ω, ‖B ω‖ₑ ∂P) ≤ ENNReal.ofReal δ :=
      (hB₁ N M ((le_max_left _ _).trans hm) hmn u hu).le
    refine (add_le_add hBb hGb).trans_lt ?_
    rw [← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add hδ.le (mul_nonneg hδ.le hL)]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).2
    have heq : δ * (2 * (1 + L)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [heq, hε]

end KPZ.Foundations.Noise
