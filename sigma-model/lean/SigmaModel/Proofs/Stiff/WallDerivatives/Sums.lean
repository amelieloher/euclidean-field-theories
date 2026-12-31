module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Moment
public import SigmaModel.Proofs.Stiff.WallDerivatives.Estimates

/-!
# ConditionalWallDerivatives: the two moment bounds over the sites

P2:L2552–2562. Independent of the grid: the penalty moment is linear in the strength, and a sum
of site terms supported on the tail events is exponentially small.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity

/-- The wall term of one site. -/
@[expose] noncomputable def wallSite {ι : Type} {d : ℕ} (χ : PassProfile (1/4) (1/2))
    (D : Tests) (ψ : PassProfile 1 2) (N : ℕ) (v : ι → Amb d) (x : ι)
    (z : EuclidCoords ι d) : ℝ :=
  wallApprox D ψ N (radialChord χ (euclidSite z x) (v x))

/-- The radius of one site around the reference field. -/
@[expose] noncomputable def siteRadius {ι : Type} {d : ℕ} (zs : EuclidCoords ι d) (x : ι)
    (z : EuclidCoords ι d) : ℝ :=
  ‖euclidSite (z - zs) x‖

theorem continuous_siteRadius {ι : Type} [Fintype ι] {d : ℕ} (zs : EuclidCoords ι d) (x : ι) :
    Continuous (siteRadius zs x) :=
  ((siteL x).continuous.comp (continuous_id.sub continuous_const)).norm

theorem wallSite_nonneg {ι : Type} {d : ℕ} (χ : PassProfile (1/4) (1/2)) {D : Tests}
    (hD : D.Valid) (ψ : PassProfile 1 2) (N : ℕ) (v : ι → Amb d) (x : ι)
    (z : EuclidCoords ι d) : 0 ≤ wallSite χ D ψ N v x z :=
  wall_nonneg hD ψ N _

theorem continuous_wallSite {ι : Type} [Fintype ι] {d : ℕ} (χ : PassProfile (1/4) (1/2))
    {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (N : ℕ) (v : ι → Amb d) (x : ι) :
    Continuous (wallSite χ D ψ N v x) := by
  obtain ⟨s₀, s₁, hw⟩ := wall_density hD ψ N
  have he : wallSite χ D ψ N v x = fun z => siteFun χ (wallDensity D ψ N) (v x) (siteL x z) := by
    funext z
    rw [wallSite, wallApprox_eq D ψ, radialChord_eq]
    rfl
  rw [he]
  exact (siteFun_contDiff χ hw (v x)).continuous.comp (siteL x).continuous

/-- The penalty moment is linear in the strength. P2:L2552–2557. -/
theorem first_moment (χ : PassProfile (1/4) (1/2)) (d j : ℕ) {D : Tests} (hD : D.Valid)
    (ψ : PassProfile 1 2) (penCut : PassProfile (2*D.σ^2) (4*D.σ^2))
    (Ct : ℝ) {ct K₀ R : ℝ} (hct : 0 < ct) (hK₀ : 0 ≤ K₀) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b γ : ℝ) (N : ℕ)
      (W : EuclidCoords ι d → ℝ) (v : ι → Amb d) (zs : EuclidCoords ι d)
      (α : ι → ι → ℝ), 1 ≤ b → EuclidPotential W γ →
      (∀ x, ‖v x‖ ≤ 1/16) → (∀ x, ‖euclidSite zs x‖ ≤ 1) →
      (∀ x, ‖euclidSite zs x - v x‖ ≤ 1) →
      (∀ x u, 0 ≤ u → euclidLaw b W {z | u < ‖euclidSite (z - zs) x‖} ≤
        ENNReal.ofReal (Ct * Real.exp (-ct * b * u^2))) →
      (∀ x y, 0 ≤ α x y) → (∀ x, ∑ y, α x y ≤ R) →
      (∀ x z, ‖euclidSite (euclidGrad (fun z => W z - b⁻¹ * wallSite χ D ψ N v x z -
          penExtension D penCut (radialChord χ (euclidSite z x) (v x))) z) x‖ ≤
        K₀ + ∑ y, α x y * ‖euclidSite z y‖) →
      ∀ x, MemLp (fun z => 1 + wallSite χ D ψ N v x z) ((j+1 : ℕ) : ℝ≥0∞) (euclidLaw b W) ∧
        eLpNorm (fun z => 1 + wallSite χ D ψ N v x z) ((j+1 : ℕ) : ℝ≥0∞) (euclidLaw b W) ≤
          ENNReal.ofReal (C * (1 + b)) := by
  obtain ⟨A, hA, hpen⟩ := wall_penalty χ d j hD ψ penCut
  obtain ⟨M₁, hM₁, h1⟩ := tail_lp (Ct := Ct) hct 1 (j+1) (Nat.succ_ne_zero j)
  obtain ⟨M₂, hM₂, h2⟩ := tail_lp (Ct := Ct) hct 2 (j+1) (Nat.succ_ne_zero j)
  obtain ⟨M₃, hM₃, h3⟩ := tail_moment (Ct := Ct) hct 2
  set Cb : ℝ := ((2*j : ℕ) + 1 : ℝ)^(j+1) + 2*j*((2*j : ℕ) + 1 : ℝ)^j*A*(1+M₃) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set e : ℝ := 1 / ((j+1 : ℕ) : ℝ) with he
  set C := 2 * ((d : ℝ) + 1) + 2 * (K₀ * M₁ + R * M₂) + Cb ^ e with hC
  have hC0 : 0 ≤ C := by
    have := Real.rpow_nonneg hCb0 e
    positivity
  refine ⟨C, hC0, fun ι _ _ b γ N W v zs α hb hW hv hz1 hzv htail hα hαR hgrad x => ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  set μ := euclidLaw b W with hμ
  have hprob : IsProbabilityMeasure μ :=
    (EuclidNormalize.proof (ι := ι) d γ b W hb0 hW).2.2.1
  set z0 : EuclidCoords ι d := fun c => v c.1 c.2 with hz0
  have hz0x : ∀ y, euclidSite z0 y = v y := fun y => rfl
  have h := hpen ι b γ N W x z0 hb0 hW (by rw [hz0x]; exact (hv x).trans_lt (by norm_num))
  simp only [hz0x] at h
  obtain ⟨hmem, hbound⟩ := h
  refine ⟨hmem, ?_⟩
  set q : ℝ≥0∞ := ((j+1 : ℕ) : ℝ≥0∞) with hq
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  set P : ι → EuclidCoords ι d → ℝ := fun y z => 1 + siteRadius zs y z with hP
  have hPc : ∀ y, Continuous (P y) := fun y => continuous_const.add (continuous_siteRadius zs y)
  have hr0 : ∀ y z, 0 ≤ siteRadius zs y z := fun y z => norm_nonneg _
  have hn1 : ∀ y, eLpNorm (P y) q μ ≤ ENNReal.ofReal M₁ := by
    intro y
    have := h1 _ μ (siteRadius zs y) b hb (continuous_siteRadius zs y).measurable (hr0 y)
      (htail y)
    simpa only [pow_one] using this
  have hn2 : ∀ y, eLpNorm (fun z => P y z ^ 2) q μ ≤ ENNReal.ofReal M₂ := fun y =>
    h2 _ μ (siteRadius zs y) b hb (continuous_siteRadius zs y).measurable (hr0 y) (htail y)
  set L : EuclidCoords ι d → ℝ := fun z => (d : ℝ) + 1 + b * ‖euclidSite (z - z0) x‖ *
    ‖euclidSite (euclidGrad (fun u => W u - b⁻¹ * wallSite χ D ψ N v x u -
      penExtension D penCut (radialChord χ (euclidSite u x) (v x))) z) x‖ with hL
  set T : EuclidCoords ι d → ℝ := fun z => ((d : ℝ) + 1) +
    b * (K₀ * P x z + ∑ y, (α x y / 2) * (P x z ^ 2 + P y z ^ 2)) with hT
  have hRx : ∀ z, ‖euclidSite (z - z0) x‖ ≤ P x z := by
    intro z
    have h4 : euclidSite (z - z0) x = euclidSite (z - zs) x + (euclidSite zs x - v x) := by
      rw [← hz0x]
      change siteL x (z - z0) = siteL x (z - zs) + (siteL x zs - siteL x z0)
      rw [map_sub, map_sub]
      abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    change _ ≤ 1 + ‖euclidSite (z - zs) x‖
    rw [add_comm (1 : ℝ)]
    exact add_le_add le_rfl (hzv x)
  have hzy : ∀ y z, ‖euclidSite z y‖ ≤ P y z := by
    intro y z
    have h4 : euclidSite z y = euclidSite (z - zs) y + euclidSite zs y := by
      change siteL y z = siteL y (z - zs) + siteL y zs
      rw [map_sub]
      abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    change _ ≤ 1 + ‖euclidSite (z - zs) y‖
    rw [add_comm (1 : ℝ)]
    exact add_le_add le_rfl (hz1 y)
  have hLT : ∀ z, ‖L z‖ ≤ T z := by
    intro z
    have hL0 : 0 ≤ L z := by positivity
    rw [Real.norm_of_nonneg hL0, hL, hT]
    refine add_le_add le_rfl ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb0.le
    have hPx : 0 ≤ P x z := add_nonneg zero_le_one (hr0 x z)
    refine (mul_le_mul (hRx z) (hgrad x z) (norm_nonneg _) hPx).trans ?_
    rw [mul_add, mul_comm (P x z) K₀, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
    have hPy : 0 ≤ P y z := add_nonneg zero_le_one (hr0 y z)
    have h5 : P x z * (α x y * ‖euclidSite z y‖) ≤ α x y * (P x z * P y z) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hzy y z) hPx) (hα x y)
    refine h5.trans ?_
    have h6 : P x z * P y z ≤ (P x z ^ 2 + P y z ^ 2) / 2 := by
      nlinarith [sq_nonneg (P x z - P y z)]
    exact (mul_le_mul_of_nonneg_left h6 (hα x y)).trans_eq (by ring)
  have hsum0 : 0 ≤ ∑ y, α x y := Finset.sum_nonneg fun y _ => hα x y
  have hTn : eLpNorm T q μ ≤ ENNReal.ofReal
      (((d : ℝ) + 1) + b * (K₀ * M₁ + ∑ y, (α x y / 2) * (M₂ + M₂))) := by
    have hα2 : ∀ y, 0 ≤ α x y / 2 := fun y => div_nonneg (hα x y) two_pos.le
    have hs0 : 0 ≤ ∑ y, (α x y / 2) * (M₂ + M₂) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hα2 y) (add_nonneg hM₂ hM₂)
    have hK : 0 ≤ K₀ * M₁ := mul_nonneg hK₀ hM₁
    refine norm_le_add hq1 (by positivity) (mul_nonneg hb0.le (add_nonneg hK hs0))
      (norm_le_const (zero_lt_one.trans_le hq1).ne' (by positivity)) (norm_le_smul hb0.le ?_)
    refine norm_le_add hq1 hK hs0 (norm_le_smul hK₀ (hn1 x)) ?_
    refine norm_le_sum _ hq1 (fun y _ => mul_nonneg (hα2 y) (add_nonneg hM₂ hM₂)) fun y _ => ?_
    exact norm_le_smul (hα2 y) (norm_le_add hq1 hM₂ hM₂ (hn2 x) (hn2 y))
  have hLn : eLpNorm L q μ ≤ ENNReal.ofReal (((d : ℝ) + 1) + b * (K₀ * M₁ + R * M₂)) := by
    have hLm : AEStronglyMeasurable L μ := by
      have hGm : Measurable (fun z => fderiv ℝ (fun u => W u - b⁻¹ * wallSite χ D ψ N v x u -
          penExtension D penCut (radialChord χ (euclidSite u x) (v x))) z) :=
        measurable_fderiv ℝ _
      have hg : Measurable (fun z => euclidSite (euclidGrad (fun u =>
          W u - b⁻¹ * wallSite χ D ψ N v x u -
            penExtension D penCut (radialChord χ (euclidSite u x) (v x))) z) x) := by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single (x, a) 1 :
          EuclidCoords ι d)).continuous.measurable.comp hGm
      exact ((measurable_const (a := (d : ℝ) + 1)).add
        (((measurable_const (a := b)).mul (continuous_siteRadius z0 x).measurable).mul
          hg.norm)).aestronglyMeasurable
    refine (eLpNorm_mono_real hLm hLT).trans (hTn.trans (ENNReal.ofReal_le_ofReal ?_))
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hb0.le)
    have h7 : ∑ y, (α x y / 2) * (M₂ + M₂) = (∑ y, α x y) * M₂ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h7]
    exact mul_le_mul_of_nonneg_right (hαR x) hM₂
  have hI : ∫ z, ‖euclidSite (z - z0) x‖ ^ 2 ∂μ ≤ M₃ := by
    have h8 : ∫⁻ z, ENNReal.ofReal (‖euclidSite (z - z0) x‖ ^ 2) ∂μ ≤ ENNReal.ofReal M₃ := by
      refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hRx z) 2)).trans ?_
      exact h3 _ μ (siteRadius zs x) b hb (continuous_siteRadius zs x).measurable (hr0 x)
        (htail x)
    have hm : AEStronglyMeasurable (fun z => ‖euclidSite (z - z0) x‖ ^ 2) μ :=
      ((continuous_siteRadius z0 x).pow 2).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg _) hm]
    exact ENNReal.toReal_le_of_le_ofReal hM₃ h8
  have hI0 : 0 ≤ ∫ z, ‖euclidSite (z - z0) x‖ ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  have hfin : eLpNorm (fun z => 1 + wallSite χ D ψ N v x z) q μ ≠ ⊤ := hmem.ne
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (le_trans hbound ?_)
  have h9 : (eLpNorm L q μ).toReal ≤ ((d : ℝ) + 1) + b * (K₀ * M₁ + R * M₂) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hLn
  have h10 : (((2*j : ℕ) + 1 : ℝ)^(j+1) + 2*j*((2*j : ℕ) + 1 : ℝ)^j*A*
      (1+∫ z, ‖euclidSite (z - z0) x‖ ^ 2 ∂μ)) ^ e ≤ Cb ^ e := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hI) (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left h9 two_pos.le) h10).trans ?_
  have h11 := Real.rpow_nonneg hCb0 e
  have h12 : 0 ≤ K₀ * M₁ + R * M₂ := by positivity
  have h13 : 0 ≤ (d : ℝ) + 1 := by positivity
  rw [hC]
  nlinarith [mul_nonneg hb0.le h11, mul_nonneg hb0.le h13]

/-- A function bounded by a small term and by site terms on tail events is small in Lp. -/
theorem sum_moment (Ct : ℝ) {ct : ℝ} (hct : 0 < ct) (k p : ℕ) (hp : p ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ι : Type) [Fintype ι] (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (r g : ι → Ω → ℝ) (b u G H₀ : ℝ)
      (e : ι → ℝ) (f : Ω → ℝ), 1 ≤ b → 0 ≤ u → 0 ≤ G → 0 ≤ H₀ → (∀ x, 0 ≤ e x) →
      AEStronglyMeasurable f μ →
      (∀ x, Measurable (r x)) → (∀ x z, 0 ≤ r x z) → (∀ x, Measurable (g x)) →
      (∀ x z, 0 ≤ g x z) →
      (∀ x v, 0 ≤ v → μ {z | v < r x z} ≤ ENNReal.ofReal (Ct * Real.exp (-ct * b * v^2))) →
      (∀ x, eLpNorm (fun z => 1 + g x z) ((27*p : ℕ) : ℝ≥0∞) μ ≤ ENNReal.ofReal G) →
      (∀ z, ‖f z‖ ≤ H₀ + ∑ x, e x * ({z | u < r x z}.indicator (fun _ => (1 : ℝ)) z *
        ((1 + r x z)^k * (1 + g x z)^9))) →
      eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal
        (H₀ + (∑ x, e x) * (M * Real.exp (-ct * b * u^2 / (3*p)) * G^9)) := by
  obtain ⟨M₄, hM₄, h4⟩ := tail_lp (Ct := Ct) hct k (3*p) (Nat.mul_ne_zero three_ne_zero hp)
  set s : ℝ := 1 / ((3*p : ℕ) : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  refine ⟨|Ct| ^ s * M₄, mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hM₄,
    fun ι _ Ω _ μ _ r g b u G H₀ e f hb hu hG hH₀ he hfm hr hr0 hg hg0 htail hgn hf => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set E := Real.exp (-ct * b * u^2 / (3*p)) with hE
  set Q := |Ct| ^ s * M₄ * E * G^9 with hQ
  have hQ0 : 0 ≤ Q := by
    have := Real.rpow_nonneg (abs_nonneg Ct) s
    have := Real.exp_nonneg (-ct * b * u^2 / (3*p))
    positivity
  have hterm : ∀ x, eLpNorm (fun z => {z | u < r x z}.indicator (fun _ => (1 : ℝ)) z *
      ((1 + r x z)^k * (1 + g x z)^9)) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal Q := by
    intro x
    have hF : MeasurableSet {z | u < r x z} := measurableSet_lt measurable_const (hr x)
    have m1 : AEStronglyMeasurable ({z | u < r x z}.indicator (fun _ => (1 : ℝ))) μ :=
      (measurable_const.indicator hF).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun z => (1 + r x z)^k) μ :=
      ((measurable_const.add (hr x)).pow_const k).aestronglyMeasurable
    have mg : AEStronglyMeasurable (fun z => 1 + g x z) μ :=
      (measurable_const.add (hg x)).aestronglyMeasurable
    have m3 : AEStronglyMeasurable (fun z => (1 + g x z)^9) μ :=
      ((measurable_const.add (hg x)).pow_const 9).aestronglyMeasurable
    have n1 : eLpNorm ({z | u < r x z}.indicator (fun _ => (1 : ℝ))) ((3*p : ℕ) : ℝ≥0∞) μ ≤
        ENNReal.ofReal (|Ct| ^ s * E) := by
      have h0 : ((3*p : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero three_ne_zero hp
      rw [eLpNorm_indicator_const hF.nullMeasurableSet h0 (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast, ← hs, enorm_one, one_mul]
      refine (ENNReal.rpow_le_rpow ((htail x u hu).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self Ct) (Real.exp_nonneg _)))) hs0).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) hs0,
        Real.mul_rpow (abs_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul, hE, hs]
      push_cast
      ring_nf
    have n2 : eLpNorm (fun z => (1 + r x z)^k) ((3*p : ℕ) : ℝ≥0∞) μ ≤ ENNReal.ofReal M₄ :=
      h4 Ω μ (r x) b hb (hr x) (hr0 x) (htail x)
    have n3 : eLpNorm (fun z => (1 + g x z)^9) ((3*p : ℕ) : ℝ≥0∞) μ ≤
        ENNReal.ofReal (G^9) := by
      rw [norm_pow_eq mg (fun z => add_nonneg zero_le_one (hg0 x z)) _ (by norm_num)]
      have h5 : ((3*p : ℕ) : ℝ≥0∞) * ((9 : ℕ) : ℝ≥0∞) = ((27*p : ℕ) : ℝ≥0∞) := by
        push_cast
        ring
      rw [h5, ENNReal.ofReal_pow hG]
      exact pow_le_pow_left' (hgn x) 9
    refine (norm_le_triple m1 m2 m3 p).trans ((mul_le_mul' n1 (mul_le_mul' n2 n3)).trans_eq ?_)
    have h6 := Real.rpow_nonneg (abs_nonneg Ct) s
    rw [← ENNReal.ofReal_mul hM₄, ← ENNReal.ofReal_mul (mul_nonneg h6 (Real.exp_nonneg _)), hQ]
    congr 1
    ring
  have hsum0 : 0 ≤ (∑ x, e x) * Q := mul_nonneg (Finset.sum_nonneg fun x _ => he x) hQ0
  refine (eLpNorm_mono_real hfm hf).trans (norm_le_add hp1 hH₀ hsum0
    (norm_le_const hp0 hH₀) ?_)
  rw [Finset.sum_mul]
  exact norm_le_sum _ hp1 (fun x _ => mul_nonneg (he x) hQ0) fun x _ =>
    norm_le_smul (he x) (hterm x)

end SigmaModel.ConditionalWallDerivatives
