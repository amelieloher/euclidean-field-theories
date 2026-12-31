module

public import SigmaModel.Proofs.Del.ResidualBridge.Disk
public import SigmaModel.Proofs.Stiff.WallLimit.Main
public import SigmaModel.Proofs.Grad.ResidualPoincare.Spin
public import SigmaModel.Proofs.Grad.ResidualPoincare.Cutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# DelResidualBridge: the Gaussian tail about the minimum (P2:L3771–3774)

The normalised wall limit at order zero identifies the residual law as the limit of the images
of the modified tangent laws. The uniform tails of these laws about the minimiser pass to the
limit on open events, because the truncated spin chart is uniformly Lipschitz.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.DiskRepresentation
open MeasureTheory Set Filter
open scoped Topology ENNReal RealInnerProductSpace

variable {g : Grid} {d : ℕ}

theorem isProbabilityMeasure_compactResidual {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e) :
    IsProbabilityMeasure (compactResidual D V) := by
  have h := integral_compactResidual_eq H (fun _ => 1)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  have h' : (compactResidual D V).real univ = 1 :=
    h.trans (div_self (regularFactor_pos H).ne')
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h'⟩

/-- Spins of the modified tangent laws converge to the residual law. -/
theorem tendsto_compactResidual (hd : 2 ≤ d) {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hchart : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2))
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hclose : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hunit : ∀ z, ∀ x, ‖D.q V E z x‖ = 1)
    (hconv : ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ)
    (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ)) :
    Tendsto (fun m => ∫ z, normalizedExtension F (D.q V E z) ∂euclidLaw D.b (D.WM V E m))
      atTop (𝓝 (∫ q, F q ∂compactResidual D V)) := by
  obtain ⟨area, harea, hwall⟩ := ConditionalWallLimit.proof d hd
  have hframe : D.localFrame V E V = E := by
    funext x u
    simp [ConditionalData.localFrame, transport, (hE x).2.2 u]
  have hfam : ∀ m, D.family V E (some m) V = D.WM V E m := fun m => by
    change D.WM V (D.localFrame V E V) m = D.WM V E m
    rw [hframe]
  have hlim : ∀ G : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart Set.univ) →
      Tendsto (fun m : ℕ =>
        ∫ z, normalizedExtension G (D.q V E z) * Real.exp (-D.b * D.WM V E m z)) atTop
        (𝓝 (area ^ Fintype.card g.X * ∫ q in chart D.tests.τ,
          G q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V
            ∂productUnif g.X (d+1))) := by
    intro G hG
    have h := hwall g D c B a csp M' p Cc ac Ch ch vh M Ader j hin hchart V hV E hE hclose
      hunit hconv G hG 0 (by norm_num) Fin.elim0 Fin.elim0
    simpa only [jet, iteratedFDeriv_zero_apply, CompactLocalCentres.normalizedExtension_coe,
      hframe, hfam] using h
  have hone : ∀ v : g.X → Amb (d+1), (∀ x, ‖v x‖ = 1) →
      normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ)) v = 1 := fun v hv => by
    have h0 : ∀ x, v x ≠ 0 := fun x h => by simpa [h] using hv x
    unfold normalizedExtension
    rw [dite_eq_left h0]
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ))) (ambientChart Set.univ) := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    unfold normalizedExtension
    rw [dite_eq_left hv.1]
  have h1 := hlim _ hsmooth
  simp only [fun z => hone _ (hunit z), one_mul] at h1
  have hpos := regularFactor_pos H
  have hfac : ∫ q in chart D.tests.τ,
      g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V ∂productUnif g.X (d+1) =
      g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V := rfl
  rw [hfac] at h1
  have h := (hlim F hF).div h1 (mul_pos (pow_pos harea _) hpos).ne'
  rw [mul_div_mul_left _ _ (pow_ne_zero _ harea.ne'), ← integral_compactResidual_eq H] at h
  refine h.congr' ?_
  obtain ⟨γ, N₀, _, hN₀⟩ := hconv
  filter_upwards [eventually_ge_atTop N₀] with m hm
  have hcont : Continuous (D.WM V E m) := by
    obtain ⟨_, hj, _⟩ := hN₀ m hm
    exact hj.1.continuous
  have hmeas : Measurable fun z => ENNReal.ofReal (Real.exp (-D.b * D.WM V E m z)) :=
    (Real.continuous_exp.comp (continuous_const.mul hcont)).measurable.ennreal_ofReal
  have hZ : 0 ≤ euclidPartition D.b (D.WM V E m) :=
    integral_nonneg fun _ => Real.exp_nonneg _
  rw [Pi.div_apply, euclidLaw, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hZ), smul_eq_mul, inv_mul_eq_div]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm (Real.exp _)]
  rfl

/-- **Gaussian concentration of the residual spins about the minimiser** (P2:L3771–3774). -/
theorem residual_tail (hd : 2 ≤ d) {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hchart : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2))
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hclose : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hτ1 : D.tests.τ < 1)
    {γ : ℝ} {N₀ : ℕ} (hγ : 0 < γ) (hconv : ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ)
    {zstar : EuclidCoords g.X d} (hz : ∀ x, ‖euclidSite zstar x‖ ≤ D.tests.τ/32)
    {CL cL K : ℝ} (hCL : 0 ≤ CL) (hK : 0 < K)
    (hlip : ∀ (T : Amb (d+1)) (e : Amb d →ₗᵢ[ℝ] Amb (d+1)), ‖T‖ = 1 → (∀ a, ⟪T, e a⟫ = 0) →
      ∀ z : Amb d, ∃ A : Amb d →L[ℝ] Amb (d+1),
        HasFDerivAt (fun y => spinAt T e (cutCoord D.trunc D.tests.τ y)) A z ∧
        ∀ v, ‖A v‖ ≤ K * ‖v‖)
    (htail : ∀ m ≥ N₀, IsProbabilityMeasure (euclidLaw D.b (D.WM V E m)) ∧
      ∀ x u, 0 ≤ u → euclidLaw D.b (D.WM V E m) {z | u < ‖euclidSite (z - zstar) x‖} ≤
        ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2)))
    (S : Config g.X (d+1))
    (hS : ∀ x, (S x : Amb (d+1)) = spinAt (D.pred V x) (E x) (euclidSite zstar x))
    (x : g.X) (u : ℝ) (hu : 0 ≤ u) :
    compactResidual D V {q | u < dist (q x) (S x)} ≤
      ENNReal.ofReal (CL * Real.exp (-(cL/K^2) * D.b * u^2)) := by
  have hτ : 0 < D.tests.τ := H.valid.2.2.2.2.1
  have hT : ∀ y, ‖D.pred V y‖ = 1 := fun y => (hE y).1
  choose eE heE using fun y => (hE y).2.1
  have hperp : ∀ y a, ⟪D.pred V y, eE y a⟫ = 0 := fun y a => by
    rw [← heE]
    exact (hE y).2.2 a
  have hcut : ∀ w : Amb d, ‖w‖ ≤ D.tests.τ/32 → cutCoord D.trunc D.tests.τ w = w := by
    intro w hw
    rw [cutCoord, D.trunc.one, one_smul]
    rw [div_le_iff₀ hτ]
    linarith
  have hunit : ∀ z, ∀ y, ‖D.q V E z y‖ = 1 := by
    intro z y
    have h := ConditionalConvexity.norm_cut_le D.trunc hτ (euclidSite z y)
    change ‖spinAt (D.pred V y) (E y) (cutCoord D.trunc D.tests.τ (euclidSite z y))‖ = 1
    rw [heE y]
    exact ConditionalWallLimit.norm_spinAt (eE y) (hT y) (hperp y) (h.trans (by linarith))
  have hq : ∀ z, ‖D.q V E z x - (S x : Amb (d+1))‖ ≤
      K * ‖euclidSite z x - euclidSite zstar x‖ := by
    intro z
    obtain hA := hlip (D.pred V x) (eE x) (hT x) (hperp x)
    choose A hA hAK using hA
    have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K)
      (f := fun y => spinAt (D.pred V x) (eE x) (cutCoord D.trunc D.tests.τ y)) (f' := A)
      (fun y _ => (hA y).hasFDerivWithinAt)
      (fun y _ => ContinuousLinearMap.opNorm_le_bound _ hK.le (hAK y))
      (mem_univ (euclidSite zstar x)) (mem_univ (euclidSite z x))
    rw [hcut _ (hz x)] at h
    rw [hS x, heE x]
    change ‖spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x)) - _‖ ≤ _
    rw [heE x]
    exact h
  set F : ℕ → Config g.X (d+1) → ℝ := fun n q =>
    Real.smoothTransition (n * (‖(q x : Amb (d+1)) - S x‖^2 - u^2)) with hFdef
  have hFs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (F n)) (ambientChart Set.univ) := by
    intro n v hv
    have hU : IsOpen (ambientChart (Set.univ : Set (Config g.X (d+1)))) :=
      CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : g.X → Amb (d+1) =>
        Real.smoothTransition (n * (‖hat (w x) - S x‖^2 - u^2))) v :=
      Real.smoothTransition.contDiffAt.comp v (contDiffAt_const.mul
        ((((GradResidualPoincare.contDiffAt_hat_apply hv.1 x).sub contDiffAt_const).norm_sq
          ℝ).sub contDiffAt_const))
    refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hv] with w hw
    unfold normalizedExtension
    rw [dite_eq_left hw.1]
    rfl
  set bound := CL * Real.exp (-(cL/K^2) * D.b * u^2) with hbound
  have hbound0 : 0 ≤ bound := mul_nonneg hCL (Real.exp_nonneg _)
  have hle : ∀ n, ∫ q, F n q ∂compactResidual D V ≤ bound := by
    intro n
    refine le_of_tendsto (tendsto_compactResidual hd hin hchart hV H hE hclose hunit
      ⟨γ, N₀, hγ, hconv⟩ (F n) (hFs n)) ?_
    filter_upwards [eventually_ge_atTop N₀] with m hm
    obtain ⟨hprob, ht⟩ := htail m hm
    set A : Set (EuclidCoords g.X d) := {z | u/K < ‖euclidSite (z - zstar) x‖} with hA
    have hAm : MeasurableSet A := by
      have hc : Continuous (fun z : EuclidCoords g.X d => euclidSite (z - zstar) x) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
          (continuous_apply (x, k)).comp (continuous_id.sub continuous_const))
      exact (isOpen_lt continuous_const hc.norm).measurableSet
    have h1 : ∫ z, normalizedExtension (F n) (D.q V E z) ∂euclidLaw D.b (D.WM V E m) ≤
        ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂euclidLaw D.b (D.WM V E m) := by
      have hval : ∀ z, normalizedExtension (F n) (D.q V E z) =
          Real.smoothTransition (n * (‖D.q V E z x - S x‖^2 - u^2)) := fun z => by
        let q : Config g.X (d+1) := fun y => ⟨D.q V E z y, by simpa using hunit z y⟩
        exact CompactLocalCentres.normalizedExtension_coe (F n) q
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
        ((integrable_const _).indicator hAm) (Filter.Eventually.of_forall fun z => ?_)
      · change 0 ≤ normalizedExtension (F n) (D.q V E z)
        rw [hval]
        exact Real.smoothTransition.nonneg _
      · dsimp only
        rw [hval]
        by_cases hz' : z ∈ A
        · rw [indicator_of_mem hz']
          exact Real.smoothTransition.le_one _
        · rw [indicator_of_notMem hz']
          refine le_of_eq (Real.smoothTransition.zero_of_nonpos ?_)
          have h2 : ‖euclidSite (z - zstar) x‖ ≤ u/K := not_lt.mp hz'
          have h3 : ‖D.q V E z x - S x‖ ≤ u := by
            refine (hq z).trans ?_
            rw [mul_comm, ← le_div_iff₀ hK]
            exact h2
          have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    refine h1.trans ?_
    rw [integral_indicator_const _ hAm, smul_eq_mul, mul_one, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hbound0 ((ht x (u/K) (div_nonneg hu hK.le)).trans
      (le_of_eq ?_))
    rw [hbound, div_pow]
    congr 3
    ring
  have hprob := isProbabilityMeasure_compactResidual H
  set A : Set (Config g.X (d+1)) := {q | u < dist (q x) (S x)} with hA
  have hdist : ∀ q : Config g.X (d+1), dist (q x) (S x) = ‖(q x : Amb (d+1)) - S x‖ := fun q => by
    rw [Subtype.dist_eq, dist_eq_norm]
  have hcont : Continuous fun q : Config g.X (d+1) => ‖(q x : Amb (d+1)) - S x‖ :=
    ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
  have hAm : MeasurableSet A := by
    have : A = {q | u < ‖(q x : Amb (d+1)) - S x‖} := by
      ext q
      simp only [hA, mem_ofPred_eq, hdist]
    rw [this]
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hlim : Tendsto (fun n => ∫ q, F n q ∂compactResidual D V) atTop
      (𝓝 (∫ q, A.indicator (fun _ => (1 : ℝ)) q ∂compactResidual D V)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => Filter.Eventually.of_forall fun q => ?_)
      (Filter.Eventually.of_forall fun q => ?_)
    · exact (Real.smoothTransition.continuous.comp (continuous_const.mul
        ((hcont.pow 2).sub continuous_const))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · by_cases hq : q ∈ A
      · rw [indicator_of_mem hq]
        have h1 : u < ‖(q x : Amb (d+1)) - S x‖ := hdist q ▸ hq
        have h2 : 0 < ‖(q x : Amb (d+1)) - S x‖^2 - u^2 :=
          sub_pos.mpr (pow_lt_pow_left₀ h1 hu two_ne_zero)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h2).eventually_ge_atTop 1]
          with n hn
        exact (Real.smoothTransition.one_of_one_le hn).symm
      · rw [indicator_of_notMem hq]
        have h1 : ‖(q x : Amb (d+1)) - S x‖ ≤ u := not_lt.mp (hdist q ▸ hq)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        refine tendsto_const_nhds.congr fun n => ?_
        exact (Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))).symm
  have h := le_of_tendsto' hlim hle
  rw [integral_indicator_const _ hAm, smul_eq_mul, mul_one, measureReal_def] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hbound0).mpr h

end SigmaModel.DelResidualBridge
