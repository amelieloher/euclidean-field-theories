module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.KTorus.Symmetry
import Phi44.Proofs.S1314.KTorus.CorrelationDerivative
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.BrownianL2
import Phi44.Proofs.S1314.TorusRev.Infra.HelfferSjostrand.Form
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The kernel mass bound of paper line 4537 via midpoint convexity of the
autocorrelation of the spin sum. -/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Phi44.Proofs.KTorus

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

private theorem derivativeAtZero_le_of_midpoint {C : ℝ → ℝ} {a b t : ℝ} (ht : 0 < t)
    (hm : ∀ s ≥ 0, ∀ h ≥ 0, C (s + h) + C (s + h) ≤ C s + C (s + h + h))
    (h₀ : HasDerivWithinAt C a (Ici 0) 0) (ht' : HasDerivWithinAt C b (Ici 0) t) :
    a ≤ b := by
  let d (n : ℕ) := t / ((n : ℝ) + 1)
  have hdpos (n : ℕ) : 0 < d n := by positivity
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have hseq (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => s + d n) atTop (𝓝[Ici 0 \ {s}] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [add_zero] using hd.const_add s, Eventually.of_forall fun n => ?_⟩
    refine ⟨add_nonneg hs (hdpos n).le, ?_⟩
    change s + d n ≠ s
    exact (lt_add_of_pos_right s (hdpos n)).ne'
  have ha := (hasDerivWithinAt_iff_tendsto_slope.1 h₀).comp (hseq 0 le_rfl)
  have hb := (hasDerivWithinAt_iff_tendsto_slope.1 ht').comp (hseq t ht.le)
  refine le_of_tendsto_of_tendsto' ha hb fun n => ?_
  have hdiff (j : ℕ) : C (d n) - C 0 ≤ C ((j : ℝ) * d n + d n) - C ((j : ℝ) * d n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hm ((j : ℝ) * d n) (by positivity) (d n) (hdpos n).le
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, h]
  have he : ((n.succ : ℕ) : ℝ) * d n = t := by
    dsimp [d]
    rw [Nat.cast_succ]
    field_simp
  have h := hdiff n.succ
  rw [he] at h
  simp only [Function.comp_apply, slope_def_field, zero_add, sub_zero, add_sub_cancel_left]
  exact div_le_div_of_nonneg_right h (hdpos n).le

private theorem torus_semigroup_pair
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {f h : TorusE L → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hf₂ : MemLp f 2 (HelfferSjostrand.gibbs (torusPot L m g)))
    (hh₂ : MemLp h 2 (HelfferSjostrand.gibbs (torusPot L m g))) (t : ℝ≥0) :
    (⟪hf₂.toLp f, gradientBrownianL2 (torusPot L m g) (contDiff_torusPot m g)
      (-m) (torusPot_hess m g hg.le) (integrable_exp_neg_torusPot m g hg) t (hh₂.toLp h)⟫ : ℝ) =
      ∫ ω, f (WithLp.toLp 2 (φ 0 ω)) * h (WithLp.toLp 2 (φ t ω)) ∂P := by
  let Ψ := torusPot L m g
  let H := contDiff_torusPot (L := L) m g
  let K := torusPot_hess (L := L) m g hg.le
  let hZ := integrable_exp_neg_torusPot (L := L) m g hg
  let ν := HelfferSjostrand.gibbs Ψ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hZ
  let W := Wiener.wienerMeasure (TorusSite L)
  let Z (ω : Ω) : TorusE L × Wiener.WienerPath (TorusSite L) :=
    (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)
  let X (z : TorusE L × Wiener.WienerPath (TorusSite L)) :=
    gradientDiffusionPath Ψ H (-m) K z.1 (Real.sqrt 2 • z.2) t
  have hZm : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hsol)
  have hZlaw : HasLaw Z (ν.prod W) P := ⟨hZm, by
    rw [show P.map Z = _ from map_initial_driverPath hsol, ← gibbs_torusPot m g]⟩
  have hX : Continuous X :=
    (continuous_gradientDiffusionPath_eval Ψ H (-m) K t).comp
      (continuous_fst.prodMk ((continuous_const_smul (Real.sqrt 2)).comp continuous_snd))
  have he : X ∘ Z =ᵐ[P] fun ω => WithLp.toLp 2 (φ t ω) := by
    filter_upwards [hsol.continuous] with ω hw
    exact (toLp_eq_gradientDiffusionPath (m := m) hg.le hw t).symm
  have hLaw (r : ℝ) (hr : 0 ≤ r) : HasLaw (fun ω => WithLp.toLp 2 (φ r ω)) ν P :=
    HasLaw.fun_comp ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable, (gibbs_torusPot m g).symm⟩
      ((hstation L m g hg Ω P ξ φ hsol).1 r hr)
  let A (z : TorusE L × Wiener.WienerPath (TorusSite L)) := f z.1 * h (X z)
  have hAm : Measurable A := (hf.comp measurable_fst).mul (hh.comp hX.measurable)
  have hAeq : A ∘ Z =ᵐ[P] fun ω =>
      f (WithLp.toLp 2 (φ 0 ω)) * h (WithLp.toLp 2 (φ t ω)) := by
    filter_upwards [he] with ω hw
    exact congrArg (fun z => f (WithLp.toLp 2 (φ 0 ω)) * h z) hw
  have hA : Integrable A (ν.prod W) := by
    rw [← hZlaw.map_eq, integrable_map_measure hAm.aestronglyMeasurable hZm]
    apply (((hLaw 0 le_rfl).memLp_comp hf₂).integrable_mul ((hLaw t t.2).memLp_comp hh₂)).congr
    filter_upwards [hAeq] with ω hw
    exact (Pi.mul_apply ..).trans hw.symm
  rw [← integral_congr_ae hAeq, hZlaw.integral_comp hA.aestronglyMeasurable, integral_prod A hA]
  have hp := gradientBrownianL2_apply_ae Ψ H (-m) K hZ t hh₂.coeFn_toLp
  rw [HelfferSjostrand.inner_eq_integral_of_ae hf₂.coeFn_toLp (hp.mono fun _ hx => hx.2)]
  apply integral_congr_ae
  filter_upwards with a
  change _ = ∫ w, f a * h (X (a, w)) ∂W
  have hm : AEMeasurable (fun w => X (a, w)) W :=
    (hX.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  rw [Real.inner_apply, integral_const_mul, gradientBrownianKernel_apply,
    integral_map hm hh.aestronglyMeasurable]

private theorem semigroup_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ≥0 → E →L[ℝ] E)
    (hadd : ∀ a b, T (a + b) = (T a).comp (T b))
    (hsymm : ∀ a, (T a).toLinearMap.IsSymmetric) (u : E) (s d : ℝ≥0) :
    ⟪u, T (s + d) u⟫ + ⟪u, T (s + d) u⟫ ≤ ⟪u, T s u⟫ + ⟪u, T (s + d + d) u⟫ := by
  let a := s / 2
  let b := s / 2 + d
  have ha : a + a = s := by dsimp [a]; ring
  have hab : a + b = s + d := by dsimp [a, b]; ring
  have hb : b + b = s + d + d := by dsimp [b]; ring
  have h (x y : ℝ≥0) : (⟪u, T (x + y) u⟫ : ℝ) = ⟪T x u, T y u⟫ := by
    rw [hadd, ContinuousLinearMap.comp_apply]
    exact (hsymm x u (T y u)).symm
  have h₁ := h a a
  have h₂ := h a b
  have h₃ := h b b
  rw [ha] at h₁
  rw [hab] at h₂
  rw [hb] at h₃
  rw [h₁, h₂, h₃]
  have H : 0 ≤ ⟪T a u - T b u, T a u - T b u⟫ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (T a u) (T b u)] at H
  linarith only [H]

/-- The nonnegative torus kernel has total mass at most one. -/
theorem sum_torusDynKernel_le_one
    (hstation : TorusLangevinStationaryReversible.Stmt) (hunique : TorusLangevinUniqueLaw.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hzero : ∀ x : TorusSite L, torusDynKernel φ P 0 x = if x = 0 then 1 else 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ∑ x, torusDynKernel φ P t x ≤ 1 := by
  have hsum₀ : (∑ x, torusDynKernel φ P 0 x) = 1 := by simp only [hzero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rcases ht.eq_or_lt with rfl | ht
  · rw [hsum₀]
  let Ψ := torusPot L m g
  let ν := HelfferSjostrand.gibbs Ψ
  let f (z : TorusE L) := ∑ x, z x
  let C (s : ℝ) :=
    ∫ ω, (∑ y : TorusSite L, φ 0 ω y) * (∑ x : TorusSite L, φ s ω x) ∂P
  let N := (Fintype.card (TorusSite L) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hf : Continuous f := continuous_finsetSum _ fun x _ =>
    PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x
  have hSpin (x : TorusSite L) : MemLp (fun z : TorusField L => z x) 2 (torusGibbs L m g) := by
    simpa only [pow_one] using
      S12Exist.torusPower_memLp m g hg (Bridge.torus_density (L := L) m g hg) x 1
  have hf₂ : MemLp f 2 ν := by
    rw [show ν = _ from gibbs_torusPot m g,
      memLp_map_measure_iff hf.aestronglyMeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
    exact memLp_finsetSum _ fun x _ => hSpin x
  let T := gradientBrownianL2 Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le)
    (integrable_exp_neg_torusPot m g hg)
  let u := hf₂.toLp f
  have hC (s : ℝ) (hs : 0 ≤ s) : (⟪u, T s.toNNReal u⟫ : ℝ) = C s := by
    have H := torus_semigroup_pair hstation hg hsol hf.measurable hf.measurable hf₂ hf₂ s.toNNReal
    rwa [Real.coe_toNNReal _ hs] at H
  have hmid (s : ℝ) (hs : 0 ≤ s) (d : ℝ) (hd : 0 ≤ d) :
      C (s + d) + C (s + d) ≤ C s + C (s + d + d) := by
    have H := semigroup_midpoint T
      (gradientBrownianL2_add Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le)
        (integrable_exp_neg_torusPot m g hg))
      (gradientBrownianL2_isSymmetric Ψ (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le)
        (integrable_exp_neg_torusPot m g hg))
      u s.toNNReal d.toNNReal
    rw [← Real.toNNReal_add hs hd, ← Real.toNNReal_add (add_nonneg hs hd) hd,
      hC _ hs, hC _ (add_nonneg hs hd), hC _ (add_nonneg (add_nonneg hs hd) hd)] at H
    exact H
  have hCsum (s : ℝ) (hs : 0 ≤ s) :
      C s = N * ∑ x : TorusSite L, torusDynCorrelation φ P s x := by
    let B (y x : TorusSite L) := ∫ ω, φ 0 ω y * φ s ω x ∂P
    have hLaw := (hstation L m g hg Ω P ξ φ hsol).1
    have hi (y x : TorusSite L) : Integrable (fun ω => φ 0 ω y * φ s ω x) P := by
      exact (((hLaw 0 le_rfl).memLp_comp (hSpin y)).integrable_mul
        ((hLaw s hs).memLp_comp (hSpin x))).congr (ae_of_all _ fun _ => Pi.mul_apply ..)
    have hExpand : C s = ∑ y, ∑ x, B y x := by
      unfold C
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun x _ => hi y x)]
      exact Finset.sum_congr rfl fun y _ => integral_finsetSum _ fun x _ => hi y x
    rw [hExpand]
    have hrow (y : TorusSite L) : ∑ x, B y x = ∑ x, torusDynCorrelation φ P s x := by
      refine Fintype.sum_equiv (Equiv.addRight y).symm _ _ fun x => ?_
      let z := (Equiv.addRight y).symm x
      have hz : z + y = x := (Equiv.addRight y).apply_symm_apply x
      change B y x = torusDynCorrelation φ P s z
      simpa only [B, torusDynCorrelation, zero_add, hz] using
        torusSpinPair_shift hunique hg hsol hstation hs y 0 z
    simp only [hrow, Finset.sum_const, nsmul_eq_mul, N, Finset.card_univ]
  have hD (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt C (N * ∑ x : TorusSite L, -torusDynKernel φ P s x) (Ici 0) s := by
    have hd (x : TorusSite L) := torusCorrelation_hasDerivWithinAt hstation hg hsol s hs x
    have he (x : TorusSite L) : (∫ ω, φ 0 ω 0 * torusLangevinDrift L m g (φ s ω) x ∂P) =
        -torusDynKernel φ P s x := by
      rw [torusDynKernel, (hd x).derivWithin (uniqueDiffOn_Ici 0 s hs), neg_neg]
    have hp (x : TorusSite L) := he x ▸ hd x
    have hsD := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun x _ => hp x).const_mul N
    exact hsD.congr (fun r hr => hCsum r hr) (hCsum s hs)
  have H := derivativeAtZero_le_of_midpoint ht hmid (hD 0 le_rfl) (hD t ht.le)
  simp only [Finset.sum_neg_distrib, hsum₀, mul_neg, neg_le_neg_iff] at H
  exact le_of_mul_le_mul_left H hN

end Phi44.Proofs.KTorus
