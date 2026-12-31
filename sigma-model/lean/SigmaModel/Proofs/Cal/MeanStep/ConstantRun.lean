module

public import SigmaModel.Proofs.Cal.ScalarLong.Test
public import SigmaModel.Proofs.Cal.MeanStep.BlockMean
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The reverse run from a constant configuration, for CalRatioBound, P2:L5011–5021
The mean of the average over all sites of one level, under the run started at a constant field,
gives the alignment mean of every root and every alignment. One step changes it by at most the
step error of the parent or of the signed prediction.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.CalRatioBound

open Compact Stiff Cal CalScalarLong

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Cal.Rules}

/-- The mean of the spins of one level over all its sites. -/
@[expose] noncomputable def levelAverage (hs : s.Valid) (j : Fin (s.J+1)) (v : Run s true) :
    Amb s.n :=
  letI := s.levelNeZero hs true j
  (Fintype.card (s.LevelSite true j) : ℝ)⁻¹ • ∑ x, (v.v j x : Amb s.n)

/-- The mean of the level average under the run started at the constant field `e`. -/
@[expose] noncomputable def meanSpin (E : Reference D true) (w : Fin (s.J+1)) (e : Sph s.n)
    (j : Fin (s.J+1)) : Amb s.n :=
  ∫ v, levelAverage hs j v ∂E.givenV w (fun _ => e)

/-- The descendants of the sites of a coarser level partition the finer level. -/
theorem sum_descendants {G : Type*} [AddCommMonoid G] {j w : Fin (s.J+1)}
    (g : s.LevelSite true j → G) :
    letI := s.levelNeZero hs true j
    letI := s.levelNeZero hs true w
    ∑ y, ∑ x ∈ descendants s hs true j w {y}, g x = ∑ x, g x := by
  have := s.levelNeZero hs true j
  have := s.levelNeZero hs true w
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := Cal.ancestor s true j w) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]

/-- Averaging the descendant averages over all sites of the coarser level gives the average of
all sites. -/
theorem average_descendants {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j w : Fin (s.J+1)} (hjw : j ≤ w) (f : s.LevelSite true j → F) :
    letI := s.levelNeZero hs true j
    letI := s.levelNeZero hs true w
    (Fintype.card (s.LevelSite true w) : ℝ)⁻¹ • ∑ y, Cal.average s hs true j w f y =
      (Fintype.card (s.LevelSite true j) : ℝ)⁻¹ • ∑ x, f x := by
  have := s.levelNeZero hs true j
  have := s.levelNeZero hs true w
  set c : ℕ := (s.L ^ (w.val - j.val)) ^ 2 with hc
  have hcard : Fintype.card (s.LevelSite true j) = Fintype.card (s.LevelSite true w) * c := by
    have h := sum_descendants (hs := hs) (j := j) (w := w) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_descendants hjw, ← hc,
      Finset.card_univ] at h
    exact h.symm
  have havg (y : s.LevelSite true w) : Cal.average s hs true j w f y =
      (c : ℝ)⁻¹ • ∑ x ∈ descendants s hs true j w {y}, f x := by
    unfold Cal.average
    dsimp only
    rw [card_descendants hjw]
  simp only [havg]
  rw [← Finset.smul_sum, sum_descendants, smul_smul, hcard, Nat.cast_mul, mul_inv]

theorem measurable_levelAverage (j : Fin (s.J+1)) :
    Measurable (levelAverage (s := s) hs j) := by
  have := s.levelNeZero hs true j
  unfold levelAverage
  refine (continuous_const_smul _).measurable.comp (Finset.measurable_sum _ fun x _ => ?_)
  exact (measurable_spin j x).comp (measurable_level j)

theorem norm_levelAverage_le (j : Fin (s.J+1)) (v : Run s true) :
    ‖levelAverage hs j v‖ ≤ 1 := by
  have := s.levelNeZero hs true j
  unfold levelAverage
  rw [norm_smul, norm_inv, RCLike.norm_natCast]
  have h : ‖∑ x, (v.v j x : Amb s.n)‖ ≤ Fintype.card (s.LevelSite true j) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem integrable_levelAverage (j : Fin (s.J+1)) (μ : Measure (Run s true))
    [IsFiniteMeasure μ] : Integrable (levelAverage (s := s) hs j) μ :=
  Integrable.of_bound (measurable_levelAverage j).aestronglyMeasurable 1
    (ae_of_all _ fun v => norm_levelAverage_le j v)

/-- At the start level the run is the constant field. -/
theorem meanSpin_self (hr : r.Valid) (hE : E.Valid r) (w : Fin (s.J+1)) (e : Sph s.n) :
    meanSpin E w e w = (e : Amb s.n) := by
  have := s.levelNeZero hs true w
  have := isMarkov_givenV hE w
  have h : ∀ᵐ v ∂E.givenV w (fun _ => e), levelAverage hs w v = (e : Amb s.n) := by
    filter_upwards [given_level hE w (support_const hr hE w e)] with v hv
    unfold levelAverage
    rw [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  unfold meanSpin
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- The mean of the average to a site of the start level does not depend on the site, and is
the mean of the level average. -/
theorem average_eq_meanSpin (hr : r.Valid) (hE : E.Valid r) (hsup : StepSupport E r)
    (k : Fin s.J) (w : Fin (s.J+1)) (hw : k.succ ≤ w) (e : Sph s.n)
    (y : s.LevelSite true w) :
    ∫ v, average s hs true k.castSucc w (fun x => (v.v k.castSucc x : Amb s.n)) y
        ∂E.givenV w (fun _ => e) = meanSpin E w e k.castSucc := by
  have := s.levelNeZero hs true w
  have := s.levelNeZero hs true k.castSucc
  have := isMarkov_givenV hE w
  have htest (y : s.LevelSite true w) : testF E (fun _ => 0) k w y (fun _ => e) =
      ∫ v, average s hs true k.castSucc w (fun x => (v.v k.castSucc x : Amb s.n)) y
        ∂E.givenV w (fun _ => e) := by
    unfold testF meanDefect
    simp only [zero_smul, sub_zero]
  have hinv (y' : s.LevelSite true w) :
      testF E (fun _ => 0) k w y' (fun _ => e) = testF E (fun _ => 0) k w y (fun _ => e) := by
    have h := testF_shift hE hsup k (z := fun _ => 0) (by norm_num) w hw y (y' - y) _
      (support_const hr hE w e)
    have h1 : shiftEquiv s.n (y' - y) (fun _ : s.LevelSite true w => e) = fun _ => e := by
      rw [shiftEquiv_eq]
    rwa [add_sub_cancel, h1] at h
  have hkw : k.castSucc ≤ w := (Fin.castSucc_lt_succ (i := k)).le.trans hw
  have hint (y : s.LevelSite true w) : Integrable (fun v : Run s true =>
      average s hs true k.castSucc w (fun x => (v.v k.castSucc x : Amb s.n)) y)
      (E.givenV w fun _ => e) :=
    Integrable.of_bound
      ((measurable_average_spin _ _ y).comp (measurable_level _)).aestronglyMeasurable 1
      (ae_of_all _ fun v => norm_average_spin _ _ _ y)
  have h : meanSpin E w e k.castSucc = (Fintype.card (s.LevelSite true w) : ℝ)⁻¹ •
      ∑ y', testF E (fun _ => 0) k w y' (fun _ => e) := by
    simp only [htest]
    rw [← integral_finsetSum _ fun y _ => hint y, ← integral_smul]
    unfold meanSpin
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    exact (average_descendants (hs := hs) hkw _).symm
  rw [h, ← htest]
  simp only [hinv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem alignMean_eq (hr : r.Valid) (hE : E.Valid r) (hsup : StepSupport E r)
    (k : Fin s.J) (w : Fin (s.J+1)) (hw : k.succ ≤ w) (e : Sph s.n)
    (y : s.LevelSite true w) :
    alignMean E k.castSucc w e y = ⟪(e : Amb s.n), meanSpin E w e k.castSucc⟫ := by
  unfold alignMean
  rw [average_eq_meanSpin hr hE hsup k w hw e y]

/-- The aligned part of the mean does not depend on the alignment. -/
theorem inner_meanSpin_eq (hr : r.Valid) (hE : E.Valid r) (hsup : StepSupport E r)
    (k : Fin s.J) (w : Fin (s.J+1)) (hw : k.succ ≤ w) (e e' : Sph s.n) :
    ⟪(e' : Amb s.n), meanSpin E w e' k.castSucc⟫ =
      ⟪(e : Amb s.n), meanSpin E w e k.castSucc⟫ := by
  have := s.levelNeZero hs true w
  let g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n := (ℝ ∙ ((e : Amb s.n) - e'))ᗮ.reflection
  have hg : g e = (e' : Amb s.n) := by
    refine Submodule.reflection_sub ?_
    rw [norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere e']
  have hconst : rotConfig g (fun _ : s.LevelSite true w => e) = fun _ => e' := by
    funext x
    exact Subtype.ext hg
  obtain ⟨y⟩ : Nonempty (s.LevelSite true w) := ⟨(0, 0)⟩
  have htest (e : Sph s.n) : testF E (fun _ => 0) k w y (fun _ => e) =
      meanSpin E w e k.castSucc := by
    rw [← average_eq_meanSpin hr hE hsup k w hw e y]
    unfold testF meanDefect
    simp only [zero_smul, sub_zero]
  have h := testF_rot hE hsup k (z := fun _ => 0) (by norm_num) g w hw y _
    (support_const hr hE w e)
  rw [hconst, htest, htest] at h
  rw [h, ← hg]
  exact g.inner_map_map _ _

/-- The fine field of a step has the law of one reverse step from the coarse field. -/
theorem integral_step (hr : r.Valid) (hE : E.Valid r) (hsup : StepSupport E r)
    (k : Fin s.J) (w : Fin (s.J+1)) (hw : k.succ ≤ w) (e : Sph s.n)
    (x : s.LevelSite true k.castSucc) :
    ∫ v, (v.v k.castSucc x : Amb s.n) ∂E.givenV w (fun _ => e) =
      ∫ v, (∫ q, (q x : Amb s.n) ∂stepK E k (v.v k.succ)) ∂E.givenV w (fun _ => e) := by
  have := isMarkov_givenV hE w
  have := isMarkov_givenV hE k.succ
  have := isMarkov_steps hE k
  set V : Level s true w := fun _ => e with hVdef
  have hV : V ∈ levelSupport D r.t true w := support_const hr hE w e
  have hpre := measurable_prefix (s := s) k.succ
  let ev : Prefix s true k.succ → Level s true k.castSucc := fun p =>
    p.2 ⟨k.castSucc, (Fin.castSucc_lt_succ (i := k)).le⟩
  have hev : Measurable ev := (measurable_pi_apply _).comp measurable_snd
  set ν := (E.givenV w V).map (Run.v k.succ) with hν
  have hνsup : ∀ᵐ U ∂ν, U ∈ levelSupport D r.t true k.succ := by
    have hc : IsClosed (levelSupport D r.t true k.succ) := by
      unfold levelSupport
      exact isClosed_closure
    rw [hν]
    exact (ae_map_iff (measurable_level _).aemeasurable hc.measurableSet).2
      ((hE.2.2.2.2.2.1.2.2.2.1 w V hV).mono fun v hv => hv.2 _ hw)
  have h := given_prefix hE hsup k.succ w hw hV
  have hlaw : (E.givenV w V).map (Run.v k.castSucc) = stepK E k ∘ₘ ν := by
    have e1 : (E.givenV w V).map (Run.v k.castSucc) =
        ((E.givenV w V).map (Run.prefix k.succ)).map ev :=
      (Measure.map_map hev hpre).symm
    have h2 : (((E.givenV k.succ).map (Run.prefix k.succ)).map ev) =ᵐ[ν] stepK E k := by
      refine hνsup.mono fun U hU => ?_
      rw [Kernel.map_apply _ hev, Kernel.map_apply _ hpre, Measure.map_map hev hpre]
      exact given_map_fine hE hsup k hU
    rw [e1, h, Measure.map_comp _ _ hev, Measure.bind_congr_right h2]
  have hf := measurable_spin (s := s) k.castSucc x
  have hfb : ∀ q : Level s true k.castSucc, ‖(q x : Amb s.n)‖ ≤ 1 := fun q =>
    (norm_eq_of_mem_sphere (q x)).le
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_level _).aemeasurable).2 inferInstance
  have hint : Integrable (fun q : Level s true k.castSucc => (q x : Amb s.n))
      (stepK E k ∘ₘ ν) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hfb)
  have hG : StronglyMeasurable fun U => ∫ q, (q x : Amb s.n) ∂stepK E k U :=
    hf.stronglyMeasurable.integral_kernel
  rw [← integral_map (measurable_level k.castSucc).aemeasurable hf.aestronglyMeasurable, hlaw,
    integral_comp_measure _ _ hint, hν,
    integral_map (measurable_level k.succ).aemeasurable hG.aestronglyMeasurable]

/-- Level averages of two fields differ in mean by at most the largest sitewise bound. -/
theorem norm_integral_average_sub {Ω X F : Type*} [MeasurableSpace Ω] [Fintype X] [Nonempty X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω) (f g : Ω → X → F) (B : ℝ)
    (hf : ∀ x, Integrable (fun v => f v x) μ) (hg : ∀ x, Integrable (fun v => g v x) μ)
    (h : ∀ x, ∫ v, ‖f v x - g v x‖ ∂μ ≤ B) :
    ‖(∫ v, (Fintype.card X : ℝ)⁻¹ • ∑ x, f v x ∂μ) -
      ∫ v, (Fintype.card X : ℝ)⁻¹ • ∑ x, g v x ∂μ‖ ≤ B := by
  have h1 (u : Ω → X → F) (hu : ∀ x, Integrable (fun v => u v x) μ) :
      ∫ v, (Fintype.card X : ℝ)⁻¹ • ∑ x, u v x ∂μ =
        (Fintype.card X : ℝ)⁻¹ • ∑ x, ∫ v, u v x ∂μ := by
    rw [integral_smul, integral_finsetSum _ fun x _ => hu x]
  rw [h1 f hf, h1 g hg, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
    RCLike.norm_natCast]
  have h2 : ‖∑ x, ((∫ v, f v x ∂μ) - ∫ v, g v x ∂μ)‖ ≤ Fintype.card X * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => B) fun x _ => ?_).trans (le_of_eq ?_)
    · rw [← integral_sub (hf x) (hg x)]
      exact (norm_integral_le_integral_norm _).trans (h x)
    · simp
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- One step of the mean, from the distance of the fine spins to their parents. -/
theorem meanSpin_step_parent (hE : E.Valid r) (k : Fin s.J) (w : Fin (s.J+1)) (e : Sph s.n)
    (B : ℝ)
    (h : ∀ x : (s.grid hs true k).X,
      ∫ v, ‖(v.v k.castSucc x : Amb s.n) - (v.v k.succ ((s.grid hs true k).index x) : Amb s.n)‖
        ∂E.givenV w (fun _ => e) ≤ B) :
    ‖meanSpin E w e k.castSucc - meanSpin E w e k.succ‖ ≤ B := by
  have := s.levelNeZero hs true k.castSucc
  have := s.levelNeZero hs true k.succ
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  have := isMarkov_givenV hE w
  have hsp (j : Fin (s.J+1)) (x : s.LevelSite true j) :
      Integrable (fun v : Run s true => (v.v j x : Amb s.n)) (E.givenV w fun _ => e) :=
    Integrable.of_bound ((measurable_spin j x).comp (measurable_level j)).aestronglyMeasurable
      1 (ae_of_all _ fun v => (norm_eq_of_mem_sphere _).le)
  have h2 : meanSpin E w e k.succ = ∫ v,
      (Fintype.card (s.grid hs true k).X : ℝ)⁻¹ •
        ∑ x, (v.v k.succ ((s.grid hs true k).index x) : Amb s.n)
      ∂E.givenV w (fun _ => e) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    exact (average_index hE k (fun y => (v.v k.succ y : Amb s.n))).symm
  rw [h2]
  exact norm_integral_average_sub (X := (s.grid hs true k).X) (E.givenV w fun _ => e)
    (fun v x => (v.v k.castSucc x : Amb s.n))
    (fun v x => (v.v k.succ ((s.grid hs true k).index x) : Amb s.n)) B
    (fun x => hsp k.castSucc x) (fun x => hsp k.succ _) h

/-- One step of the mean, from the error of the signed prediction. -/
theorem meanSpin_step_predict (hr : r.Valid) (hE : E.Valid r) (hsup : StepSupport E r)
    (k : Fin s.J) (w : Fin (s.J+1)) (hw : k.succ ≤ w) (e : Sph s.n) (B : ℝ)
    (h : ∀ x : (s.grid hs true k).X,
      ∫ v, ‖(∫ q, (q x : Amb s.n) ∂E.reverse.steps k (v.v k.succ)) -
          (s.grid hs true k).predict r.φ (D.incoming true k).K (v.v k.succ) x‖
        ∂E.givenV w (fun _ => e) ≤ B) :
    ‖meanSpin E w e k.castSucc - meanSpin E w e k.succ‖ ≤ B := by
  have := s.levelNeZero hs true k.castSucc
  have := s.levelNeZero hs true k.succ
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  have := isMarkov_givenV hE w
  have := isMarkov_steps hE k
  have hsp (j : Fin (s.J+1)) (x : s.LevelSite true j) :
      Integrable (fun v : Run s true => (v.v j x : Amb s.n)) (E.givenV w fun _ => e) :=
    Integrable.of_bound ((measurable_spin j x).comp (measurable_level j)).aestronglyMeasurable
      1 (ae_of_all _ fun v => (norm_eq_of_mem_sphere _).le)
  have hF (x : (s.grid hs true k).X) : Integrable (fun v : Run s true =>
      ∫ q, (q x : Amb s.n) ∂stepK E k (v.v k.succ)) (E.givenV w fun _ => e) := by
    have hG : StronglyMeasurable fun U => ∫ q, (q x : Amb s.n) ∂stepK E k U :=
      (measurable_spin (s := s) k.castSucc x).stronglyMeasurable.integral_kernel
    refine Integrable.of_bound
      (hG.comp_measurable (measurable_level k.succ)).aestronglyMeasurable 1
      (ae_of_all _ fun v => ?_)
    have h := norm_integral_le_of_norm_le_const (μ := stepK E k (v.v k.succ)) (C := 1)
      (f := fun q => (q x : Amb s.n)) (ae_of_all _ fun q => (norm_eq_of_mem_sphere (q x)).le)
    simpa using h
  have hP (x : (s.grid hs true k).X) : Integrable (fun v : Run s true =>
      (s.grid hs true k).predict r.φ (D.incoming true k).K (v.v k.succ) x)
      (E.givenV w fun _ => e) := by
    unfold Grid.predict
    exact integrable_finsetSum _ fun y _ =>
      (hsp k.succ y).smul ((s.grid hs true k).P r.φ (D.incoming true k).K x y)
  have h1 : meanSpin E w e k.castSucc = ∫ v,
      (Fintype.card (s.grid hs true k).X : ℝ)⁻¹ •
        ∑ x, ∫ q, (q x : Amb s.n) ∂stepK E k (v.v k.succ)
      ∂E.givenV w (fun _ => e) := by
    unfold meanSpin levelAverage
    rw [integral_smul, integral_smul]
    refine congrArg _ ?_
    refine (integral_finsetSum _ fun x _ => hsp k.castSucc x).trans ?_
    refine Eq.trans ?_ (integral_finsetSum _ fun x _ => hF x).symm
    exact Finset.sum_congr rfl fun x _ => integral_step hr hE hsup k w hw e x
  have h2 : meanSpin E w e k.succ = ∫ v,
      (Fintype.card (s.grid hs true k).X : ℝ)⁻¹ •
        ∑ x, (s.grid hs true k).predict r.φ (D.incoming true k).K (v.v k.succ) x
      ∂E.givenV w (fun _ => e) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    exact (average_predict hE k (v.v k.succ)).symm
  rw [h1, h2]
  exact norm_integral_average_sub (X := (s.grid hs true k).X) (E.givenV w fun _ => e)
    (fun v x => ∫ q, (q x : Amb s.n) ∂stepK E k (v.v k.succ))
    (fun v x => (s.grid hs true k).predict r.φ (D.incoming true k).K (v.v k.succ) x) B hF hP h

/-- Telescoping from the start level: `h` steps of size `B` below `w` move the mean from the
constant by at most `h * B`. -/
theorem norm_meanSpin_sub_le (hr : r.Valid) (hE : E.Valid r) (w : Fin (s.J+1)) (e : Sph s.n)
    (B : ℝ) (m h : ℕ) (hw : w.val = m + h)
    (hstep : ∀ k : Fin s.J, m ≤ k.val → k.val+1 ≤ w.val →
      ‖meanSpin E w e k.castSucc - meanSpin E w e k.succ‖ ≤ B)
    (j : Fin (s.J+1)) (hj : j.val = m) : ‖meanSpin E w e j - (e : Amb s.n)‖ ≤ h * B := by
  have hwJ : w.val ≤ s.J := Nat.lt_succ_iff.mp w.isLt
  have htel (d : ℕ) : ∀ j : Fin (s.J+1), j.val + d = w.val → m ≤ j.val →
      ‖meanSpin E w e j - (e : Amb s.n)‖ ≤ d * B := by
    induction d with
    | zero =>
      intro j hj _
      obtain rfl : j = w := Fin.ext (by omega)
      rw [meanSpin_self hr hE]
      simp
    | succ d ih =>
      intro j hj hm
      let k : Fin s.J := ⟨j.val, by omega⟩
      have h1 := hstep k hm (show j.val+1 ≤ w.val by omega)
      have h2 : k.castSucc = j := Fin.ext rfl
      rw [h2] at h1
      have h3 := ih k.succ (show j.val+1+d = w.val by omega) (show m ≤ j.val+1 by omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (meanSpin E w e k.succ) _).trans ?_
      refine (add_le_add h1 h3).trans (le_of_eq ?_)
      push_cast
      ring
  exact htel h j (by omega) hj.ge

end SigmaModel.CalRatioBound
