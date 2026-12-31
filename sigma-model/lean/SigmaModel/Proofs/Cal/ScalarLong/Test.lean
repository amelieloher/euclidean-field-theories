module

public import SigmaModel.Proofs.Cal.ScalarLong.Markov
public import SigmaModel.Statements.Cal.ScalarSteps
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The test of the long arithmetic error
For `CalScalarLong`, P2:L5041–5046. The conditional mean of
`A v^{k+1} - z̃_k A v^k` at the level `m` is obtained from the one at the level below by one
reverse step and one arithmetic average. It commutes with rotations and block translations, and
it vanishes at alignment at the level where the ratio is defined.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory hiding average
open ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {z : Fin s.J → ℝ}

theorem integral_comp_measure {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : Kernel α β) (μ : Measure α) {f : β → F}
    (hf : Integrable f (κ ∘ₘ μ)) : ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have h : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  rw [h] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

theorem integral_average {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure Ω) (i j : Fin (s.J+1)) (f : Ω → s.LevelSite true i → F)
    (hf : ∀ x, Integrable (fun ω => f ω x) μ) (y : s.LevelSite true j) :
    ∫ ω, average s hs true i j (f ω) y ∂μ =
      average s hs true i j (fun x => ∫ ω, f ω x ∂μ) y := by
  unfold average
  dsimp only
  rw [integral_smul, integral_finsetSum _ fun x _ => hf x]

theorem measurable_spin (i : Fin (s.J+1)) (x : s.LevelSite true i) :
    Measurable (fun q : Level s true i => (q x : Amb s.n)) :=
  measurable_subtype_coe.comp (measurable_pi_apply x)

theorem measurable_average_spin (i j : Fin (s.J+1)) (y : s.LevelSite true j) :
    Measurable (fun q : Level s true i =>
      average s hs true i j (fun x => (q x : Amb s.n)) y) := by
  have h : Measurable (fun q : Level s true i =>
      ∑ x ∈ descendants s hs true i j {y}, (q x : Amb s.n)) :=
    Finset.measurable_sum _ fun x _ => measurable_spin i x
  exact h.const_smul ((descendants s hs true i j {y}).card : ℝ)⁻¹

theorem norm_average_spin (i j : Fin (s.J+1)) (q : Level s true i) (y : s.LevelSite true j) :
    ‖average s hs true i j (fun x => (q x : Amb s.n)) y‖ ≤ 1 :=
  norm_average_le i j _ y zero_le_one fun x => (norm_eq_of_mem_sphere (q x)).le

theorem integrable_average_spin (i j : Fin (s.J+1)) (y : s.LevelSite true j)
    (μ : Measure (Level s true i)) [IsFiniteMeasure μ] :
    Integrable (fun q => average s hs true i j (fun x => (q x : Amb s.n)) y) μ :=
  Integrable.of_bound (measurable_average_spin i j y).aestronglyMeasurable 1
    (ae_of_all _ fun q => norm_average_spin i j q y)

theorem measurable_meanDefect (i : Fin s.J) (j : Fin (s.J+1)) (y : s.LevelSite true j) :
    Measurable (fun v : Run s true => meanDefect hs z i j v y) := by
  unfold meanDefect
  exact ((measurable_average_spin _ j y).comp (measurable_level _)).sub
    (((measurable_average_spin i.succ j y).comp (measurable_level _)).const_smul (z i))

theorem norm_meanDefect (i : Fin s.J) (hz : |z i| ≤ 3/2) (j : Fin (s.J+1))
    (v : Run s true) (y : s.LevelSite true j) : ‖meanDefect hs z i j v y‖ ≤ 5/2 := by
  unfold meanDefect
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := norm_average_spin (hs := hs) i.castSucc j (v.v i.castSucc) y
  have h2 := norm_average_spin (hs := hs) i.succ j (v.v i.succ) y
  have h3 := mul_le_mul hz h2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)
  linarith

theorem integrable_meanDefect (i : Fin s.J) (hz : |z i| ≤ 3/2) (j : Fin (s.J+1))
    (y : s.LevelSite true j) (μ : Measure (Run s true)) [IsFiniteMeasure μ] :
    Integrable (fun v => meanDefect hs z i j v y) μ :=
  Integrable.of_bound (measurable_meanDefect i j y).aestronglyMeasurable (5/2)
    (ae_of_all _ fun v => norm_meanDefect i hz j v y)

/-- The defect at a coarser level is the average of the defect. -/
theorem meanDefect_trans (i : Fin s.J) {w j : Fin (s.J+1)} (hiw : i.succ ≤ w) (hwj : w ≤ j)
    (v : Run s true) (y : s.LevelSite true j) :
    meanDefect hs z i j v y =
      average s hs true w j (fun x => meanDefect hs z i w v x) y := by
  unfold meanDefect
  rw [average_sub_smul, average_trans (hs := hs)
      ((Fin.castSucc_lt_succ (i := i)).le.trans hiw) hwj,
    average_trans (hs := hs) hiw hwj]

/-- The test at the level `m`: the conditional mean of the defect averaged to `m`. -/
@[expose] noncomputable def testF (E : Reference D true) (z : Fin s.J → ℝ) (i : Fin s.J)
    (m : Fin (s.J+1)) (x : s.LevelSite true m) (V : Level s true m) : Amb s.n :=
  ∫ v, meanDefect hs z i m v x ∂E.givenV m V

theorem measurable_testF (E : Reference D true) (i : Fin s.J) (m : Fin (s.J+1))
    (x : s.LevelSite true m) : Measurable (testF E z i m x) :=
  (StronglyMeasurable.integral_kernel (κ := E.givenV m)
    (measurable_meanDefect i m x).stronglyMeasurable).measurable

theorem norm_testF {E : Reference D true} (hE : E.Valid r) (i : Fin s.J) (hz : |z i| ≤ 3/2)
    (m : Fin (s.J+1)) (x : s.LevelSite true m) (V : Level s true m) :
    ‖testF E z i m x V‖ ≤ 5/2 := by
  have _ := isMarkov_givenV hE m
  have h := norm_integral_le_of_norm_le_const (μ := E.givenV m V) (C := 5/2)
    (f := fun v => meanDefect hs z i m v x) (ae_of_all _ fun v => norm_meanDefect i hz m v x)
  simpa [testF] using h

/-- One step of the recursion of the test. -/
theorem testF_succ {E : Reference D true} (hE : E.Valid r)
    (i : Fin s.J) (hz : |z i| ≤ 3/2) (k : Fin s.J) (hk : i.succ ≤ k.castSucc)
    (y : s.LevelSite true k.succ) {V : Level s true k.succ}
    (hV : V ∈ levelSupport D r.t true k.succ) :
    testF E z i k.succ y V =
      average s hs true k.castSucc k.succ
        (fun x => ∫ q, testF E z i k.castSucc x q ∂stepK E k V) y := by
  have _ := isMarkov_givenV hE k.succ
  have _ := isMarkov_givenV hE k.castSucc
  have _ := isMarkov_steps hE k
  have hks : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ (i := k)).le
  unfold testF
  simp only [meanDefect_trans i hk hks]
  rw [integral_average _ _ _ _ fun x => integrable_meanDefect i hz _ x _]
  congr 1
  funext x
  have hic : i.castSucc ≤ k.castSucc := (Fin.castSucc_lt_succ (i := i)).le.trans hk
  let g : Prefix s true k.castSucc → Amb s.n := fun p =>
    average s hs true i.castSucc k.castSucc (fun w => (p.2 ⟨i.castSucc, hic⟩ w : Amb s.n)) x -
      z i • average s hs true i.succ k.castSucc (fun w => (p.2 ⟨i.succ, hk⟩ w : Amb s.n)) x
  have hg : Measurable g := by
    have h1 : Measurable (fun p : Prefix s true k.castSucc => p.2 ⟨i.castSucc, hic⟩) :=
      (measurable_pi_apply _).comp measurable_snd
    have h2 : Measurable (fun p : Prefix s true k.castSucc => p.2 ⟨i.succ, hk⟩) :=
      (measurable_pi_apply _).comp measurable_snd
    exact ((measurable_average_spin (hs := hs) _ _ x).comp h1).sub
      (((measurable_average_spin (hs := hs) _ _ x).comp h2).const_smul (z i))
  have hgr : ∀ v : Run s true,
      meanDefect hs z i k.castSucc v x = g (Run.prefix k.castSucc v) := fun _ => rfl
  have hbound : ∀ (μ : Measure (Prefix s true k.castSucc)) [IsFiniteMeasure μ],
      Integrable g μ := fun μ _ => by
    refine Integrable.of_bound hg.aestronglyMeasurable (5/2) (ae_of_all _ fun p => ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_average_spin (hs := hs) i.castSucc k.castSucc (p.2 ⟨i.castSucc, hic⟩) x
    have h2 := norm_average_spin (hs := hs) i.succ k.castSucc (p.2 ⟨i.succ, hk⟩) x
    have h3 := mul_le_mul hz h2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)
    linarith
  have hpre := measurable_prefix (s := s) k.castSucc
  have h : (E.givenV k.succ V).map (Run.prefix k.castSucc) =
      ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) ∘ₘ stepK E k V :=
    hE.2.2.2.2.2.1.2.2.2.2.2.1 k V hV
  have _ : IsMarkovKernel ((E.givenV k.castSucc).map (Run.prefix k.castSucc)) :=
    Kernel.IsMarkovKernel.map _ hpre
  simp only [hgr]
  rw [← integral_map hpre.aemeasurable hg.aestronglyMeasurable, h,
    integral_comp_measure _ _ (hbound _)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [Kernel.map_apply _ hpre, integral_map hpre.aemeasurable hg.aestronglyMeasurable]

/-- The test at the first level is the signed prediction of one step. -/
theorem testF_base {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (i : Fin s.J) (x : s.LevelSite true i.succ)
    {V : Level s true i.succ} (hV : V ∈ levelSupport D r.t true i.succ) :
    testF E z i i.succ x V =
      (∫ q, average s hs true i.castSucc i.succ (fun w => (q w : Amb s.n)) x ∂stepK E i V) -
        z i • (V x : Amb s.n) := by
  have _ := isMarkov_givenV hE i.succ
  have h1 : ∀ᵐ v ∂E.givenV i.succ V, meanDefect hs z i i.succ v x =
      average s hs true i.castSucc i.succ (fun w => (v.v i.castSucc w : Amb s.n)) x -
        z i • (V x : Amb s.n) := by
    refine (given_level hE i.succ hV).mono fun v hv => ?_
    unfold meanDefect
    rw [average_self, hv]
  have hm := measurable_level (s := s) i.castSucc
  have hint : Integrable (fun v : Run s true =>
      average s hs true i.castSucc i.succ (fun w => (v.v i.castSucc w : Amb s.n)) x)
      (E.givenV i.succ V) :=
    Integrable.of_bound ((measurable_average_spin _ _ x).comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun v => norm_average_spin _ _ _ x)
  unfold testF
  rw [integral_congr_ae h1, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul]
  congr 1
  rw [← given_map_fine hE hsup i hV,
    integral_map hm.aemeasurable (measurable_average_spin _ _ x).aestronglyMeasurable]

omit r in
/-- Induction from the first level upwards. -/
theorem level_induction (i : Fin s.J) {P : Fin (s.J+1) → Prop} (base : P i.succ)
    (step : ∀ k : Fin s.J, i.succ ≤ k.castSucc → P k.castSucc → P k.succ)
    (m : Fin (s.J+1)) (hm : i.succ ≤ m) : P m := by
  induction m using Fin.induction with
  | zero =>
    exact absurd (Fin.le_zero_iff.mp hm) (Fin.succ_ne_zero i)
  | succ k ih =>
    rcases hm.lt_or_eq with h | h
    · have hk : i.succ ≤ k.castSucc := Fin.le_castSucc_iff.mpr h
      exact step k hk (ih hk)
    · exact h ▸ base

theorem testF_rot {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (i : Fin s.J) (hz : |z i| ≤ 3/2) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) (m : Fin (s.J+1))
    (hm : i.succ ≤ m) : ∀ (x : s.LevelSite true m) (V : Level s true m),
      V ∈ levelSupport D r.t true m →
      testF E z i m x (rotConfig a V) = a (testF E z i m x V) := by
  have hrot : ∀ (j k : Fin (s.J+1)) (q : Level s true j) (y : s.LevelSite true k),
      average s hs true j k (fun w => (rotConfig a q w : Amb s.n)) y =
        a (average s hs true j k (fun w => (q w : Amb s.n)) y) := fun j k q y =>
    average_clm (hs := hs) (a.toContinuousLinearEquiv : Amb s.n →L[ℝ] Amb s.n) j k
      (fun w => (q w : Amb s.n)) y
  refine level_induction i (P := fun m => ∀ (x : s.LevelSite true m) (V : Level s true m),
    V ∈ levelSupport D r.t true m →
      testF E z i m x (rotConfig a V) = a (testF E z i m x V)) ?_ ?_ m hm
  · intro x V hV
    have _ := isMarkov_steps hE i
    rw [testF_base hE hsup i x (support_rot hE _ a hV), testF_base hE hsup i x hV,
      steps_rot hE i a hV, map_sub, map_smul]
    congr 1
    have hme : MeasurableEmbedding
        (rotConfig a : Level s true i.castSucc → Level s true i.castSucc) :=
      HistoryRotation.coe_configEquiv (s.LevelSite true i.castSucc) a ▸
        (HistoryRotation.configEquiv _ a).measurableEmbedding
    rw [hme.integral_map]
    simp only [hrot]
    exact a.toContinuousLinearEquiv.integral_comp_comm _
  · intro k hk ih y V hV
    rw [testF_succ hE i hz k hk y (support_rot hE _ a hV),
      testF_succ hE i hz k hk y hV]
    refine Eq.trans ?_ (average_clm (hs := hs)
      (a.toContinuousLinearEquiv : Amb s.n →L[ℝ] Amb s.n) _ _ _ y)
    congr 1
    funext x
    have hme : MeasurableEmbedding
        (rotConfig a : Level s true k.castSucc → Level s true k.castSucc) :=
      HistoryRotation.coe_configEquiv (s.LevelSite true k.castSucc) a ▸
        (HistoryRotation.configEquiv _ a).measurableEmbedding
    rw [steps_rot hE k a hV, hme.integral_map]
    refine (integral_congr_ae ((show ∀ᵐ q ∂stepK E k V,
      q ∈ levelSupport D r.t true k.castSucc from hsup k V hV).mono
        fun q hq => ih x q hq)).trans ?_
    exact a.toContinuousLinearEquiv.integral_comp_comm _

theorem testF_shift {E : Reference D true} (hE : E.Valid r) (hsup : StepSupport E r)
    (i : Fin s.J) (hz : |z i| ≤ 3/2) (m : Fin (s.J+1))
    (hm : i.succ ≤ m) : ∀ (x a : s.LevelSite true m) (V : Level s true m),
      V ∈ levelSupport D r.t true m →
      testF E z i m (x + a) (shiftEquiv s.n a V) = testF E z i m x V := by
  have hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal := fun k =>
    (hE.1.2.2.2.2.2.2.2.2.1 true k).1
  have havg : ∀ (k : Fin s.J) (a x : s.LevelSite true k.succ) (q : Level s true k.castSucc),
      average s hs true k.castSucc k.succ
          (fun w => (shiftEquiv s.n (blockLift k a) q w : Amb s.n)) (x + a) =
        average s hs true k.castSucc k.succ (fun w => (q w : Amb s.n)) x := by
    intro k a x q
    rw [average_add k (hleg k)]
    congr 1
    funext w
    exact congrArg Subtype.val ((shiftEquiv_apply _ q _).trans
      (congrArg q (add_sub_cancel_right w (blockLift k a))))
  refine level_induction i (P := fun m => ∀ (x a : s.LevelSite true m) (V : Level s true m),
    V ∈ levelSupport D r.t true m →
      testF E z i m (x + a) (shiftEquiv s.n a V) = testF E z i m x V) ?_ ?_ m hm
  · intro x a V hV
    have _ := isMarkov_steps hE i
    rw [testF_base hE hsup i _ (support_shift hE _ a hV), testF_base hE hsup i x hV,
      steps_shift hE i a hV, (shiftEquiv s.n (blockLift i a)).measurableEmbedding.integral_map]
    simp only [havg]
    congr 3
    exact (shiftEquiv_apply a V _).trans (congrArg V (add_sub_cancel_right x a))
  · intro k hk ih y a V hV
    rw [testF_succ hE i hz k hk _ (support_shift hE _ a hV),
      testF_succ hE i hz k hk y hV, average_add k (hleg k)]
    congr 1
    funext x
    rw [steps_shift hE k a hV, (shiftEquiv s.n (blockLift k a)).measurableEmbedding.integral_map]
    exact integral_congr_ae ((show ∀ᵐ q ∂stepK E k V,
      q ∈ levelSupport D r.t true k.castSucc from hsup k V hV).mono
        fun q hq => ih x (blockLift k a) q hq)

/-- A test which commutes with rotations is parallel to the spin at alignment, so the
alignment identity of the ratio makes it vanish. -/
theorem testF_align {E : Reference D true} (hr : r.Valid) (hE : E.Valid r)
    (hsup : StepSupport E r) (i : Fin s.J) (hz : |z i| ≤ 3/2) (w : Fin (s.J+1))
    (hw : i.succ ≤ w) (e : Sph s.n) (y : s.LevelSite true w)
    (hid : z i * alignMean E i.succ w e y = alignMean E i.castSucc w e y) :
    testF E z i w y (fun _ => e) = 0 := by
  have _ := isMarkov_givenV hE w
  set v := testF E z i w y (fun _ => e) with hv
  have he : ‖(e : Amb s.n)‖ = 1 := norm_eq_of_mem_sphere e
  have hint : ∀ j : Fin (s.J+1), Integrable (fun q : Run s true =>
      average s hs true j w (fun x => (q.v j x : Amb s.n)) y) (E.givenV w fun _ => e) :=
    fun j => Integrable.of_bound
      ((measurable_average_spin _ _ y).comp (measurable_level j)).aestronglyMeasurable 1
      (ae_of_all _ fun q => norm_average_spin _ _ _ y)
  have h0 : ⟪(e : Amb s.n), v⟫ = 0 := by
    have h1 : v = (∫ q, average s hs true i.castSucc w
          (fun x => (q.v i.castSucc x : Amb s.n)) y ∂E.givenV w fun _ => e) -
        z i • ∫ q, average s hs true i.succ w
          (fun x => (q.v i.succ x : Amb s.n)) y ∂E.givenV w fun _ => e := by
      have h2 : Integrable (fun q : Run s true => z i • average s hs true i.succ w
          (fun x => (q.v i.succ x : Amb s.n)) y) (E.givenV w fun _ => e) :=
        (hint i.succ).smul (z i)
      rw [← integral_smul, ← integral_sub (hint i.castSucc) h2]
      rfl
    unfold alignMean at hid
    rw [h1, inner_sub_right, real_inner_smul_right, hid, sub_self]
  set u := v - ⟪(e : Amb s.n), v⟫ • (e : Amb s.n) with hu
  have huv : u = v := by rw [hu, h0, zero_smul, sub_zero]
  let g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n := (ℝ ∙ v)ᗮ.reflection
  have hge : g e = e := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact h0
  have hgv : g v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hconst : rotConfig g (fun _ : s.LevelSite true w => e) = fun _ => e := by
    funext x
    exact Subtype.ext hge
  have h := testF_rot hE hsup i hz g w hw y _ (support_const hr hE w e)
  rw [hconst, ← hv, hgv] at h
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel v
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end SigmaModel.CalScalarLong
