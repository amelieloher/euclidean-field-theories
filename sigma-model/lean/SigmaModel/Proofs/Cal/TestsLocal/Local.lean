module

public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.TestsLocal.Basic
public import SigmaModel.Proofs.Cal.TestsLocal.Ancestor

/-!
# `CalTestsLocal`
P2:L5160–5164, L5175–5179. The posterior of the microscopic average is split into the averages
at level `i`. For each of them the fourth moment under the reverse run through the appended
cutoff is bounded by `CalScalarMoments`, so that its normalized coordinates are admissible tests
in `CalPosteriorAgreement` with a single starting site. The weights have total mass at most one,
so the constants do not grow with the number of descendants.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLocal

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}

/-- The fourth moment bound passes from the runs started in the closed support to the run
through the appended cutoff. -/
theorem eLpNorm_reverse_le (hE : E.Valid r) (i : Fin (s.J+1)) (w : s.LevelSite true i) (B : ℝ)
    (hmom : ∀ W ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i W) 4 (fun z x => z.X hs i x) B)
    (V : Level s true i) (hV : V ∈ outputSupport s true i r.a₂ r.cut) :
    eLpNorm (fun z : Run s true => z.X hs i w) 4 (E.givenV i ∘ₘ E.appendReverse i V) ≤
      ENNReal.ofReal B := by
  have hM : E.Markov := hE.2.2.2.1
  have := hM.2.2.2.2.1 i
  have hf : Measurable fun z : Run s true => z.X hs i w := measurable_X i w
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) = 4 := rfl
  have hpow : ∀ μ : Measure (Run s true),
      eLpNorm (fun z : Run s true => z.X hs i w) 4 μ ^ ((4 : ℝ≥0) : ℝ) =
        ∫⁻ z, ‖z.X hs i w‖ₑ ^ ((4 : ℝ≥0) : ℝ) ∂μ := fun μ => by
    rw [← h4]
    exact eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hf.aestronglyMeasurable
  have h0 : (0 : ℝ) < ((4 : ℝ≥0) : ℝ) := by norm_num
  have hsupp : ∀ᵐ W ∂E.appendReverse i V, W ∈ levelSupport D r.t true i :=
    hE.2.2.2.2.2.2.2.2.2 i V hV
  refine (ENNReal.rpow_le_rpow_iff h0).mp ?_
  rw [hpow, Measure.lintegral_bind (E.givenV i).aemeasurable
    (hf.enorm.pow_const _).aemeasurable]
  have hle : ∀ᵐ W ∂E.appendReverse i V,
      (∫⁻ z, ‖z.X hs i w‖ₑ ^ ((4 : ℝ≥0) : ℝ) ∂E.givenV i W) ≤
        ENNReal.ofReal B ^ ((4 : ℝ≥0) : ℝ) := by
    filter_upwards [hsupp] with W hW
    rw [← hpow]
    refine ENNReal.rpow_le_rpow ?_ h0.le
    obtain ⟨hmem, hle⟩ := hmom W hW w
    exact ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_ne_top
      (ENNReal.toReal_nonneg.trans hle) |>.mpr hle
  refine (lintegral_mono_ae hle).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- A vector is at most the sum of the absolute values of its coordinates. -/
theorem norm_le_sum_coord {n : ℕ} (v : Amb n) : ‖v‖ ≤ ∑ k, ‖v k‖ := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k, mul_one,
    EuclideanSpace.basisFun_repr]

/-- Agreement of the reverse means of one average at level `i`, for two starts which agree near
its site. -/
theorem norm_site_sub_le (hE : E.Valid r) {Ca c B : ℝ} {P : ℕ} (hB : 0 < B)
    (i : Fin (s.J+1)) (w : s.LevelSite true i)
    (hag : letI := s.levelNeZero hs true i
      ∀ f : Level s true (Cal.Target.level (none : Cal.Target s)) → ℝ,
        LocalTest hs true i {w} none f → FourthBound r E true i none f →
      ∀ V V', V ∈ startSupport D r true true i → V' ∈ startSupport D r true true i →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood {w} radius) →
        |(∫ z, f (Cal.Target.field (none : Cal.Target s) z) ∂E.reverseRun true i V) -
          ∫ z, f (Cal.Target.field (none : Cal.Target s) z) ∂E.reverseRun true i V'| ≤
            Ca * (D.b i.val)^P * (1+(({w} : Finset (s.LevelSite true i)).card : ℝ))^P *
              Real.exp (-c*radius))
    (hmom : ∀ W ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i W) 4 (fun z x => z.X hs i x) B)
    (V V' : Level s true i) (hV : V ∈ outputSupport s true i r.a₂ r.cut)
    (hV' : V' ∈ outputSupport s true i r.a₂ r.cut) (radius : ℕ)
    (heq : letI := s.levelNeZero hs true i
      Set.EqOn V V' (Compact.neighbourhood {w} radius)) :
    ‖(∫ z, z.X hs i w ∂(E.givenV i ∘ₘ E.appendReverse i V)) -
        ∫ z, z.X hs i w ∂(E.givenV i ∘ₘ E.appendReverse i V')‖ ≤
      s.n * (B * (Ca * (D.b i.val)^P * 2^P * Real.exp (-c*radius))) := by
  have hM : E.Markov := hE.2.2.2.1
  have := hM.2.2.2.2.1 i
  have := hM.2.2.2.2.2.2.1 i
  have hcoord : ∀ k : Fin s.n,
      ‖((∫ z, z.X hs i w ∂(E.givenV i ∘ₘ E.appendReverse i V)) -
          ∫ z, z.X hs i w ∂(E.givenV i ∘ₘ E.appendReverse i V')) k‖ ≤
        B * (Ca * (D.b i.val)^P * 2^P * Real.exp (-c*radius)) := by
    intro k
    set f : Level s true 0 → ℝ := fun q => B⁻¹ * (s.β ^ spinNu s.n 1 •
      Cal.average s hs true 0 i (fun y => (q y : Amb s.n)) w) k with hf
    have hfm : Measurable f := by
      refine Measurable.const_mul ?_ _
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
        (measurable_scaledAverage i w)
    have hloc : LocalTest hs true i {w} none f := by
      refine ⟨hfm, fun q q' h => ?_⟩
      have havg : Cal.average s hs true 0 i (fun y => (q y : Amb s.n)) w =
          Cal.average s hs true 0 i (fun y => (q' y : Amb s.n)) w := by
        unfold Cal.average
        dsimp only
        congr 1
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy' : q y = q' y := h (Finset.mem_coe.mpr hy)
        rw [hy']
      simp only [hf, havg]
    have hfour : FourthBound r E true i none f := by
      intro W hW
      change MemLp (fun z : Run s true => f z.q) 4 (E.givenV i ∘ₘ E.appendReverse i W) ∧
        (eLpNorm (fun z : Run s true => f z.q) 4
          (E.givenV i ∘ₘ E.appendReverse i W)).toReal ≤ 1
      have hle : eLpNorm (fun z : Run s true => f z.q) 4
          (E.givenV i ∘ₘ E.appendReverse i W) ≤ 1 := by
        have hpt : ∀ z : Run s true, ‖f z.q‖ ≤ B⁻¹ * ‖z.X hs i w‖ := fun z => by
          rw [hf, norm_mul, norm_inv, Real.norm_of_nonneg hB.le]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (z.X hs i w) k)
            (inv_nonneg.mpr hB.le)
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hfm.comp measurable_fst.fst).aestronglyMeasurable (ae_of_all _ hpt) 4).trans ?_
        refine (mul_le_mul_right (eLpNorm_reverse_le hE i w B hmom W hW) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne',
          ENNReal.ofReal_one]
      refine ⟨hle.trans_lt ENNReal.one_lt_top, ?_⟩
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
    have hint : ∀ μ : Measure (Run s true), IsFiniteMeasure μ →
        (∫ z, f z.q ∂μ) = B⁻¹ * (∫ z, z.X hs i w ∂μ) k := by
      intro μ _
      have h := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (integrable_X hs i w μ)
      change (∫ z : Run s true, B⁻¹ * (z.X hs i w) k ∂μ) = _
      rw [integral_const_mul]
      exact congrArg (B⁻¹ * ·) h
    have h := hag f hloc hfour V V' hV hV' radius heq
    change |(∫ z : Run s true, f z.q ∂(E.givenV i ∘ₘ E.appendReverse i V)) -
      ∫ z : Run s true, f z.q ∂(E.givenV i ∘ₘ E.appendReverse i V')| ≤ _ at h
    rw [hint _ inferInstance, hint _ inferInstance, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hB.le), inv_mul_le_iff₀ hB, Finset.card_singleton,
      Nat.cast_one, one_add_one_eq_two] at h
    exact h
  refine (norm_le_sum_coord _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hcoord k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end SigmaModel.CalTestsLocal

namespace SigmaModel

open Compact Stiff Cal CalTestsLocal

/-- The posterior of the microscopic average is measurable, bounded by the scale of level `i`
and local, from the scalar moments and the posterior agreement
(P2:L5160–5164, L5175–5179). -/
theorem CalTestsLocal.proof_of (moments : CalScalarMoments.Stmt)
    (agree : CalPosteriorAgreement.Stmt) : CalTestsLocal.Stmt := by
  unfold CalScalarMoments.Stmt at moments
  unfold CalPosteriorAgreement.Stmt at agree
  unfold CalTestsLocal.Stmt
  refine Cal.forLargeRules_mono (fun r _ h => ?_) (Cal.forLargeRules_and moments agree)
  obtain ⟨⟨Hm, hHm, hmom⟩, Ca, c, P, hCa, hc, Ha, -, hag⟩ := h
  obtain ⟨Cm, hCm, hmom⟩ := hmom 4 (by norm_num)
  refine ⟨max Cm (r.n * (Cm * Ca * 2^P)), c, P + ⌈spinNu r.n 1⌉₊,
    lt_max_of_lt_left hCm, hc, max Hm Ha, le_max_of_le_left hHm, ?_⟩
  intro s hs D hH E hE i j hij
  have := s.levelNeZero hs true i
  intro x
  have hM : E.Markov := hE.2.2.2.1
  have := hM.2.2.2.2.1 i
  have := hM.2.2.2.2.2.2.1 i
  have hn : s.n = r.n := hE.1.1
  have hb : 1 ≤ D.b i.val := by
    have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
    exact hs.2.2.2.2.1.trans (hclock.2.2.1 _ (Nat.lt_succ_iff.mp i.isLt))
  set B : ℝ := Cm * (D.b i.val) ^ spinNu s.n 1 with hBdef
  have hB : 0 < B := mul_pos hCm (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _)
  have hmomi : ∀ W ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i W) 4 (fun z x => z.X hs i x) B := by
    intro W hW
    have h := hmom s hs D ((le_max_left _ _).trans hH) E hE i W hW i
    rwa [min_self] at h
  obtain ⟨lam, hlam, hsum, hsplit⟩ := average_split hs hij x
  have hX : ∀ z : Run s true, z.X hs j x =
      ∑ w ∈ descendants s hs true i j {x}, lam w • z.X hs i w := by
    intro z
    unfold Run.X
    rw [hsplit (Amb s.n), Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => smul_comm _ _ _
  have hY : ∀ V : Level s true i, E.Y i j V x =
      ∑ w ∈ descendants s hs true i j {x},
        lam w • ∫ z, z.X hs i w ∂(E.givenV i ∘ₘ E.appendReverse i V) := by
    intro V
    rw [Y_eq_integral hM]
    simp_rw [hX]
    rw [integral_finsetSum _ fun w _ => (integrable_X hs i w _).fun_smul (lam w)]
    exact Finset.sum_congr rfl fun w _ => integral_smul _ _
  -- a convex combination of bounded terms
  have hcomb : ∀ (v : s.LevelSite true i → Amb s.n) (M : ℝ), 0 ≤ M →
      (∀ w ∈ descendants s hs true i j {x}, ‖v w‖ ≤ M) →
      ‖∑ w ∈ descendants s hs true i j {x}, lam w • v w‖ ≤ M := by
    intro v M hM0 hv
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun w => lam w * M) fun w hw => ?_).trans ?_
    · rw [norm_smul, Real.norm_of_nonneg (hlam w)]
      exact mul_le_mul_of_nonneg_left (hv w hw) (hlam w)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hM0 hsum
  have hpow : (D.b i.val) ^ spinNu s.n 1 ≤ (D.b i.val) ^ ⌈spinNu r.n 1⌉₊ := by
    rw [hn, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil _)
  refine ⟨(stronglyMeasurable_Y hM i j x).measurable, fun V hV => ?_,
    fun V V' hV hV' radius heq => ?_⟩
  · rw [hY]
    have h : B ≤ max Cm (r.n * (Cm * Ca * 2^P)) * (D.b i.val) ^ spinNu s.n 1 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (zero_le_one.trans hb) _)
    refine (hcomb _ B hB.le fun w _ => ?_).trans h
    have hmeas : AEStronglyMeasurable (fun z : Run s true => z.X hs i w)
        (E.givenV i ∘ₘ E.appendReverse i V) := (measurable_X i w).aestronglyMeasurable
    have h1 : ‖∫ z, z.X hs i w ∂(E.givenV i ∘ₘ E.appendReverse i V)‖ₑ ≤ ENNReal.ofReal B := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm hmeas]
      exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans
        (eLpNorm_reverse_le hE i w B hmomi V hV)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hB.le] at h1
  · rw [hY, hY, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    set e := Real.exp (-c*radius) with he
    have hb0 : 0 ≤ D.b i.val := zero_le_one.trans hb
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hM0 : 0 ≤ (s.n : ℝ) * (B * (Ca * (D.b i.val)^P * 2^P * e)) := by positivity
    refine (hcomb _ _ hM0 fun w hw => ?_).trans ?_
    · have hw' : Set.EqOn V V' (Compact.neighbourhood {w} radius) := by
        refine heq.mono fun y hy => ?_
        simp only [Compact.neighbourhood, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left] at hy ⊢
        exact ⟨w, hw, hy⟩
      exact norm_site_sub_le hE hB i w
        (fun f hf hf4 => hag s hs D ((le_max_right _ _).trans hH) E hE true i {w}
          (Finset.singleton_nonempty w) none (Fin.zero_le i) f hf hf4)
        hmomi V V' hV hV' radius hw'
    · have hA : 0 ≤ (s.n : ℝ) * (Cm * Ca * 2^P) := by positivity
      calc (s.n : ℝ) * (B * (Ca * (D.b i.val)^P * 2^P * e))
          = (s.n * (Cm * Ca * 2^P)) *
              ((D.b i.val)^P * (D.b i.val) ^ spinNu s.n 1) * e := by
            rw [hBdef]
            ring
        _ ≤ (s.n * (Cm * Ca * 2^P)) *
              ((D.b i.val)^P * (D.b i.val) ^ ⌈spinNu r.n 1⌉₊) * e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (pow_nonneg hb0 _)) hA) he0
        _ ≤ max Cm (r.n * (Cm * Ca * 2^P)) * (D.b i.val) ^ (P + ⌈spinNu r.n 1⌉₊) * e := by
            rw [← pow_add, hn]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hb0 _)) he0

end SigmaModel
