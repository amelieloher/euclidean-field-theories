module

public import SigmaModel.Proofs.Cal.ScalarBump.Bounds
public import SigmaModel.Proofs.Cal.ScalarBump.Lambda
public import SigmaModel.Statements.Cal.Auxiliary

/-!
# The test bounds and the fluctuation term, for `CalScalarBump`

P2:L5120–5124: the hypotheses of the cancellation lemma for the rank-one test, and the
concentration of the conditionally centred field after the extra averages.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

theorem eLpNorm_bind_le {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β)
    [IsMarkovKernel κ] {f : β → F} (hf : StronglyMeasurable f) {p : ℝ≥0} (hp : p ≠ 0)
    {C : ℝ≥0∞} (h : ∀ᵐ a ∂ν, eLpNorm f p (κ a) ≤ C) : eLpNorm f p (ν.bind κ) ≤ C := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast pos_iff_ne_zero.2 hp
  have hfm : Measurable (fun b => ‖f b‖ₑ ^ (p : ℝ)) := hf.enorm.pow_const _
  refine (ENNReal.rpow_le_rpow_iff hp').1 ?_
  rw [eLpNorm_nnreal_pow_eq_lintegral hp hf.aestronglyMeasurable,
    Measure.lintegral_bind κ.measurable.aemeasurable hfm.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => C ^ (p : ℝ)) (h.mono fun a ha => ?_)).trans_eq (by simp)
  rw [← eLpNorm_nnreal_pow_eq_lintegral hp hf.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow ha hp'.le

theorem norm_le_of_coord {n : ℕ} (v : Amb n) {Δ : ℝ} (h : ∀ a, |v a| ≤ Δ) :
    ‖v‖ ≤ n * Δ := by
  have hv : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext i
    simp [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
  calc ‖v‖ = ‖∑ a, v a • EuclideanSpace.single a (1 : ℝ)‖ := by rw [← hv]
    _ ≤ ∑ a, |v a| := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    _ ≤ ∑ _a : Fin n, Δ := Finset.sum_le_sum fun a _ => h a
    _ = n * Δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The conclusion of `CalScalarMoments` at one order. -/
@[expose] def Moments (E : Reference D true) (r : Rules) (q : ℝ≥0) (C : ℝ) : Prop :=
  ∀ (w : Fin (s.J+1)) (V : Level s true w), V ∈ levelSupport D r.t true w →
    ∀ i : Fin (s.J+1), fieldLpLe (E.givenV w V) q (fun z x => z.X hs i x)
      (C * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1)

theorem moment_le (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w)
    (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) {q : ℝ≥0} (hq : 1 ≤ q) {C : ℝ}
    (hb : 0 < D.b i.val) (hm : Moments E r q C) (x : s.LevelSite true w) :
    eLpNorm (fun z => fq D r i w x z.q) q (E.givenV w V) ≤ ENNReal.ofReal |C| :=
  (moment_fq hr hE hiw V hq hb (hm w V hV i) x).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))

theorem localObs_fq (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w) {C : ℝ}
    (hb : 0 < D.b i.val) (hm : Moments E r 4 C) (x : s.LevelSite true w) :
    LocalObs E r w x (|C| + 1) none (fq D r i w x) where
  level := Fin.zero_le _
  meas := (continuous_fq i w x).measurable
  dep := fq_local hiw x
  four V hV := (moment_le hr hE hiw V hV (q := 4) (by norm_num) hb hm x).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

theorem localObs_fv (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w) {K : ℝ}
    (hK : 1 ≤ K) (x : s.LevelSite true w) :
    LocalObs E r w x K (some i) (fv hs r i w x) where
  level := hiw
  meas := (continuous_fv i w x).measurable
  dep := fv_local i w x
  four V _ := by
    have := givenV_prob hE w V
    have hf : AEStronglyMeasurable (fun z : Run s true => fv hs r i w x (z.v i))
        (E.givenV w V) :=
      ((continuous_fv i w x).measurable.comp (measurable_v i)).aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound hf (C := 1)
      (ae_of_all _ fun z => norm_fv_le hr hE hiw x (z.v i))).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
    exact ENNReal.ofReal_le_ofReal hK

theorem norm_G0_le_moment (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w)
    (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) {C : ℝ}
    (hb : 0 < D.b i.val) (hm : Moments E r 1 C) (x : s.LevelSite true w) :
    ‖G0 E r i w x V‖ ≤ |C| := by
  have h := moment_le hr hE hiw V hV (q := 1) le_rfl hb hm x
  have hf : AEStronglyMeasurable (fun z : Run s true => fq D r i w x z.q) (E.givenV w V) :=
    ((continuous_fq i w x).measurable.comp (measurable_field none)).aestronglyMeasurable
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_euclidLp hf]
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) h

/-- Agreement of the means of a local test, in norm. -/
theorem norm_agree (hE : E.Valid r) {C c : ℝ} {P : ℕ} (hA : Agreement E r C c P)
    {w : Fin (s.J+1)} {x : s.LevelSite true w} {K : ℝ} (hK : 0 < K) {jt : Target s}
    {h : Level s true jt.level → Amb s.n} (H : LocalObs E r w x K jt h)
    (V V' : Level s true w) (hV : V ∈ levelSupport D r.t true w)
    (hV' : V' ∈ levelSupport D r.t true w) (radius : ℕ)
    (heq : letI := s.levelNeZero hs true w
      Set.EqOn V V' (Compact.neighbourhood {x} radius))
    (hint : ∀ U : Level s true w, Integrable (fun z => h (jt.field z)) (E.givenV w U)) :
    ‖(∫ z, h (jt.field z) ∂E.givenV w V) - ∫ z, h (jt.field z) ∂E.givenV w V'‖ ≤
      s.n * (K * (C * (D.b w.val)^P * 2^P * Real.exp (-c*radius))) := by
  refine norm_le_of_coord _ fun a => ?_
  have h1 (U : Level s true w) : (∫ z, h (jt.field z) ∂E.givenV w U) a =
      ∫ z, h (jt.field z) a ∂E.givenV w U :=
    ((EuclideanSpace.proj a).integral_comp_comm (hint U)).symm
  rw [PiLp.sub_apply, h1, h1]
  exact coord_agree hE hA hK H V V' hV hV' radius heq a

/-- The hypotheses of the cancellation lemma on the rank-one test. -/
theorem test_bounds (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r)
    {i w : Fin (s.J+1)} {lam C1 C4 Ca c R : ℝ} {P : ℕ} (hlam : |lam| ≤ 2)
    (h1 : Moments E r 1 C1) (h4 : Moments E r 4 C4) (hCa : 0 < Ca) (hA : Agreement E r Ca c P)
    (hb : 0 < D.b i.val)
    (hbk : ∀ k : Fin (s.J+1), i ≤ k → 0 ≤ D.b k.val ∧ D.b k.val ≤ R * D.b i.val) :
    TestBounds D r 1 i w (|C1| + 2) (3 * s.n * (|C4| + 1) * Ca * 2^P * R^P) c P
      (test E r i lam) := by
  intro k hik _ x
  refine ⟨?_, fun V hV => ⟨?_, mem_symTraceless_one _, fun g =>
    test_rot hr hE hsupp hik lam x g V hV⟩, fun V V' hV hV' radius heq => ?_⟩
  · exact (SpinSameAncestor.rankOneIso s.n).symm.continuous.measurable.comp
      ((measurable_G0 i k x).sub ((measurable_G1 i k x).const_smul lam))
  · rw [norm_test]
    refine (norm_sub_le _ _).trans (add_le_add (norm_G0_le_moment hr hE hik V hV hb h1 x) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hlam (norm_G1_le hr hE hik x V) (norm_nonneg _) (by norm_num)).trans_eq
      (mul_one _)
  have hK : (0 : ℝ) < |C4| + 1 := by positivity
  set Δ := (s.n : ℝ) * ((|C4| + 1) * (Ca * (D.b k.val)^P * 2^P * Real.exp (-c*radius)))
    with hΔ
  have hint0 (U : Level s true k) :
      Integrable (fun z : Run s true => fq D r i k x z.q) (E.givenV k U) := by
    have := givenV_prob hE k U
    exact Integrable.of_bound ((continuous_fq i k x).measurable.comp
      (measurable_field none)).aestronglyMeasurable (qBound D i)
      (ae_of_all _ fun z => norm_fq_le hr hE hik x _)
  have hint1 (U : Level s true k) :
      Integrable (fun z : Run s true => fv hs r i k x (z.v i)) (E.givenV k U) := by
    have := givenV_prob hE k U
    exact Integrable.of_bound ((continuous_fv i k x).measurable.comp
      (measurable_v i)).aestronglyMeasurable 1
      (ae_of_all _ fun z => norm_fv_le hr hE hik x _)
  have e0 : ‖G0 E r i k x V - G0 E r i k x V'‖ ≤ Δ :=
    norm_agree hE hA hK (localObs_fq hr hE hik hb h4 x) V V' hV hV' radius heq hint0
  have e1 : ‖G1 E r i k x V - G1 E r i k x V'‖ ≤ Δ :=
    norm_agree hE hA hK (localObs_fv hr hE hik (le_add_of_nonneg_left (abs_nonneg _)) x)
      V V' hV hV' radius heq hint1
  have hsub : test E r i lam k x V - test E r i lam k x V' =
      (SpinSameAncestor.rankOneIso s.n).symm ((G0 E r i k x V - G0 E r i k x V') -
        lam • (G1 E r i k x V - G1 E r i k x V')) := by
    unfold test
    rw [← map_sub]
    congr 1
    rw [smul_sub]
    abel
  have h3 : ‖test E r i lam k x V - test E r i lam k x V'‖ ≤ 3 * Δ := by
    rw [hsub, LinearIsometryEquiv.norm_map]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul hlam e1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  refine h3.trans ?_
  have hpow : (D.b k.val)^P ≤ R^P * (D.b i.val)^P := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hbk k hik).1 (hbk k hik).2 P
  have hA0 : 0 ≤ 3 * (s.n : ℝ) * (|C4| + 1) * Ca * 2^P * Real.exp (-c*radius) := by positivity
  calc 3 * Δ = (3 * (s.n : ℝ) * (|C4| + 1) * Ca * 2^P * Real.exp (-c*radius)) *
        (D.b k.val)^P := by
        rw [hΔ]
        ring
    _ ≤ (3 * (s.n : ℝ) * (|C4| + 1) * Ca * 2^P * Real.exp (-c*radius)) *
        (R^P * (D.b i.val)^P) := mul_le_mul_of_nonneg_left hpow hA0
    _ = _ := by ring

/-- The field whose average is estimated, on the level of the cancellation. -/
@[expose] noncomputable def Zfield (D : Chain s hs) (r : Rules) (i w : Fin (s.J+1)) (lam : ℝ)
    (x : s.LevelSite true w) (z : Run s true) : Amb s.n :=
  fq D r i w x z.q - lam • fv hs r i w x (z.v i)

theorem measurable_Z (i w : Fin (s.J+1)) (lam : ℝ) (x : s.LevelSite true w) :
    Measurable (Zfield D r i w lam x) :=
  ((continuous_fq i w x).measurable.comp (measurable_field none)).sub
    (((continuous_fv i w x).measurable.comp (measurable_v i)).const_smul lam)

theorem norm_Z_le (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w) (lam : ℝ)
    (x : s.LevelSite true w) (z : Run s true) :
    ‖Zfield D r i w lam x z‖ ≤ qBound D i + |lam| := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_fq_le hr hE hiw x _) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_fv_le hr hE hiw x _)

theorem integral_Z (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w) (lam : ℝ)
    (x : s.LevelSite true w) (W : Level s true w) :
    ∫ z, Zfield D r i w lam x z ∂E.givenV w W = G0 E r i w x W - lam • G1 E r i w x W := by
  have := givenV_prob hE w W
  have h0 : Integrable (fun z : Run s true => fq D r i w x z.q) (E.givenV w W) :=
    Integrable.of_bound ((continuous_fq i w x).measurable.comp
      (measurable_field none)).aestronglyMeasurable (qBound D i)
      (ae_of_all _ fun z => norm_fq_le hr hE hiw x _)
  have h1 : Integrable (fun z : Run s true => fv hs r i w x (z.v i)) (E.givenV w W) :=
    Integrable.of_bound ((continuous_fv i w x).measurable.comp
      (measurable_v i)).aestronglyMeasurable 1
      (ae_of_all _ fun z => norm_fv_le hr hE hiw x _)
  unfold Zfield G0 G1
  rw [integral_sub h0 (h1.fun_smul lam), integral_smul]

/-- Covariances of the centred field, from the posterior covariance bound. -/
theorem cov_Z (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w)
    {lam C4 Cv c : ℝ} {P : ℕ} (hlam : |lam| ≤ 2) (h4 : Moments E r 4 C4) (hCv : 0 ≤ Cv)
    (hV : Covariance E r Cv c P) (hb : 0 < D.b i.val) (hbw : 0 ≤ D.b w.val)
    (W : Level s true w) (hW : W ∈ levelSupport D r.t true w) (x y : s.LevelSite true w) :
    |∫ z, ⟪Zfield D r i w lam x z - (G0 E r i w x W - lam • G1 E r i w x W),
        Zfield D r i w lam y z - (G0 E r i w y W - lam • G1 E r i w y W)⟫ ∂E.givenV w W| ≤
      s.n * (9 * ((|C4| + 1)^2 * (Cv * (D.b w.val)^P * 3^P * Real.exp (-c*siteDist x y)))) := by
  have := givenV_prob hE w W
  set μ := E.givenV w W with hμ
  have hK : (0 : ℝ) < |C4| + 1 := by positivity
  set Δ := (|C4| + 1)^2 * (Cv * (D.b w.val)^P * 3^P * Real.exp (-c*siteDist x y)) with hΔ
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ]
    have := pow_nonneg hbw P
    positivity
  have mq (z : s.LevelSite true w) (a : Fin s.n) :
      MemLp (fun u : Run s true => fq D r i w z u.q a) 2 μ := by
    refine MemLp.of_bound ((EuclideanSpace.proj a).continuous.measurable.comp
      ((continuous_fq i w z).measurable.comp (measurable_field none))).aestronglyMeasurable
      (qBound D i) (ae_of_all _ fun u => ?_)
    exact (PiLp.norm_apply_le _ a).trans (norm_fq_le hr hE hiw z _)
  have mv (z : s.LevelSite true w) (a : Fin s.n) :
      MemLp (fun u : Run s true => fv hs r i w z (u.v i) a) 2 μ := by
    refine MemLp.of_bound ((EuclideanSpace.proj a).continuous.measurable.comp
      ((continuous_fv i w z).measurable.comp (measurable_v i))).aestronglyMeasurable
      1 (ae_of_all _ fun u => ?_)
    exact (PiLp.norm_apply_le _ a).trans (norm_fv_le hr hE hiw z _)
  have mZ (z : s.LevelSite true w) (a : Fin s.n) :
      MemLp (fun u => Zfield D r i w lam z u a) 2 μ := (mq z a).sub ((mv z a).const_mul lam)
  set m : s.LevelSite true w → Amb s.n := fun z => G0 E r i w z W - lam • G1 E r i w z W with hm
  have hmean (z : s.LevelSite true w) (a : Fin s.n) :
      ∫ u, Zfield D r i w lam z u a ∂μ = m z a := by
    have hint : Integrable (Zfield D r i w lam z) μ :=
      Integrable.of_bound (measurable_Z i w lam z).aestronglyMeasurable (qBound D i + |lam|)
        (ae_of_all _ fun u => norm_Z_le hr hE hiw lam z u)
    have h := (EuclideanSpace.proj a).integral_comp_comm hint
    rw [hμ, integral_Z hr hE hiw, ← hμ] at h
    exact h
  have hQ (z : s.LevelSite true w) := localObs_fq hr hE hiw hb h4 z
  have hW' (z : s.LevelSite true w) := localObs_fv (hs := hs) hr hE hiw
    (K := |C4| + 1) (le_add_of_nonneg_left (abs_nonneg _)) z
  have hcoord (a : Fin s.n) :
      |∫ u, (Zfield D r i w lam x u a - m x a) * (Zfield D r i w lam y u a - m y a) ∂μ| ≤
        9 * Δ := by
    have e1 := coord_cov hE hV hK (hQ x) (hQ y) W hW a
    have e2 := coord_cov hE hV hK (hQ x) (hW' y) W hW a
    have e3 := coord_cov hE hV hK (hW' x) (hQ y) W hW a
    have e4 := coord_cov hE hV hK (hW' x) (hW' y) W hW a
    rw [← hμ, ← hΔ] at e1 e2 e3 e4
    change |(∫ u, fq D r i w x u.q a * fq D r i w y u.q a ∂μ) -
      (∫ u, fq D r i w x u.q a ∂μ) * ∫ u, fq D r i w y u.q a ∂μ| ≤ Δ at e1
    change |(∫ u, fq D r i w x u.q a * fv hs r i w y (u.v i) a ∂μ) -
      (∫ u, fq D r i w x u.q a ∂μ) * ∫ u, fv hs r i w y (u.v i) a ∂μ| ≤ Δ at e2
    change |(∫ u, fv hs r i w x (u.v i) a * fq D r i w y u.q a ∂μ) -
      (∫ u, fv hs r i w x (u.v i) a ∂μ) * ∫ u, fq D r i w y u.q a ∂μ| ≤ Δ at e3
    change |(∫ u, fv hs r i w x (u.v i) a * fv hs r i w y (u.v i) a ∂μ) -
      (∫ u, fv hs r i w x (u.v i) a ∂μ) * ∫ u, fv hs r i w y (u.v i) a ∂μ| ≤ Δ at e4
    have i1 := (mq x a).integrable_mul (mq y a)
    have i2 := (mq x a).integrable_mul (mv y a)
    have i3 := (mv x a).integrable_mul (mq y a)
    have i4 := (mv x a).integrable_mul (mv y a)
    simp only [Pi.mul_def] at i1 i2 i3 i4
    have hZm (z : s.LevelSite true w) : m z a =
        (∫ u, fq D r i w z u.q a ∂μ) - lam * ∫ u, fv hs r i w z (u.v i) a ∂μ := by
      rw [← hmean z a, ← integral_const_mul]
      exact integral_sub ((mq z a).integrable one_le_two)
        (((mv z a).integrable one_le_two).const_mul lam)
    have hcov : ∫ u, (Zfield D r i w lam x u a - m x a) * (Zfield D r i w lam y u a - m y a) ∂μ =
        (∫ u, Zfield D r i w lam x u a * Zfield D r i w lam y u a ∂μ) - m x a * m y a := by
      have j1 : Integrable (fun u => Zfield D r i w lam x u a * Zfield D r i w lam y u a) μ := by
        simpa only [Pi.mul_def] using (mZ x a).integrable_mul (mZ y a)
      have j2 : Integrable (fun u => Zfield D r i w lam x u a * m y a) μ :=
        ((mZ x a).integrable one_le_two).mul_const _
      have j3 : Integrable (fun u => m x a * Zfield D r i w lam y u a) μ :=
        ((mZ y a).integrable one_le_two).const_mul _
      have h : (fun u => (Zfield D r i w lam x u a - m x a) *
          (Zfield D r i w lam y u a - m y a)) = fun u =>
          Zfield D r i w lam x u a * Zfield D r i w lam y u a -
            Zfield D r i w lam x u a * m y a - m x a * Zfield D r i w lam y u a +
              m x a * m y a := by
        funext u
        ring
      have k1 : Integrable (fun u => Zfield D r i w lam x u a * Zfield D r i w lam y u a -
          Zfield D r i w lam x u a * m y a) μ := j1.sub j2
      have k2 : Integrable (fun u => Zfield D r i w lam x u a * Zfield D r i w lam y u a -
          Zfield D r i w lam x u a * m y a - m x a * Zfield D r i w lam y u a) μ := k1.sub j3
      rw [h, integral_add k2 (integrable_const _), integral_sub k1 j3, integral_sub j1 j2,
        integral_mul_const, integral_const_mul, hmean, hmean, integral_const, probReal_univ,
        one_smul]
      ring
    have hprod : ∫ u, Zfield D r i w lam x u a * Zfield D r i w lam y u a ∂μ =
        (∫ u, fq D r i w x u.q a * fq D r i w y u.q a ∂μ)
          - lam * (∫ u, fq D r i w x u.q a * fv hs r i w y (u.v i) a ∂μ)
          - lam * (∫ u, fv hs r i w x (u.v i) a * fq D r i w y u.q a ∂μ)
          + lam^2 * (∫ u, fv hs r i w x (u.v i) a * fv hs r i w y (u.v i) a ∂μ) := by
      have h : (fun u => Zfield D r i w lam x u a * Zfield D r i w lam y u a) = fun u =>
          fq D r i w x u.q a * fq D r i w y u.q a
            - lam * (fq D r i w x u.q a * fv hs r i w y (u.v i) a)
            - lam * (fv hs r i w x (u.v i) a * fq D r i w y u.q a)
            + lam^2 * (fv hs r i w x (u.v i) a * fv hs r i w y (u.v i) a) := by
        funext u
        simp only [Zfield, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have k1 : Integrable (fun u => fq D r i w x u.q a * fq D r i w y u.q a
          - lam * (fq D r i w x u.q a * fv hs r i w y (u.v i) a)) μ := i1.sub (i2.const_mul lam)
      have k2 : Integrable (fun u => fq D r i w x u.q a * fq D r i w y u.q a
          - lam * (fq D r i w x u.q a * fv hs r i w y (u.v i) a)
          - lam * (fv hs r i w x (u.v i) a * fq D r i w y u.q a)) μ := k1.sub (i3.const_mul lam)
      rw [h, integral_add k2 (i4.const_mul _), integral_sub k1 (i3.const_mul lam),
        integral_sub i1 (i2.const_mul lam), integral_const_mul, integral_const_mul,
        integral_const_mul]
    rw [hcov, hprod, hZm, hZm]
    have hl2 : lam^2 ≤ 4 := by
      have := abs_le.1 hlam
      nlinarith
    have b2 := (abs_mul lam _).trans_le (mul_le_mul hlam e2 (abs_nonneg _) zero_le_two)
    have b3 := (abs_mul lam _).trans_le (mul_le_mul hlam e3 (abs_nonneg _) zero_le_two)
    have b4 := (abs_mul (lam^2) _).trans_le (mul_le_mul
      ((abs_of_nonneg (sq_nonneg lam)).trans_le hl2) e4 (abs_nonneg _) (by norm_num))
    rw [abs_le] at e1 b2 b3 b4 ⊢
    constructor
    · nlinarith [e1.1, b2.2, b3.2, b4.1]
    · nlinarith [e1.2, b2.1, b3.1, b4.2]
  have hsum : (fun u => ⟪Zfield D r i w lam x u - m x, Zfield D r i w lam y u - m y⟫) = fun u =>
      ∑ a, (Zfield D r i w lam x u a - m x a) * (Zfield D r i w lam y u a - m y a) := by
    funext u
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  change |∫ u, ⟪Zfield D r i w lam x u - m x, Zfield D r i w lam y u - m y⟫ ∂μ| ≤ _
  rw [hsum, integral_finsetSum]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hcoord a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro a _
    have h1 := (mZ x a).sub (memLp_const (m x a))
    have h2 := (mZ y a).sub (memLp_const (m y a))
    simpa only [Pi.mul_def, Pi.sub_apply] using h1.integrable_mul h2

end SigmaModel.CalScalarBump
