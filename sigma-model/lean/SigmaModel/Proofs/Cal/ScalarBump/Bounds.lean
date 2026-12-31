module

public import SigmaModel.Proofs.Cal.ScalarBump.Alignment

/-!
# Moments, agreement and covariance of the two observables, for `CalScalarBump`

P2:L5113–5124 with `CalScalarMoments`, `CalPosteriorAgreement` and
`CalPosteriorCovariance`.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

include hs in
theorem anc_comp {h i k : Fin (s.J+1)} (hhi : h ≤ i) (hik : i ≤ k) (z : s.LevelSite true h) :
    Cal.ancestor s true i k (Cal.ancestor s true h i z) = Cal.ancestor s true h k z := by
  refine level_induction (i := i) (P := fun k _ =>
    Cal.ancestor s true i k (Cal.ancestor s true h i z) = Cal.ancestor s true h k z) ?_ ?_ k hik
  · exact anc_self hs i _
  · intro m him ih
    rw [anc_succ hs m him, anc_succ hs m (hhi.trans him), ih]

theorem bumpAverage_congr {i k : Fin (s.J+1)} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f g : s.LevelSite true i → F) (x : s.LevelSite true k)
    (h : ∀ y, Cal.ancestor s true i k y = x → f y = g y) :
    bumpAverage s hs true r.φ i k f x = bumpAverage s hs true r.φ i k g x := by
  unfold bumpAverage
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Cal.ancestor s true i k y = x
  · rw [h y hy]
  · rw [weight_of_ne hs r.φ hy, zero_smul, zero_smul]

theorem mem_descendants_singleton {i k : Fin (s.J+1)} (x : s.LevelSite true k)
    (y : s.LevelSite true i) :
    y ∈ descendants s hs true i k {x} ↔ Cal.ancestor s true i k y = x := by
  unfold descendants
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]

theorem fv_local (i k : Fin (s.J+1)) (x : s.LevelSite true k) (v v' : Level s true i)
    (h : Set.EqOn v v' (descendants s hs true i k {x})) : fv hs r i k x v = fv hs r i k x v' := by
  refine bumpAverage_congr _ _ x fun y hy => ?_
  rw [h (Finset.mem_coe.2 ((mem_descendants_singleton x y).2 hy))]

theorem fq_local {i k : Fin (s.J+1)} (hik : i ≤ k) (x : s.LevelSite true k)
    (q q' : Level s true 0) (h : Set.EqOn q q' (descendants s hs true 0 k {x})) :
    fq D r i k x q = fq D r i k x q' := by
  refine bumpAverage_congr _ _ x fun y hy => ?_
  congr 2
  unfold Cal.average
  change (_ : ℝ)⁻¹ • ∑ z ∈ descendants s hs true 0 i {y}, _ =
    (_ : ℝ)⁻¹ • ∑ z ∈ descendants s hs true 0 i {y}, _
  refine congrArg _ (Finset.sum_congr rfl fun z hz => ?_)
  have hz' : Cal.ancestor s true 0 k z = x := by
    rw [← anc_comp (hs := hs) (Fin.zero_le i) hik z,
      (mem_descendants_singleton y z).1 hz, hy]
  rw [h (Finset.mem_coe.2 ((mem_descendants_singleton x z).2 hz'))]

theorem eLpNorm_bumpAverage_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)}
    (hik : i ≤ k) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Ω → s.LevelSite true i → Amb s.n) {c : ℝ≥0∞}
    (hc : ∀ y, eLpNorm (fun ω => f ω y) p μ ≤ c) (x : s.LevelSite true k) :
    eLpNorm (fun ω => bumpAverage s hs true r.φ i k (f ω) x) p μ ≤ c := by
  let := s.levelNeZero hs true i
  have hφ : IsBump r.φ := hr.2.2.2.1
  have hL : 10 ≤ s.L := by rw [hE.1.2.1]; exact hr.2.1
  have hw := weight_nonneg hs r.φ hφ i k x
  have h : (fun ω => bumpAverage s hs true r.φ i k (f ω) x) =
      ∑ y, bumpWeight s hs true r.φ i k x y • fun ω => f ω y := by
    funext ω
    simp only [bumpAverage, Finset.sum_apply, Pi.smul_apply]
  rw [h]
  refine (eLpNorm_sum_le hp).trans ?_
  calc ∑ y, eLpNorm (bumpWeight s hs true r.φ i k x y • fun ω => f ω y) p μ
      ≤ ∑ y, ENNReal.ofReal (bumpWeight s hs true r.φ i k x y) * c := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw y)]
        exact mul_le_mul_right (hc y) _
    _ = c := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ => hw y,
          weight_sum hs r.φ hφ (legal hE) hL hik x, ENNReal.ofReal_one, one_mul]

theorem scaled_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    {X : Ω → Amb s.n} (hX : MemLp X q μ) {b ν C : ℝ} (hb : 0 < b)
    (h : euclidLp μ q.toNNReal X ≤ C * b ^ ν) (hq : (q.toNNReal : ℝ≥0∞) = q) :
    eLpNorm (b ^ (-ν) • X) q μ ≤ ENNReal.ofReal C := by
  have hc0 : 0 < b ^ (-ν) := Real.rpow_pos_of_pos hb _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hc0.le]
  unfold euclidLp at h
  rw [hq] at h
  have h3 : eLpNorm X q μ ≤ ENNReal.ofReal (C * b ^ ν) :=
    (ENNReal.ofReal_toReal hX.eLpNorm_lt_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal h)
  refine (mul_le_mul_right h3 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc0.le]
  congr 1
  rw [Real.rpow_neg hb.le]
  have := (Real.rpow_pos_of_pos hb ν).ne'
  field_simp

/-- The normalised block spin has the moments of the block spin. -/
theorem moment_fq (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w)
    (V : Level s true w) {q : ℝ≥0} (hq : 1 ≤ q) {C : ℝ} (hb : 0 < D.b i.val)
    (h : fieldLpLe (E.givenV w V) q (fun z x => z.X hs i x)
      (C * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1))
    (x : s.LevelSite true w) :
    eLpNorm (fun z => fq D r i w x z.q) q (E.givenV w V) ≤ ENNReal.ofReal C := by
  have hmin : min i.val w.val = i.val := min_eq_left hiw
  rw [hmin] at h
  refine eLpNorm_bumpAverage_le hr hE hiw (p := (q : ℝ≥0∞)) (by exact_mod_cast hq)
    (fun (z : Run s true) y => z.U D i y) (c := ENNReal.ofReal C) (fun y => ?_) x
  exact scaled_norm (s := s) (h y).1 hb (h y).2 rfl

/-- A test of one finer field below one site, with a fourth moment bound at every start. -/
structure LocalObs (E : Reference D true) (r : Rules) (w : Fin (s.J+1))
    (x : s.LevelSite true w) (K : ℝ) (jt : Target s)
    (h : Level s true jt.level → Amb s.n) : Prop where
  level : jt.level ≤ w
  meas : Measurable h
  dep : ∀ q q', Set.EqOn q q' (descendants s hs true jt.level w {x}) → h q = h q'
  four : ∀ V ∈ levelSupport D r.t true w,
    eLpNorm (fun z => h (jt.field z)) 4 (E.givenV w V) ≤ ENNReal.ofReal K

namespace LocalObs

variable {w : Fin (s.J+1)} {x : s.LevelSite true w} {K : ℝ} {jt : Target s}
  {h : Level s true jt.level → Amb s.n}

theorem coord_le (hE : E.Valid r) (H : LocalObs E r w x K jt h) (hK : 0 < K) (a : Fin s.n)
    (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) :
    MemLp (fun z => h (jt.field z) a / K) 4 (E.givenV w V) ∧
      euclidLp (E.givenV w V) 4 (fun z => h (jt.field z) a / K) ≤ 1 := by
  have := givenV_prob hE w V
  have hm : Measurable (fun z : Run s true => h (jt.field z) a / K) :=
    (((EuclideanSpace.proj a).continuous.measurable.comp
      (H.meas.comp (measurable_field jt))).div_const K)
  have h1 : eLpNorm (fun z => h (jt.field z) a / K) 4 (E.givenV w V) ≤ 1 := by
    have h2 : eLpNorm (fun z => h (jt.field z) a / K) 4 (E.givenV w V) ≤
        eLpNorm (K⁻¹ • fun z => h (jt.field z)) 4 (E.givenV w V) := by
      refine eLpNorm_mono hm.aestronglyMeasurable fun z => ?_
      rw [Pi.smul_apply, norm_smul, norm_div, norm_inv, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ a) (inv_nonneg.2 (norm_nonneg _))
    refine h2.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.2 hK.le)]
    refine (mul_le_mul_right (H.four V hV) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hK.le), inv_mul_cancel₀ hK.ne', ENNReal.ofReal_one]
  refine ⟨h1.trans_lt ENNReal.one_lt_top, ?_⟩
  unfold euclidLp
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact h1)

theorem localTest (H : LocalObs E r w x K jt h) (a : Fin s.n) :
    LocalTest hs true w {x} jt (fun q => h q a / K) :=
  ⟨((EuclideanSpace.proj a).continuous.measurable.comp H.meas).div_const K,
    fun q q' hq => congrArg (fun v : Amb s.n => v a / K) (H.dep q q' hq)⟩

end LocalObs

theorem setDistance_singleton {R : ℕ} (x y : Site R R) :
    Hist.setDistance {x} {y} = siteDist x y := by
  unfold Hist.setDistance
  simp

/-- The conclusion of `CalPosteriorAgreement` at fixed rules and constants. -/
@[expose] def Agreement (E : Reference D true) (r : Rules) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ (app : Bool) (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
    ∀ (A : Finset (s.LevelSite true i)), A.Nonempty →
    ∀ j : Target s, j.level ≤ i →
    ∀ f : Level s true j.level → ℝ,
      LocalTest hs true i A j f → FourthBound r E app i j f →
    ∀ V V', V ∈ startSupport D r true app i → V' ∈ startSupport D r true app i →
    ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
      |(∫ z, f (j.field z) ∂E.reverseRun app i V) -
        ∫ z, f (j.field z) ∂E.reverseRun app i V'| ≤
          C * (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius)

/-- The conclusion of `CalPosteriorCovariance` at fixed rules and constants. -/
@[expose] def Covariance (E : Reference D true) (r : Rules) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ (app : Bool) (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
    ∀ (A B : Finset (s.LevelSite true i)), A.Nonempty → B.Nonempty →
    ∀ j k : Target s, j.level ≤ i → k.level ≤ i →
    ∀ (f : Level s true j.level → ℝ) (g : Level s true k.level → ℝ),
      LocalTest hs true i A j f → LocalTest hs true i B k g →
      FourthBound r E app i j f → FourthBound r E app i k g →
    ∀ V ∈ startSupport D r true app i,
      let μ := E.reverseRun app i V
      |(∫ z, f (j.field z) * g (k.field z) ∂μ) -
        (∫ z, f (j.field z) ∂μ)*(∫ z, g (k.field z) ∂μ)| ≤
        C * (D.b i.val)^P * (1+(A.card : ℝ)+B.card)^P *
          Real.exp (-c*Hist.setDistance A B)

theorem coord_agree (hE : E.Valid r) {C c : ℝ} {P : ℕ} (hA : Agreement E r C c P)
    {w : Fin (s.J+1)} {x : s.LevelSite true w} {K : ℝ} (hK : 0 < K) {jt : Target s}
    {h : Level s true jt.level → Amb s.n} (H : LocalObs E r w x K jt h)
    (V V' : Level s true w) (hV : V ∈ levelSupport D r.t true w)
    (hV' : V' ∈ levelSupport D r.t true w) (radius : ℕ)
    (heq : letI := s.levelNeZero hs true w
      Set.EqOn V V' (Compact.neighbourhood {x} radius)) (a : Fin s.n) :
    |(∫ z, h (jt.field z) a ∂E.givenV w V) - ∫ z, h (jt.field z) a ∂E.givenV w V'| ≤
      K * (C * (D.b w.val)^P * 2^P * Real.exp (-c*radius)) := by
  have h4 (app : Bool) (happ : app = false) :
      FourthBound r E app w jt (fun q => h q a / K) := by
    subst happ
    intro U hU
    exact H.coord_le hE hK a U hU
  have h1 := hA false w {x} (Finset.singleton_nonempty x) jt H.level _ (H.localTest a)
    (h4 false rfl) V V' hV hV' radius heq
  have h2 (U : Level s true w) : E.reverseRun false w U = E.givenV w U := rfl
  simp only [h2, integral_div, Finset.card_singleton, Nat.cast_one] at h1
  rw [← sub_div, abs_div, abs_of_pos hK, div_le_iff₀ hK] at h1
  refine h1.trans_eq ?_
  rw [mul_comm K, one_add_one_eq_two]

theorem coord_cov (hE : E.Valid r) {C c : ℝ} {P : ℕ} (hA : Covariance E r C c P)
    {w : Fin (s.J+1)} {x y : s.LevelSite true w} {K : ℝ} (hK : 0 < K) {jt kt : Target s}
    {h : Level s true jt.level → Amb s.n} {g : Level s true kt.level → Amb s.n}
    (H : LocalObs E r w x K jt h) (G : LocalObs E r w y K kt g)
    (V : Level s true w) (hV : V ∈ levelSupport D r.t true w) (a : Fin s.n) :
    |(∫ z, h (jt.field z) a * g (kt.field z) a ∂E.givenV w V) -
      (∫ z, h (jt.field z) a ∂E.givenV w V) * ∫ z, g (kt.field z) a ∂E.givenV w V| ≤
      K^2 * (C * (D.b w.val)^P * 3^P * Real.exp (-c*siteDist x y)) := by
  have h4 (z : s.LevelSite true w) (lt : Target s) (f : Level s true lt.level → Amb s.n)
      (F : LocalObs E r w z K lt f) : FourthBound r E false w lt (fun q => f q a / K) :=
    fun U hU => F.coord_le hE hK a U hU
  have h1 := hA false w {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
    jt kt H.level G.level _ _ (H.localTest a) (G.localTest a) (h4 x jt h H) (h4 y kt g G) V hV
  have h2 : E.reverseRun false w V = E.givenV w V := rfl
  have h3 (z : Run s true) : h (jt.field z) a / K * (g (kt.field z) a / K) =
      h (jt.field z) a * g (kt.field z) a / K^2 := by ring
  have h5 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
  simp only [h2, h3, integral_div, Finset.card_singleton, Nat.cast_one,
    setDistance_singleton, h5] at h1
  have h6 (p q t : ℝ) : p / K^2 - q / K * (t / K) = (p - q * t) / K^2 := by ring
  rw [h6, abs_div, abs_of_pos (pow_pos hK 2), div_le_iff₀ (pow_pos hK 2)] at h1
  exact h1.trans_eq (mul_comm _ _)

end SigmaModel.CalScalarBump
