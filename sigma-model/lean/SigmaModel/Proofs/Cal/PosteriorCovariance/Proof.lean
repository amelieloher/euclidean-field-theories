module

public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Induction
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Numbers
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Truncation

/-!
# Conditional covariance after any number of reverse steps
`CalPosteriorCovariance`, p.cal.posterior, P2:L4662–4666 and L4699–4707, from the single reverse
step `CalPosteriorStep` (P2:L4657–4699) and the support of the reverse kernels
`CalReverseStepSupport` (P2:L4654).

The covariance is split along the chain of levels into the covariances of the single steps
between the conditional means; each mean is replaced by a function of the sites near the
descendants of its set, and the errors are geometric in the depth below the starting level.
Tests with normalized fourth moments are then cut at an exponential height.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SigmaModel.CalPosteriorCovariance

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Cal.Rules}
  {i : Fin (s.J+1)} {A B : Finset (s.LevelSite true i)} {δ : ℕ} {M : ℝ}

/-- The covariance of the two tests under a law of runs. -/
@[expose] noncomputable def testCov (μ : Measure (Run s true)) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ) : ℝ :=
  (∫ z, f (t.field z) * g (t'.field z) ∂μ) -
    (∫ z, f (t.field z) ∂μ) * ∫ z, g (t'.field z) ∂μ

theorem testCov_comm (μ : Measure (Run s true)) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ) :
    testCov μ t t' f g = testCov μ t' t g f := by
  unfold testCov
  rw [mul_comm (∫ z, f (t.field z) ∂μ)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem isProbability_reverseRun (hM : E.Markov) (app : Bool) (i : Fin (s.J+1))
    (V : Level s true i) : IsProbabilityMeasure (E.reverseRun app i V) := by
  have := hM.2.2.2.2.2.2.1 i
  have := hM.2.2.2.2.1 i
  cases app
  · change IsProbabilityMeasure (E.givenV i V)
    infer_instance
  · change IsProbabilityMeasure (E.givenV i ∘ₘ E.appendReverse i V)
    infer_instance

/-- The bounded case when the two targets are ordered. -/
private theorem testCov_le_ordered (h : Frame E r i A B δ M) (app : Bool) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ)
    (hf : LocalTest hs true i A t f) (hg : LocalTest hs true i B t' g)
    (hf1 : ∀ q, |f q| ≤ 1) (hg1 : ∀ q, |g q| ≤ 1) (htt : t.level ≤ t'.level)
    (ho : t' = none → t = none) (ht' : t'.level ≤ i) (V : Level s true i)
    (hV : V ∈ startSupport D r true app i) :
    |testCov (E.reverseRun app i V) t t' f g| ≤ 19 * M := by
  have hM0 := h.nonneg
  have hc := covBound h t t' f g hf hg hf1 hg1 htt ho i ht' le_rfl
  have e0 : i.val - i.val = 0 := Nat.sub_self _
  cases app
  · have hV' : V ∈ levelSupport D r.t true i := hV
    have := hc V hV'
    rw [e0, pow_zero, mul_one] at this
    exact this.trans (by linarith)
  have hV' : V ∈ outputSupport s true i r.a₂ r.cut := hV
  have hAc : A.card ≤ A.card + B.card := Nat.le_add_right _ _
  have hBc : B.card ≤ A.card + B.card := Nat.le_add_left _ _
  have ht : t.level ≤ i := htt.trans ht'
  obtain ⟨F, hF, hF1, ⟨R, hR, hFloc⟩, hFe⟩ :=
    localised h A h.neA hAc t f hf hf1 i ht le_rfl
  obtain ⟨G, hG, hG1, ⟨R', hR', hGloc⟩, hGe⟩ :=
    localised h B h.neB hBc t' g hg hg1 i ht' le_rfl
  have := s.levelNeZero hs true i
  rw [e0, pow_zero, mul_one] at hR hR'
  rw [descendants_self] at hFloc hGloc
  set X := Compact.neighbourhood A R with hXdef
  set Y := Compact.neighbourhood B R' with hYdef
  have hXc : X.card ≤ A.card * (δ+1) ^ 2 * s.L ^ (2 * (i.val - i.val)) := by
    have := card_small (hs := hs) h.far (le_refl i) A R (by
      rw [e0, pow_zero, mul_one]
      omega)
    rwa [descendants_self] at this
  have hYc : Y.card ≤ B.card * (δ+1) ^ 2 * s.L ^ (2 * (i.val - i.val)) := by
    have := card_small (hs := hs) h.far (le_refl i) B R' (by
      rw [e0, pow_zero, mul_one]
      omega)
    rwa [descendants_self] at this
  have hsep : ∀ x ∈ X, ∀ y ∈ Y, δ * 3 ^ (i.val - i.val) ≤ 8 * siteDist x y := by
    intro x hx y hy
    have hs' := separation hs (le_refl i) A B δ h.sep R R' x y
      (by rwa [descendants_self]) (by rwa [descendants_self])
    rw [e0, pow_zero] at hs' ⊢
    have := h.far
    omega
  have : NeZero (s.sideAt true (ReverseStep.source (.inr i : ReverseStep s)).val) :=
    s.levelNeZero hs true _
  have hcov := h.cov (.inr i) (le_refl i) X Y
    (h.neA.mono (subset_neighbourhood _ _)) (h.neB.mono (subset_neighbourhood _ _))
    ((add_le_add hXc hYc).trans (le_of_eq (by
      simp only [ReverseStep.source]
      ring)))
    hsep F G hF hG hF1 hG1
    (fun q q' hq => hFloc q q' (by
      rwa [show descendants s hs true (ReverseStep.target (.inr i : ReverseStep s))
        (ReverseStep.source (.inr i)) X = X from descendants_self i X] at hq))
    (fun q q' hq => hGloc q q' (by
      rwa [show descendants s hs true (ReverseStep.target (.inr i : ReverseStep s))
        (ReverseStep.source (.inr i)) Y = Y from descendants_self i Y] at hq))
    V hV'
  have hd : i.val - (ReverseStep.source (.inr i : ReverseStep s)).val = 0 := e0
  rw [hd, pow_zero, mul_one] at hcov
  set κ : Measure (Level s true i) := E.appendReverse i V with hκ
  have : IsProbabilityMeasure κ := by
    have := h.markov.2.2.2.2.1 i
    rw [hκ]
    infer_instance
  have hcov' : |(∫ U, F U * G U ∂κ) - (∫ U, F U ∂κ) * ∫ U, G U ∂κ| ≤ M := hcov
  have hfm : Measurable fun z : Run s true => f (t.field z) := hf.1.comp (measurable_field t)
  have hgm : Measurable fun z : Run s true => g (t'.field z) := hg.1.comp (measurable_field t')
  have e1 : ∫ z, f (t.field z) ∂E.reverseRun true i V = ∫ U, levelMean E t f i U ∂κ :=
    integral_bind_givenV h.markov i κ hfm 1 fun z => hf1 _
  have e2 : ∫ z, g (t'.field z) ∂E.reverseRun true i V = ∫ U, levelMean E t' g i U ∂κ :=
    integral_bind_givenV h.markov i κ hgm 1 fun z => hg1 _
  have e3 : ∫ z, f (t.field z) * g (t'.field z) ∂E.reverseRun true i V =
      ∫ U, pairMean E t t' f g i U ∂κ :=
    integral_bind_givenV h.markov i κ (hfm.mul hgm) 1 fun z => abs_mul_le_one (hf1 _) (hg1 _)
  have hc' : ∀ U ∈ levelSupport D r.t true i,
      |pairMean E t t' f g i U - levelMean E t f i U * levelMean E t' g i U| ≤ 10 * M := by
    intro U hU
    have := hc U hU
    rwa [e0, pow_zero, mul_one] at this
  rw [e0, pow_zero, mul_one] at hFe hGe
  unfold testCov
  rw [e1, e2, e3]
  refine (abs_cov_step_le (h.appSupport V hV') (measurable_levelMean E t hf.1 _)
    (measurable_levelMean E t' hg.1 _) hF hG (measurable_pairMean E t t' hf.1 hg.1 _)
    (abs_levelMean_le h.markov t hf1 _) (abs_levelMean_le h.markov t' hg1 _) hF1 hG1
    (abs_pairMean_le h.markov t t' hf1 hg1 _) hFe hGe hc' hcov').trans (le_of_eq (by ring))

/-- Covariance decay for tests bounded by one, from the data of the iteration. -/
theorem testCov_le (h : Frame E r i A B δ M) (app : Bool) (t t' : Target s)
    (f : Level s true t.level → ℝ) (g : Level s true t'.level → ℝ)
    (hf : LocalTest hs true i A t f) (hg : LocalTest hs true i B t' g)
    (hf1 : ∀ q, |f q| ≤ 1) (hg1 : ∀ q, |g q| ≤ 1) (ht : t.level ≤ i) (ht' : t'.level ≤ i)
    (V : Level s true i) (hV : V ∈ startSupport D r true app i) :
    |testCov (E.reverseRun app i V) t t' f g| ≤ 19 * M := by
  by_cases hord : t.level ≤ t'.level ∧ (t' = none → t = none)
  · exact testCov_le_ordered h app t t' f g hf hg hf1 hg1 hord.1 hord.2 ht' V hV
  have hswap : t'.level ≤ t.level ∧ (t = none → t' = none) := by
    cases t with
    | none =>
      cases t' with
      | none => exact ⟨le_rfl, fun _ => rfl⟩
      | some k' => exact absurd ⟨Fin.zero_le _, fun e => nomatch e⟩ hord
    | some k =>
      refine ⟨?_, fun e => nomatch e⟩
      cases t' with
      | none => exact Fin.zero_le _
      | some k' =>
        rcases le_total k k' with hk | hk
        · exact absurd ⟨hk, fun e => nomatch e⟩ hord
        · exact hk
  rw [testCov_comm]
  exact testCov_le_ordered h.symm app t' t g f hg hf hg1 hf1 hswap.1 hswap.2 ht V hV

/-- The strength at a finer level is at most linear in the number of levels. -/
private theorem strength_le {CL H b b' : ℝ} {J i σ : ℕ} (hCL : 1 ≤ CL) (hb : 1 ≤ b)
    (hσ : σ ≤ i) (hi : i ≤ J) (hlow : (H + (J-i : ℕ)) / CL ≤ b)
    (hup : b' ≤ CL * (H + (J-σ : ℕ))) : b' ≤ CL ^ 2 * (1 + ((i - σ : ℕ) : ℝ)) * b := by
  have hCL0 : 0 < CL := lt_of_lt_of_le one_pos hCL
  have e : ((J - σ : ℕ) : ℝ) = ((J - i : ℕ) : ℝ) + ((i - σ : ℕ) : ℝ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [div_le_iff₀ hCL0] at hlow
  set d : ℝ := ((i - σ : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : H + ((J - σ : ℕ) : ℝ) ≤ b * CL + d := by
    rw [e]
    linarith
  have h2 : d ≤ CL * (d * b) := by
    calc d ≤ d * b := le_mul_of_one_le_right hd hb
      _ ≤ CL * (d * b) := le_mul_of_one_le_left (by positivity) hCL
  calc b' ≤ CL * (H + ((J - σ : ℕ) : ℝ)) := hup
    _ ≤ CL * (b * CL + CL * (d * b)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCL0.le
    _ = CL ^ 2 * (1 + d) * b := by ring

/-- One step bound at depth `d`, made summable in the depth. -/
private theorem step_number {C c CL K b b' x y : ℝ} {P L d δ : ℕ} {a : ℕ} (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hb' : 0 ≤ b') (hbb : b' ≤ CL ^ 2 * (1 + (d : ℝ)) * b) (hx : 0 ≤ x)
    (hL : 1 ≤ L) (hxa : x ≤ ((a * (δ+1) ^ 2 * L ^ (2 * d) : ℕ) : ℝ))
    (hy : (δ : ℝ) * 3 ^ d / 8 ≤ y)
    (hnum : (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * (1 + (δ : ℝ)) ^ (2 * P) *
        Real.exp (-(c / 8) * ((δ : ℝ) * 3 ^ d)) ≤
      K * (1 / 2) ^ d * Real.exp (-(c / 32) * δ)) :
    C * b' ^ P * (1 + x) ^ P * Real.exp (-c * y) ≤
      C * (CL ^ 2) ^ P * K * b ^ P * (1 + (a : ℝ)) ^ P * Real.exp (-(c / 32) * δ) *
        (1 / 2) ^ d := by
  set q : ℝ := (1 + (δ : ℝ)) ^ 2 * (L : ℝ) ^ (2 * d) with hq
  have hq1 : 1 ≤ q := by
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) (one_le_pow₀ (by exact_mod_cast hL))
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hx' : 1 + x ≤ (1 + (a : ℝ)) * q := by
    have e : ((a * (δ+1) ^ 2 * L ^ (2 * d) : ℕ) : ℝ) = a * q := by
      rw [hq]
      push_cast
      ring
    rw [e] at hxa
    linarith
  have hexp : Real.exp (-c * y) ≤ Real.exp (-(c / 8) * ((δ : ℝ) * 3 ^ d)) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hy hc
    linarith
  have hqP : q ^ P = (1 + (δ : ℝ)) ^ (2 * P) * ((L : ℝ) ^ (2 * d)) ^ P := by
    rw [hq, mul_pow, ← pow_mul]
  have h0 : 0 ≤ C * (CL ^ 2 * (1 + (d : ℝ)) * b) ^ P * ((1 + (a : ℝ)) * q) ^ P :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (hb'.trans hbb) _)) (pow_nonneg (by positivity) _)
  have hbase : 0 ≤ C * (CL ^ 2) ^ P * b ^ P * (1 + (a : ℝ)) ^ P := by
    have hb : 0 ≤ CL ^ 2 * b := by
      have h1 : 0 < 1 + (d : ℝ) := by positivity
      have h2 : 0 ≤ CL ^ 2 * b * (1 + (d : ℝ)) := by
        calc (0 : ℝ) ≤ b' := hb'
          _ ≤ CL ^ 2 * (1 + (d : ℝ)) * b := hbb
          _ = CL ^ 2 * b * (1 + (d : ℝ)) := by ring
      exact nonneg_of_mul_nonneg_left h2 h1
    have : C * (CL ^ 2) ^ P * b ^ P = C * (CL ^ 2 * b) ^ P := by
      rw [mul_pow (CL ^ 2), mul_assoc]
    rw [this]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hb _)) (pow_nonneg (by positivity) _)
  calc C * b' ^ P * (1 + x) ^ P * Real.exp (-c * y)
      ≤ C * (CL ^ 2 * (1 + (d : ℝ)) * b) ^ P * ((1 + (a : ℝ)) * q) ^ P *
          Real.exp (-(c / 8) * ((δ : ℝ) * 3 ^ d)) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hb' hbb P) hC) (pow_le_pow_left₀ (by linarith) hx' P)
          (pow_nonneg (by linarith) _)
          (mul_nonneg hC (pow_nonneg (hb'.trans hbb) _))) hexp (Real.exp_nonneg _) h0
    _ = (C * (CL ^ 2) ^ P * b ^ P * (1 + (a : ℝ)) ^ P) *
          ((1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * (1 + (δ : ℝ)) ^ (2 * P) *
            Real.exp (-(c / 8) * ((δ : ℝ) * 3 ^ d))) := by
        rw [mul_pow (1 + (a : ℝ)), hqP, mul_pow (CL ^ 2 * (1 + (d : ℝ))), mul_pow (CL ^ 2)]
        ring
    _ ≤ (C * (CL ^ 2) ^ P * b ^ P * (1 + (a : ℝ)) ^ P) *
          (K * (1 / 2) ^ d * Real.exp (-(c / 32) * δ)) :=
        mul_le_mul_of_nonneg_left hnum hbase
    _ = _ := by ring

/-- The one step bound at the level `σ`, in terms of the strength at the starting level `i`. -/
private theorem level_number {C c K CL C₀ H x y : ℝ} {P L J i σ δ a : ℕ} {b : ℕ → ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hC₀ : 0 < C₀) (hle : C₀ ≤ CL) (hCL : 1 ≤ CL) (hH : CL ≤ H)
    (hfloor : ∀ j ≤ J, H ≤ b j)
    (hclock : ∀ j ≤ J, (H + (J-j : ℕ)) / C₀ ≤ b j ∧ b j ≤ C₀ * (H + (J-j : ℕ)))
    (hσ : σ ≤ i) (hi : i ≤ J) (hL : 1 ≤ L) (hδ : 1 ≤ δ) (hx : 0 ≤ x)
    (hxa : x ≤ ((a * (δ+1) ^ 2 * L ^ (2 * (i - σ)) : ℕ) : ℝ))
    (hy : (δ : ℝ) * 3 ^ (i - σ) / 8 ≤ y)
    (hnum : ∀ t : ℝ, 1 ≤ t → ∀ d : ℕ,
      (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * (1 + t) ^ (2 * P) *
          Real.exp (-(c / 8) * (t * 3 ^ d)) ≤
        K * (1 / 2) ^ d * Real.exp (-(c / 8 / 4) * t)) :
    C * (b σ) ^ P * (1 + x) ^ P * Real.exp (-c * y) ≤
      C * (CL ^ 2) ^ P * K * (b i) ^ P * (1 + (a : ℝ)) ^ P * Real.exp (-(c / 32) * δ) *
        (1 / 2) ^ (i - σ) := by
  have hH1 : 1 ≤ H := hCL.trans hH
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hσJ : σ ≤ J := hσ.trans hi
  have hbσ : 0 ≤ b σ := hH0.trans (hfloor _ hσJ)
  have hstr : b σ ≤ CL ^ 2 * (1 + ((i - σ : ℕ) : ℝ)) * b i := by
    refine strength_le (H := H) (J := J) hCL (hH1.trans (hfloor _ hi)) hσ hi ?_ ?_
    · refine le_trans ?_ (hclock _ hi).1
      exact div_le_div_of_nonneg_left (add_nonneg hH0 (Nat.cast_nonneg _)) hC₀ hle
    · exact (hclock _ hσJ).2.trans
        (mul_le_mul_of_nonneg_right hle (add_nonneg hH0 (Nat.cast_nonneg _)))
  have hn := hnum δ (by exact_mod_cast hδ) (i - σ)
  rw [show c / 8 / 4 = c / 32 by ring] at hn
  exact step_number hC hc hbσ hstr hx hL hxa hy hn

private theorem le_setDistance_siteDist {R : ℕ} (X Y : Finset (Site R R)) :
    ∀ a ∈ X, ∀ b ∈ Y, Hist.setDistance X Y ≤ siteDist a b := by
  intro a ha b hb
  have hab : (a, b) ∈ X ×ˢ Y := Finset.mem_product.mpr ⟨ha, hb⟩
  unfold Hist.setDistance
  rw [dite_eq_left ⟨_, hab⟩]
  exact Finset.inf'_le _ hab

private theorem le_setDistance {R : ℕ} {X Y : Finset (Site R R)} (hX : X.Nonempty)
    (hY : Y.Nonempty) (m : ℕ) (h : ∀ x ∈ X, ∀ y ∈ Y, m ≤ 8 * siteDist x y) :
    m ≤ 8 * Hist.setDistance X Y := by
  have hne : (X ×ˢ Y).Nonempty := hX.product hY
  unfold Hist.setDistance
  rw [dite_eq_left hne]
  obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_inf' hne fun xy => siteDist xy.1 xy.2
  rw [e]
  rw [Finset.mem_product] at hp
  exact h _ hp.1 _ hp.2

/-- The truncation of a test at height `T`, rescaled to be bounded by one. -/
private theorem localTest_cut {Z : Finset (s.LevelSite true i)} {t : Target s}
    {f : Level s true t.level → ℝ} (hf : LocalTest hs true i Z t f) (T : ℝ) :
    LocalTest hs true i Z t fun q => max (-T) (min (f q) T) / T :=
  ⟨(measurable_const.max (hf.1.min measurable_const)).div_const T,
    fun q q' h => by dsimp only; rw [hf.2 q q' h]⟩

private theorem abs_cut_le {x T : ℝ} (hT : 0 < T) : |max (-T) (min x T) / T| ≤ 1 := by
  rw [abs_div, abs_of_pos hT, div_le_one hT, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- From tests bounded by one to tests with normalized fourth moments (P2:L4707). -/
private theorem testCov_of_fourth {μ : Measure (Run s true)} [IsProbabilityMeasure μ]
    {t t' : Target s} {f : Level s true t.level → ℝ} {g : Level s true t'.level → ℝ}
    (hf : LocalTest hs true i A t f) (hg : LocalTest hs true i B t' g)
    (hf4 : MemLp (f ∘ t.field) 4 μ ∧ euclidLp μ 4 (f ∘ t.field) ≤ 1)
    (hg4 : MemLp (g ∘ t'.field) 4 μ ∧ euclidLp μ 4 (g ∘ t'.field) ≤ 1)
    {W κ x : ℝ} (hW : 1 ≤ W) (hκ : 0 ≤ κ) (hx : 0 ≤ x)
    (hbdd : ∀ (f' : Level s true t.level → ℝ) (g' : Level s true t'.level → ℝ),
      LocalTest hs true i A t f' → LocalTest hs true i B t' g' → (∀ q, |f' q| ≤ 1) →
      (∀ q, |g' q| ≤ 1) → |testCov μ t t' f' g'| ≤ κ * W * Real.exp (-x)) :
    |testCov μ t t' f g| ≤ (κ + 4) * W * Real.exp (-(x / 4)) := by
  set T := Real.exp (x / 4) with hTdef
  have hT : 0 < T := Real.exp_pos _
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) = 4 := by norm_num
  have nf := integral_pow_four_le_one hf4.1 (by
    have := hf4.2
    unfold euclidLp at this
    rwa [h4] at this)
  have ng := integral_pow_four_le_one hg4.1 (by
    have := hg4.2
    unfold euclidLp at this
    rwa [h4] at this)
  have htr := abs_cov_sub_cov_clamp_le (μ := μ) (X := fun z => f (t.field z))
    (Y := fun z => g (t'.field z)) (hf.1.comp (measurable_field t))
    (hg.1.comp (measurable_field t')) nf.1 nf.2 ng.1 ng.2 hT
  have hb := hbdd _ _ (localTest_cut hf T) (localTest_cut hg T) (fun q => abs_cut_le hT)
    (fun q => abs_cut_le hT)
  have e : (∫ z, max (-T) (min (f (t.field z)) T) * max (-T) (min (g (t'.field z)) T) ∂μ) -
      (∫ z, max (-T) (min (f (t.field z)) T) ∂μ) *
        (∫ z, max (-T) (min (g (t'.field z)) T) ∂μ) =
      T ^ 2 * testCov μ t t' (fun q => max (-T) (min (f q) T) / T)
        (fun q => max (-T) (min (g q) T) / T) := by
    unfold testCov
    simp only [div_mul_div_comm, integral_div]
    field_simp
  rw [e] at htr
  have h1 : |T ^ 2 * testCov μ t t' (fun q => max (-T) (min (f q) T) / T)
      (fun q => max (-T) (min (g q) T) / T)| ≤ κ * W * Real.exp (-(x / 4)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg T)]
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg T)).trans ?_
    have e2 : T ^ 2 * (κ * W * Real.exp (-x)) = κ * W * Real.exp (-(x / 2)) := by
      rw [hTdef, sq, show -(x / 2) = x / 4 + x / 4 + -x by ring, Real.exp_add, Real.exp_add]
      ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ (by linarith))
    rw [Real.exp_le_exp]
    linarith
  have h2 : 4 / T ≤ 4 * W * Real.exp (-(x / 4)) := by
    rw [hTdef, Real.exp_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (Real.exp_nonneg _))
  change |testCov μ t t' f g - _| ≤ _ at htr
  have h3 := abs_sub_abs_le_abs_sub (testCov μ t t' f g)
    (T ^ 2 * testCov μ t t' (fun q => max (-T) (min (f q) T) / T)
      (fun q => max (-T) (min (g q) T) / T))
  have e4 : (κ + 4) * W * Real.exp (-(x / 4)) =
      κ * W * Real.exp (-(x / 4)) + 4 * W * Real.exp (-(x / 4)) := by ring
  rw [e4]
  linarith

end SigmaModel.CalPosteriorCovariance

namespace SigmaModel

open Compact Stiff Cal CalPosteriorCovariance

/-- `CalPosteriorCovariance` from the single reverse step and the support of the reverse
kernels. P2:L4662–4666, L4699–4707. -/
theorem CalPosteriorCovariance.proof_of (h₁ : CalPosteriorStep.Stmt)
    (h₂ : CalReverseStepSupport.Stmt) : CalPosteriorCovariance.Stmt := by
  refine Cal.forLargeRules_mono (fun r hr hstep => ?_) h₁
  obtain ⟨C, c, P, hC, hc, H₀, hH₀, hstep⟩ := hstep
  obtain ⟨H₁, -, hsupp⟩ := h₂ r hr
  obtain ⟨-, hrL, -, -, -, -, -, -, -, -, -, -, -, -, hrCL, -⟩ := hr
  set CL : ℝ := max r.CL 1 with hCLdef
  have hCL1 : 1 ≤ CL := le_max_right _ _
  obtain ⟨K, hK, hnum⟩ := depth_bound (c := c / 8) (by positivity) P r.L (by omega)
  set K₀ : ℝ := C * (CL ^ 2) ^ P * K with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  set C₁ : ℝ := max (19 * K₀) (2 * Real.exp (c / 32 * 48)) with hC₁def
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁ + 4, c / 128, P, by positivity, by positivity, max (max H₀ H₁) CL,
    le_trans hCL1 (le_max_right _ _), ?_⟩
  intro s hs D hH E hE app i A B hA hB j k hj hk f g hf hg hf4 hg4 V hV
  have hH0 : H₀ ≤ s.H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH1 : H₁ ≤ s.H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHCL : CL ≤ s.H := le_trans (le_max_right _ _) hH
  have hE' := hE
  obtain ⟨hCI, -, -, hM, hRev, hLaw, -, -, -, hApp⟩ := hE'
  have hCI' := hCI
  obtain ⟨-, hsL, -, -, -, -, -, -, -, hClock, -⟩ := hCI'
  have hfloor := hClock.2.2.1
  have hclock := hClock.2.2.2.2.1
  have hiJ : i.val ≤ s.J := by omega
  set b : ℝ := D.b i.val with hbdef
  have hb1 : 1 ≤ b := le_trans (le_trans hCL1 hHCL) (hfloor _ hiJ)
  have := s.levelNeZero hs true i
  set δ := Hist.setDistance A B with hδdef
  set N : ℝ := 1 + (A.card : ℝ) + B.card with hNdef
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) ≤ (A.card : ℝ) + B.card := by positivity
    linarith
  set W : ℝ := b ^ P * N ^ P with hWdef
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hN1)
  have hμ := isProbability_reverseRun hM app i V
  have key : ∀ (f' : Level s true j.level → ℝ) (g' : Level s true k.level → ℝ),
      LocalTest hs true i A j f' → LocalTest hs true i B k g' → (∀ q, |f' q| ≤ 1) →
      (∀ q, |g' q| ≤ 1) → |testCov (E.reverseRun app i V) j k f' g'| ≤
        C₁ * W * Real.exp (-(c / 32 * δ)) := by
    intro f' g' hf' hg' hf1 hg1
    by_cases hδ : δ < 48
    · have h2 : |testCov (E.reverseRun app i V) j k f' g'| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        have a := abs_integral_le_one (κ := E.reverseRun app i V)
          (a := fun z => f' (j.field z) * g' (k.field z))
          fun z => abs_mul_le_one (hf1 _) (hg1 _)
        have b' := abs_integral_le_one (κ := E.reverseRun app i V)
          (a := fun z => f' (j.field z)) fun z => hf1 _
        have c' := abs_integral_le_one (κ := E.reverseRun app i V)
          (a := fun z => g' (k.field z)) fun z => hg1 _
        have := abs_mul_le_one b' c'
        linarith
      have h48 : (δ : ℝ) ≤ 48 := by exact_mod_cast (by omega : δ ≤ 48)
      have h3 : 2 ≤ C₁ * Real.exp (-(c / 32 * δ)) := by
        have h4 : 2 * Real.exp (c / 32 * 48) * Real.exp (-(c / 32 * δ)) ≤
            C₁ * Real.exp (-(c / 32 * δ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
        refine le_trans ?_ h4
        rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right zero_le_two (Real.one_le_exp ?_)
        have := mul_le_mul_of_nonneg_left h48 (show 0 ≤ c / 32 by positivity)
        linarith
      refine h2.trans (h3.trans ?_)
      rw [mul_right_comm]
      exact le_mul_of_one_le_right (mul_nonneg hC₁.le (Real.exp_nonneg _)) hW1
    rw [not_lt] at hδ
    set M : ℝ := K₀ * b ^ P * N ^ P * Real.exp (-(c / 32) * δ) with hMdef
    have hM0 : 0 ≤ M := by positivity
    have num : ∀ σ : Fin (s.J+1), σ ≤ i → ∀ (a : ℕ) (x y : ℝ), a = A.card + B.card →
        0 ≤ x → x ≤ ((a * (δ+1) ^ 2 * s.L ^ (2 * (i.val - σ.val)) : ℕ) : ℝ) →
        (δ : ℝ) * 3 ^ (i.val - σ.val) / 8 ≤ y →
        C * (D.b σ.val) ^ P * (1 + x) ^ P * Real.exp (-c * y) ≤
          M * (1/2) ^ (i.val - σ.val) := by
      intro σ hσ a x y ha hx hxa hy
      rw [hsL] at hxa
      refine (level_number (b := fun n : ℕ => D.b n) hC.le hc.le hrCL (le_max_left _ _) hCL1
        hHCL hfloor (fun n hn => (hclock n hn).2) hσ hiJ (by omega : 1 ≤ r.L)
        (by omega : 1 ≤ δ) hx hxa hy hnum).trans (le_of_eq ?_)
      rw [hMdef, hK₀def, hbdef, hNdef, ha]
      push_cast
      ring
    have frame : Frame E r i A B δ M := by
      refine
        { markov := hM
          law := hLaw
          support := fun m V hV => ?_
          appSupport := fun V hV => mem_ae_iff.mpr (hApp i V hV)
          scale := hsL ▸ hrL
          far := hδ
          sep := le_setDistance_siteDist A B
          neA := hA
          neB := hB
          nonneg := hM0
          agree := ?_
          cov := ?_ }
      · let := (D.steps true m).order
        have h := (hsupp s hs D hH1 hCI true m).1 V hV
        dsimp only at h
        rw [← hRev.2.1 m V hV] at h
        exact ⟨h.1, mem_ae_iff.mpr h.2⟩
      · intro u hu
        have := s.levelNeZero hs true u.source
        intro X hX hcard F hF hF1 hloc V hV V' hV' heq
        refine ((hstep s hs D hH0 E hE u X hX F hF hF1 hloc).1 V V' hV hV' _ heq).trans ?_
        refine num u.source hu _ _ _ rfl (Nat.cast_nonneg _) (by exact_mod_cast hcard) ?_
        rw [div_le_iff₀ (by norm_num)]
        have : δ * 3 ^ (i.val - u.source.val) ≤ rad δ (i.val - u.source.val) * 8 := by
          unfold rad
          omega
        exact_mod_cast this
      · intro u hu
        have := s.levelNeZero hs true u.source
        intro X Y hX hY hcard hsep F G hF hG hF1 hG1 hFloc hGloc V hV
        refine ((hstep s hs D hH0 E hE u X hX F hF hF1 hFloc).2 Y hY G hG hG1 hGloc V
          hV).trans ?_
        rw [add_assoc (1 : ℝ)]
        refine num u.source hu _ _ _ rfl (by positivity) (by exact_mod_cast hcard) ?_
        rw [div_le_iff₀ (by norm_num), mul_comm _ (8 : ℝ)]
        exact_mod_cast le_setDistance hX hY _ hsep
    refine (testCov_le frame app j k f' g' hf' hg' hf1 hg1 hj hk V hV).trans ?_
    have e : 19 * M = 19 * K₀ * W * Real.exp (-(c / 32 * δ)) := by
      rw [hMdef, hWdef, neg_mul]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans zero_le_one hW1)) (Real.exp_nonneg _)
  have final := testCov_of_fourth (μ := E.reverseRun app i V) hf hg (hf4 V hV) (hg4 V hV) hW1
    hC₁.le (x := c / 32 * δ) (by positivity) key
  refine final.trans (le_of_eq ?_)
  rw [hWdef, show -(c / 32 * (δ : ℝ) / 4) = -(c / 128) * δ by ring]
  ring

end SigmaModel
