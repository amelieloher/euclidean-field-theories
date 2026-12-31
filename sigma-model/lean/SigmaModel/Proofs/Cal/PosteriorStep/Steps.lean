module

public import SigmaModel.Proofs.Cal.PosteriorStep.Residual
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Defs.Hist.Observation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# The two kinds of reverse steps of `CalPosteriorStep` (P2:L4672–4700)

`undo_step` is a reverse step which only undoes histories: the initial step and the appended
cutoffs. `level_step` draws the residual field and then undoes the histories. Its agreement compares
the two residual laws on the sites near the test, and its covariance splits into the covariance
under the histories and the covariance of the conditional means under the residual field.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPosteriorStep

open Compact Hist Cal CalReverseMGF

/-- A step which only undoes histories: agreement and covariance of tests of the sites `A`, `B`. -/
theorem undo_step {R n : ℕ} [NeZero R] {J : Type} [Fintype J] [LinearOrder J]
    {d : StepData (Site R R) Empty (Site R R) J n} (hblock : d.block = id) {E v : ℝ}
    (F : HistoryFacts d E v) (V : Config (Site R R) n) (hV : Hist.spinState V ∈ d.chart)
    (A : Finset (Site R R)) (hA : A.Nonempty) (f : Config (Site R R) n → ℝ) (hf : Measurable f)
    (hf1 : ∀ q, |f q| ≤ 1) (hfl : ∀ q q', Set.EqOn q q' A → f q = f q') :
    (∀ V', Hist.spinState V' ∈ d.chart → ∀ radius : ℕ,
      Set.EqOn V V' (Compact.neighbourhood A radius) →
      |(∫ q, f q ∂(d.weights ∅).reverse (Hist.spinState V)) -
        ∫ q, f q ∂(d.weights ∅).reverse (Hist.spinState V')| ≤
          E * A.card * Real.exp (-v*radius)) ∧
    ∀ (B : Finset (Site R R)), B.Nonempty → ∀ g : Config (Site R R) n → ℝ, Measurable g →
      (∀ q, |g q| ≤ 1) → (∀ q q', Set.EqOn q q' B → g q = g q') →
      |(∫ q, f q * g q ∂(d.weights ∅).reverse (Hist.spinState V)) -
        (∫ q, f q ∂(d.weights ∅).reverse (Hist.spinState V)) *
          ∫ q, g q ∂(d.weights ∅).reverse (Hist.spinState V)| ≤
        E * A.card * Real.exp (-v*Hist.setDistance A B) := by
  have hint : ∀ (V : Config (Site R R) n) (H : Config (Site R R) n → ℝ), Measurable H →
      ∫ q, H q ∂(d.weights ∅).reverse (Hist.spinState V) =
        ∫ γ, H ((d.weights ∅).undo (Hist.spinState V) γ) ∂d.π ∅ (Hist.spinState V) :=
    fun V H hH => by
      have hm : Measurable ((d.weights ∅).undo (Hist.spinState V)) :=
        F.undo_meas.comp measurable_prodMk_left
      exact integral_map hm.aemeasurable hH.aestronglyMeasurable
  have hmean : ∀ (V : Config (Site R R) n) (A : Finset (Site R R))
      (f : Config (Site R R) n → ℝ), Measurable f → (∀ q q', Set.EqOn q q' A → f q = f q') →
      ∫ q, f q ∂(d.weights ∅).reverse (Hist.spinState V) =
        windowMean d A (fun u => f (glue A V u)) (Hist.spinState V) := by
    intro V' A f hf hfl
    rw [hint V' f hf]
    exact integral_congr_ae (ae_of_all _ fun γ => (hfl _ _ fun x hx => by
      have hx' : x ∈ A := hx
      rw [glue_of_mem V' _ hx']
      rfl))
  have hsub : ∀ (A : Finset (Site R R)), ∀ x ∈ A, d.block x ∈ A := fun A x hx => by
    rw [hblock]; exact hx
  refine ⟨fun V' hV' radius hVV => ?_, fun B hB g hg hg1 hgl => ?_⟩
  · have hwin : ∫ q, f q ∂(d.weights ∅).reverse (Hist.spinState V') =
        windowMean d A (fun u => f (glue A V u)) (Hist.spinState V') := by
      rw [hint V' f hf]
      exact integral_congr_ae (ae_of_all _ fun γ => (hfl _ _ fun x hx => by
        have hx' : x ∈ A := hx
        rw [glue_of_mem V _ hx']
        rfl))
    rw [hmean V A f hf hfl, hwin]
    refine F.mean_sub A _ (hf.comp (measurable_glue _ _)) (fun _ => hf1 _) A hA (hsub A) _ hV _
      hV' radius fun z hz => ?_
    cases z with
    | inl x =>
      refine hVV ?_
      have h : d.block x ∈ Compact.neighbourhood A radius := hz
      rwa [hblock] at h
    | inr y => exact y.elim
  · have hfg : ∫ q, f q * g q ∂(d.weights ∅).reverse (Hist.spinState V) =
        ∫ γ, f (glue A V (read d (Hist.spinState V) A γ)) *
          g (glue B V (read d (Hist.spinState V) B γ)) ∂d.π ∅ (Hist.spinState V) := by
      rw [hint V (fun q => f q * g q) (hf.mul hg)]
      refine integral_congr_ae (ae_of_all _ fun γ => ?_)
      refine congrArg₂ (· * ·) (hfl _ _ fun x hx => ?_) (hgl _ _ fun x hx => ?_)
      · have hx' : x ∈ A := hx
        rw [glue_of_mem V _ hx']
        rfl
      · have hx' : x ∈ B := hx
        rw [glue_of_mem V _ hx']
        rfl
    rw [hfg, hmean V A f hf hfl, hmean V B g hg hgl]
    exact F.cov A B _ _ (hf.comp (measurable_glue _ _)) (fun _ => hf1 _)
      (hg.comp (measurable_glue _ _)) (fun _ => hg1 _) A B hA hB (hsub A) (hsub B) _ hV

/-- The reverse law of an observation step: the residual field with law `res`, then the histories at
this field and the observation `V`. -/
@[expose] noncomputable def stepLaw {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (d : StepData g.X g.Y g.Y g.TestLabel n) (res : Measure (Config g.X n)) (V : Config g.Y n) :
    Measure (Config g.X n) :=
  (res.bind fun q => (d.weights ∅).joint (q, V)).map (fun z => (d.weights ∅).undo z.1 z.2)

/-- The mean of `H` over the histories at the fine field `q`. -/
noncomputable def stepMean {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (d : StepData g.X g.Y g.Y g.TestLabel n) (V : Config g.Y n) (H : Config g.X n → ℝ)
    (q : Config g.X n) : ℝ :=
  ∫ γ, H ((d.weights ∅).undo (q, V) γ) ∂d.π ∅ (q, V)

/-- The integral under the reverse law of a step is the integral of the history means. -/
theorem stepLaw_facts {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    {d : StepData g.X g.Y g.Y g.TestLabel n} {E v : ℝ} (F : HistoryFacts d E v)
    (res : Measure (Config g.X n)) [IsProbabilityMeasure res] (V : Config g.Y n)
    (hchart : ∀ r ∉ d.chart, ∀ γ, d.weight ∅ r γ = 0) :
    ∀ H : Config g.X n → ℝ, Measurable H → (∀ q, |H q| ≤ 1) →
      Measurable (stepMean d V H) ∧ (∀ q, |stepMean d V H q| ≤ 1) ∧
        ∫ q, H q ∂stepLaw d res V = ∫ q, stepMean d V H q ∂res := by
  have : IsFiniteMeasure (d.weights ∅).reference := F.finite
  have hjm : Measurable fun q : Config g.X n => (d.weights ∅).joint (q, V) :=
    (HistoryObservationKernel.measurable_joint _ F.weight_meas).comp measurable_prodMk_right
  let κ₀ : Kernel (Config g.X n) ((State g.X g.Y n) × d.Collection) :=
    ⟨fun q => (d.weights ∅).joint (q, V), hjm⟩
  let U : (State g.X g.Y n) × d.Collection → Config g.X n := fun z => (d.weights ∅).undo z.1 z.2
  have hU : Measurable U := F.undo_meas
  let κ := κ₀.map U
  have happ : ∀ q, κ q = (d.π ∅ (q, V)).map fun γ => U ((q, V), γ) := fun q => by
    have hm : Measurable fun γ : d.Collection => ((q, V), γ) := measurable_prodMk_left
    rw [Kernel.map_apply _ hU]
    exact Measure.map_map hU hm
  have hle : ∀ q, κ q Set.univ ≤ 1 := fun q => by
    have hm : Measurable fun γ : d.Collection => U ((q, V), γ) :=
      hU.comp measurable_prodMk_left
    rw [happ, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    by_cases hq : (q, V) ∈ d.chart
    · have := F.prob _ hq
      exact prob_le_one
    · have h0 : (fun γ => ENNReal.ofReal
          ((d.weights ∅).weight (q, V) γ / (d.weights ∅).Z (q, V))) = 0 := by
        funext γ
        have : (d.weights ∅).weight (q, V) γ = 0 := hchart _ hq γ
        simp [this]
      change (HistoryWeights.law (d.weights ∅) (q, V)) Set.univ ≤ 1
      unfold HistoryWeights.law
      rw [h0]
      simp
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, hle⟩⟩
  have hlaw : stepLaw d res V = κ ∘ₘ res :=
    Measure.map_comp res κ₀ hU
  have hprob : IsFiniteMeasure (κ ∘ₘ res) := inferInstance
  intro H hH hH1
  have hmean : ∀ q, stepMean d V H q = ∫ x, H x ∂κ q := fun q => by
    have hm : Measurable fun γ : d.Collection => U ((q, V), γ) :=
      hU.comp measurable_prodMk_left
    rw [happ]
    exact (integral_map hm.aemeasurable hH.aestronglyMeasurable).symm
  refine ⟨?_, fun q => ?_, ?_⟩
  · rw [funext hmean]
    exact (hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  · rw [hmean]
    have h := norm_integral_le_of_norm_le_const (μ := κ q) (f := H) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hH1 x)
    rw [Real.norm_eq_abs, one_mul] at h
    exact h.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle q))
  · have hHi : Integrable H (κ ∘ₘ res) := integrable_of_abs_le_one hH hH1
    rw [hlaw]
    rw [Measure.comp_eq_comp_const_apply] at hHi ⊢
    rw [Kernel.integral_comp hHi, Kernel.const_apply]
    exact integral_congr_ae (ae_of_all _ fun q => (hmean q).symm)

/-- The history mean of a test of the fine sites `W` is its window mean. -/
theorem stepMean_eq_windowMean {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (d : StepData g.X g.Y g.Y g.TestLabel n) (V : Config g.Y n) (W : Finset g.X)
    (q₀ : Config g.X n) {H : Config g.X n → ℝ} (hH : ∀ q q', Set.EqOn q q' W → H q = H q') :
    stepMean d V H = fun q => windowMean d W (fun u => H (glue W q₀ u)) (q, V) := by
  funext q
  refine integral_congr_ae (ae_of_all _ fun γ => hH _ _ fun x hx => ?_)
  have hx' : x ∈ W := hx
  rw [glue_of_mem q₀ _ hx']
  rfl

/-- The sites of the blocks `A`. -/
def blockSites (g : Grid) (A : Finset g.Y) : Finset g.X :=
  Finset.univ.filter fun x => g.index x ∈ A

theorem mem_blockSites {g : Grid} {A : Finset g.Y} {x : g.X} :
    x ∈ blockSites g A ↔ g.index x ∈ A := by
  simp [blockSites]

section Level

variable {g : Grid} [LinearOrder g.TestLabel] {n : ℕ} {d : StepData g.X g.Y g.Y g.TestLabel n}
  {E v τ : ℝ}

/-- Agreement of the reverse law of a step for two observations which agree near the test. -/
theorem level_agree (F : HistoryFacts d E v) (hblock : d.block = g.index)
    (hobs : d.obsBlock = id) (hchart : d.chart = {r | r.1 ∈ chart τ}) (hE : 0 ≤ E)
    (res res' : Measure (Config g.X n)) [IsProbabilityMeasure res] [IsProbabilityMeasure res']
    (hres : ∀ᵐ q ∂res, q ∈ chart τ) (hres' : ∀ᵐ q ∂res', q ∈ chart τ)
    (V V' : Config g.Y n) (A : Finset g.Y) (hA : A.Nonempty)
    (f : Config g.X n → ℝ) (hf : Measurable f) (hf1 : ∀ q, |f q| ≤ 1)
    (hfl : ∀ q q', Set.EqOn q q' (blockSites g A) → f q = f q') (l : ℕ)
    (hVV : ∀ y ∈ Compact.neighbourhood A l, V y = V' y) :
    |(∫ q, f q ∂stepLaw d res V) - ∫ q, f q ∂stepLaw d res' V'| ≤
      E * A.card * Real.exp (-v*l) + 2 * (Bg.tv
        (res.map fun q => fun x : freeSites g (Compact.neighbourhood A l) => q x.val)
        (res'.map fun q => fun x : freeSites g (Compact.neighbourhood A l) => q x.val)).toReal := by
  have hw : ∀ r ∉ d.chart, ∀ γ, d.weight ∅ r γ = 0 := fun r hr γ => by
    unfold StepData.weight
    exact ite_eq_right fun h => hr h.1
  have hin : ∀ (q : Config g.X n) (V : Config g.Y n), q ∈ chart τ → (q, V) ∈ d.chart :=
    fun q V hq => by rw [hchart]; exact hq
  obtain ⟨hm, h1, heq⟩ := stepLaw_facts F res V hw f hf hf1
  obtain ⟨hm', h1', heq'⟩ := stepLaw_facts F res' V' hw f hf hf1
  have hπ : Measurable fun q : Config g.X n =>
      fun x : freeSites g (Compact.neighbourhood A l) => q x.val :=
    Measurable.of_eval fun x : freeSites g (Compact.neighbourhood A l) =>
      measurable_pi_apply x.val
  have : Nonempty (Config g.X n) := by
    obtain ⟨q, -⟩ := hres.exists
    exact ⟨q⟩
  have hW : ∀ x ∈ blockSites g A, d.block x ∈ A := fun x hx => by
    rw [hblock]; exact mem_blockSites.mp hx
  rw [heq, heq']
  refine abs_integral_sub_le_of_fibres res res' _ hπ _ _ hm hm' h1 h1'
    (measurableSet_chart τ) (measurableSet_chart τ) hres hres' (by positivity)
    fun q hq q' hq' hqq => ?_
  rw [stepMean_eq_windowMean d V _ q hfl, stepMean_eq_windowMean d V' _ q hfl]
  refine F.mean_sub _ _ (hf.comp (measurable_glue _ _)) (fun _ => hf1 _) A hA hW _ (hin q V hq) _
    (hin q' V' hq') l fun z hz => ?_
  cases z with
  | inl x =>
    have h : d.block x ∈ Compact.neighbourhood A l := hz
    rw [hblock] at h
    have hx : x ∈ freeSites g (Compact.neighbourhood A l) := by simpa [freeSites] using h
    exact congrFun hqq ⟨x, hx⟩
  | inr y =>
    have h : d.obsBlock y ∈ Compact.neighbourhood A l := hz
    rw [hobs] at h
    exact hVV y h

/-- Covariance under the reverse law of a step: the histories at separation `dist(A,B)`, the
locality of the history means at margin `l`, and the covariance of the residual field. -/
theorem level_cov (F : HistoryFacts d E v) (hblock : d.block = g.index)
    (hchart : d.chart = {r | r.1 ∈ chart τ})
    (res : Measure (Config g.X n)) [IsProbabilityMeasure res]
    (V : Config g.Y n) (c : Config g.X n) (σ : ℝ) (hadm : ∀ᵐ q ∂res, Admissible c σ q)
    (hmargin : ∀ q, Admissible c σ q → q ∈ chart τ)
    (A B : Finset g.Y) (hA : A.Nonempty) (hB : B.Nonempty)
    (f h : Config g.X n → ℝ) (hf : Measurable f) (hf1 : ∀ q, |f q| ≤ 1)
    (hh : Measurable h) (hh1 : ∀ q, |h q| ≤ 1)
    (hfl : ∀ q q', Set.EqOn q q' (blockSites g A) → f q = f q')
    (hhl : ∀ q q', Set.EqOn q q' (blockSites g B) → h q = h q') (l : ℕ) {δ : ℝ}
    (hcov : ∀ F G : Config g.X n → ℝ, Measurable F → (∀ q, |F q| ≤ 1) → Measurable G →
      (∀ q, |G q| ≤ 1) →
      (∀ q q', (∀ x, g.index x ∈ Compact.neighbourhood A l → q x = q' x) → F q = F q') →
      (∀ q q', (∀ x, g.index x ∈ Compact.neighbourhood B l → q x = q' x) → G q = G q') →
      |(∫ q, F q * G q ∂res) - (∫ q, F q ∂res) * ∫ q, G q ∂res| ≤ δ) :
    |(∫ q, f q * h q ∂stepLaw d res V) -
        (∫ q, f q ∂stepLaw d res V) * ∫ q, h q ∂stepLaw d res V| ≤
      E * A.card * Real.exp (-v*Hist.setDistance A B) +
        (2 * (E * A.card * Real.exp (-v*l)) + 2 * (E * B.card * Real.exp (-v*l))) + δ := by
  have hw : ∀ r ∉ d.chart, ∀ γ, d.weight ∅ r γ = 0 := fun r hr γ => by
    unfold StepData.weight
    exact ite_eq_right fun h => hr h.1
  have hin : ∀ q : Config g.X n, q ∈ chart τ → (q, V) ∈ d.chart := fun q hq => by
    rw [hchart]; exact hq
  have hfacts := stepLaw_facts F res V hw
  obtain ⟨hmf, h1f, heqf⟩ := hfacts f hf hf1
  obtain ⟨hmh, h1h, heqh⟩ := hfacts h hh hh1
  obtain ⟨hmp, -, heqp⟩ := hfacts (fun q => f q * h q) (hf.mul hh)
    fun q => abs_mul_le_one (hf1 q) (hh1 q)
  have hsub : ∀ (A : Finset g.Y), ∀ x ∈ blockSites g A, d.block x ∈ A := fun A x hx => by
    rw [hblock]; exact mem_blockSites.mp hx
  -- the histories at separation
  have hhist : ∀ᵐ q ∂res, ‖stepMean d V (fun q => f q * h q) q -
      stepMean d V f q * stepMean d V h q‖ ≤
        E * A.card * Real.exp (-v*Hist.setDistance A B) := by
    filter_upwards [hadm] with q hq
    have hp : stepMean d V (fun q => f q * h q) q =
        ∫ γ, f (glue (blockSites g A) c (read d (q, V) (blockSites g A) γ)) *
          h (glue (blockSites g B) c (read d (q, V) (blockSites g B) γ)) ∂d.π ∅ (q, V) := by
      refine integral_congr_ae (ae_of_all _ fun γ => ?_)
      refine congrArg₂ (· * ·) (hfl _ _ fun x hx => ?_) (hhl _ _ fun x hx => ?_)
      · have hx' : x ∈ blockSites g A := hx
        rw [glue_of_mem c _ hx']
        rfl
      · have hx' : x ∈ blockSites g B := hx
        rw [glue_of_mem c _ hx']
        rfl
    rw [hp, stepMean_eq_windowMean d V _ c hfl, stepMean_eq_windowMean d V _ c hhl,
      Real.norm_eq_abs]
    exact F.cov _ _ _ _ (hf.comp (measurable_glue _ _)) (fun _ => hf1 _)
      (hh.comp (measurable_glue _ _)) (fun _ => hh1 _) A B hA hB (hsub A) (hsub B) _
      (hin q (hmargin q hq))
  -- the history means are local
  let mix : Finset g.Y → Config g.X n → Config g.X n := fun S q x =>
    if g.index x ∈ Compact.neighbourhood S l then q x else c x
  have hmixm : ∀ S, Measurable (mix S) := fun S => by
    refine Measurable.of_eval fun x => ?_
    by_cases hx : g.index x ∈ Compact.neighbourhood S l
    · simp only [mix, hx, ite_true]; exact measurable_pi_apply x
    · simp only [mix, hx, ite_false]; exact measurable_const
  have hmixa : ∀ S q, Admissible c σ q → Admissible c σ (mix S q) := fun S q hq x => by
    by_cases hx : g.index x ∈ Compact.neighbourhood S l
    · simp only [mix, hx, ite_true]; exact hq x
    · simp only [mix, hx, ite_false, sub_self, norm_zero]
      exact (norm_nonneg _).trans (hq x)
  have hloc : ∀ (S : Finset g.Y), S.Nonempty → ∀ H : Config g.X n → ℝ, Measurable H →
      (∀ q, |H q| ≤ 1) → (∀ q q', Set.EqOn q q' (blockSites g S) → H q = H q') →
      ∀ᵐ q ∂res, |stepMean d V H q - stepMean d V H (mix S q)| ≤
        E * S.card * Real.exp (-v*l) := by
    intro S hS H hH hH1 hHl
    filter_upwards [hadm] with q hq
    rw [stepMean_eq_windowMean d V _ c hHl]
    refine F.mean_sub _ _ (hH.comp (measurable_glue _ _)) (fun _ => hH1 _) S hS (hsub S) _
      (hin q (hmargin q hq)) _ (hin _ (hmargin _ (hmixa S q hq))) l fun z hz => ?_
    cases z with
    | inl x =>
      have h : d.block x ∈ Compact.neighbourhood S l := hz
      rw [hblock] at h
      change q x = mix S q x
      simp only [mix, h, ite_true]
    | inr y => rfl
  have hdep : ∀ (S : Finset g.Y) (H : Config g.X n → ℝ) (q q' : Config g.X n),
      (∀ x, g.index x ∈ Compact.neighbourhood S l → q x = q' x) →
      stepMean d V H (mix S q) = stepMean d V H (mix S q') := by
    intro S H q q' hqq
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : g.index x ∈ Compact.neighbourhood S l
    · simp only [mix, hx, ite_true]; exact hqq x hx
    · simp only [mix, hx, ite_false]
  have hres := hcov (fun q => stepMean d V f (mix A q)) (fun q => stepMean d V h (mix B q))
    (hmf.comp (hmixm A)) (fun q => h1f _) (hmh.comp (hmixm B)) (fun q => h1h _)
    (hdep A f) (hdep B h)
  have hstab := abs_cov_sub_le res hmf hmh (hmf.comp (hmixm A)) (hmh.comp (hmixm B)) h1f h1h
    (fun q => h1f (mix A q)) (fun q => h1h (mix B q)) (hloc A hA f hf hf1 hfl)
    (hloc B hB h hh hh1 hhl)
  -- assembly
  have hprodi : Integrable (fun q => stepMean d V f q * stepMean d V h q) res :=
    integrable_of_abs_le_one (hmf.mul hmh) fun q => abs_mul_le_one (h1f q) (h1h q)
  have hpi : Integrable (stepMean d V fun q => f q * h q) res := by
    refine integrable_of_abs_le_one hmp fun q => ?_
    exact (hfacts (fun q => f q * h q) (hf.mul hh)
      fun q => abs_mul_le_one (hf1 q) (hh1 q)).2.1 q
  have hfirst : |(∫ q, stepMean d V (fun q => f q * h q) q ∂res) -
      ∫ q, stepMean d V f q * stepMean d V h q ∂res| ≤
        E * A.card * Real.exp (-v*Hist.setDistance A B) := by
    have h := norm_integral_le_of_norm_le_const hhist
    rw [integral_sub hpi hprodi, Real.norm_eq_abs, probReal_univ, mul_one] at h
    exact h
  rw [heqp, heqf, heqh]
  have e1 := abs_le.mp hfirst
  have e2 := abs_le.mp hstab
  have e3 := abs_le.mp hres
  simp only [Function.comp_def] at e2
  rw [abs_le]
  constructor
  · linarith [e1.1, e2.1, e3.1]
  · linarith [e1.2, e2.2, e3.2]

end Level

end SigmaModel.CalPosteriorStep
