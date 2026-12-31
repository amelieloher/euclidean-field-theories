module

public import SigmaModel.Proofs.Cal.ReverseMGF.History
public import SigmaModel.Proofs.Cal.PosteriorStep.General
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLocalAgreement
public import SigmaModel.Proofs.Hist.Restriction.Closed.HistoryLocalCovariance

/-!
# History locality for `CalPosteriorStep`, undoing the histories (P2:L4699)

The facts about one history law which the reverse steps use: the mean of a function of the output
on a set of sites depends only on the input near these sites, and two such functions have a small
covariance. Both come from l.hist.local, applied to the histories meeting the test
(e.hist.restrict).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPosteriorStep

open Compact Hist CalReverseMGF

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- The locality of one history law at the empty exclusion, with constant `E` and rate `v`. -/
structure HistoryFacts (d : StepData X Y (Site R R) J n) (E v : ℝ) : Prop where
  weight_meas : Measurable (Function.uncurry (d.weights ∅).weight)
  undo_meas : Measurable (Function.uncurry (d.weights ∅).undo)
  finite : IsFiniteMeasure (d.weights ∅).reference
  prob : ∀ r ∈ d.chart, IsProbabilityMeasure (d.π ∅ r)
  mean_sub : ∀ (W : Finset X) (f : Config W n → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ A : Finset (Site R R), A.Nonempty → (∀ x ∈ W, d.block x ∈ A) →
    ∀ r ∈ d.chart, ∀ r' ∈ d.chart, ∀ l : ℕ, d.Agree (Compact.neighbourhood A l) r r' →
      |windowMean d W f r - windowMean d W f r'| ≤ E * A.card * Real.exp (-v*l)
  cov : ∀ (W W' : Finset X) (f : Config W n → ℝ) (g : Config W' n → ℝ),
    Measurable f → (∀ x, |f x| ≤ 1) → Measurable g → (∀ x, |g x| ≤ 1) →
    ∀ A B : Finset (Site R R), A.Nonempty → B.Nonempty →
    (∀ x ∈ W, d.block x ∈ A) → (∀ x ∈ W', d.block x ∈ B) → ∀ r ∈ d.chart,
      |(∫ γ, f (read d r W γ) * g (read d r W' γ) ∂d.π ∅ r) -
        windowMean d W f r * windowMean d W' g r| ≤
          E * A.card * Real.exp (-v*Hist.setDistance A B)

/-- The constants of the history facts depend only on the constants of the rules. -/
theorem history_facts (α : ℝ) (hα : 0 < α) (n : ℕ) (hn : 3 ≤ n) (C : ℝ) (P : ℕ)
    (c₀ cPath : ℝ) (sStar : ℕ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ E v b₀ : ℝ, 0 < E ∧ 0 < v ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
      HistoryFacts d E v := by
  obtain ⟨va, hva, agree⟩ := HistoryLocalAgreement.proof α hα
  obtain ⟨Ba, ca, ba, hBa, hca, hba, agree⟩ := agree n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨vc, hvc, cov⟩ := HistoryLocalCovariance.proof α hα
  obtain ⟨Bc, cc, bc, hBc, hcc, -, cov⟩ := cov n hn C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨max Ba Bc, min va vc, max ba bc, lt_max_of_lt_left hBa, lt_min hva hvc,
    hba.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hin
  have hb0 : 0 ≤ d.b := (zero_le_one.trans hba).trans ((le_max_left _ _).trans hb)
  obtain ⟨hfin, -, hmw, hmu, -, hdata⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀
    hcPath R hR _ _ _ d hd hs ∅ MeasurableSet.empty
  have hprob : ∀ r ∈ d.chart, IsProbabilityMeasure (d.π ∅ r) := fun r hr => (hdata r hr).2.2.1
  have hvalid : ∀ r ∈ d.chart, ∀ᵐ γ ∂d.π ∅ r, Collection.Valid d.cap γ := fun r hr =>
    (hdata r hr).2.2.2.mono fun _ h => h.2.1
  have hexp : ∀ (B c v w x y : ℝ), 0 ≤ B → B ≤ w → 0 ≤ c → v ≤ c → 0 ≤ x → 0 ≤ y →
      B * y * Real.exp (-c * x) ≤ w * y * Real.exp (-v * x) := by
    intro B c v w x y hB hBw hc hvc hx hy
    refine mul_le_mul (mul_le_mul_of_nonneg_right hBw hy) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (mul_nonneg (hB.trans hBw) hy)
    nlinarith
  refine ⟨hmw, hmu, hfin, hprob, ?_, ?_⟩
  · intro W f hf hf1 A hA hW r hr r' hr' l hag
    refine abs_windowMean_sub_le hd hW l hag (hvalid r hr) (hvalid r' hr')
      (fun F hF hF1 => ?_) hmu hf hf1
    refine (agree R hR _ _ _ d ((le_max_left _ _).trans hb) hd hs hin ∅ ∅ MeasurableSet.empty
      MeasurableSet.empty r hr r' hr' A l hA hag (fun _ _ => Iff.rfl) F hF hF1).trans ?_
    refine le_trans ?_ (hexp Ba va (min va vc) (max Ba Bc) l A.card hBa.le (le_max_left _ _)
      hva.le (min_le_left _ _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ ca * d.b := mul_nonneg hca.le hb0
    linarith
  · intro W W' f g hf hf1 hg hg1 A B hA hB hW hW' r hr
    have := hprob r hr
    set F := windowTest d r W A f with hF
    set G := windowTest d r W' B g with hG
    have hFm : Measurable F := measurable_windowTest hmu hf
    have hGm : Measurable G := measurable_windowTest hmu hg
    have hF1 : ∀ γ, |F γ| ≤ 1 := fun γ => hf1 _
    have hG1 : ∀ γ, |G γ| ≤ 1 := fun γ => hg1 _
    have h := cov R hR _ _ _ d ((le_max_right _ _).trans hb) hd hs hin ∅ MeasurableSet.empty r hr
      A B hA hB _ _ (localTest_windowTest (r := r) (W := W) (A := A) hmu hf)
      (localTest_windowTest (r := r) (W := W') (A := B) hmu hg)
      (fun γ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 _)
      (fun γ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 _)
    have hFa := windowTest_ae (f := f) hd hW (hvalid r hr)
    have hGa := windowTest_ae (f := g) hd hW' (hvalid r hr)
    have hFi : Integrable F (d.π ∅ r) := integrable_of_abs_le_one hFm hF1
    have hGi : Integrable G (d.π ∅ r) := integrable_of_abs_le_one hGm hG1
    have hFGi : Integrable (fun γ => F γ * G γ) (d.π ∅ r) :=
      integrable_of_abs_le_one (hFm.mul hGm) fun γ => abs_mul_le_one (hF1 γ) (hG1 γ)
    have hcov : histCov (d.π ∅ r) (fun γ => (F γ : ℂ)) (fun γ => (G γ : ℂ)) =
        (((∫ γ, F γ * G γ ∂d.π ∅ r) - (∫ γ, F γ ∂d.π ∅ r) * ∫ γ, G γ ∂d.π ∅ r : ℝ) : ℂ) := by
      unfold histCov
      set a := ∫ γ, F γ ∂d.π ∅ r with ha
      set b := ∫ γ, G γ ∂d.π ∅ r with hb'
      have h1 : ∀ γ, (starRingEnd ℂ) ((F γ : ℂ) - ∫ η, (F η : ℂ) ∂d.π ∅ r) *
          ((G γ : ℂ) - ∫ η, (G η : ℂ) ∂d.π ∅ r) = (((F γ - a) * (G γ - b) : ℝ) : ℂ) := by
        intro γ
        rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub,
          ← Complex.ofReal_sub, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [integral_congr_ae (ae_of_all _ h1), integral_complex_ofReal]
      congr 1
      have h2 : ∀ γ, (F γ - a) * (G γ - b) = F γ * G γ - (a * G γ + (b * F γ - a * b)) :=
        fun γ => by ring
      have i1 : Integrable (fun γ => a * G γ) (d.π ∅ r) := hGi.const_mul a
      have i2 : Integrable (fun γ => b * F γ - a * b) (d.π ∅ r) :=
        (hFi.const_mul b).sub (integrable_const _)
      have i3 : Integrable (fun γ => a * G γ + (b * F γ - a * b)) (d.π ∅ r) := i1.add i2
      rw [integral_congr_ae (ae_of_all _ h2), integral_sub hFGi i3, integral_add i1 i2,
        integral_sub (hFi.const_mul b) (integrable_const _), integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul, ← ha, ← hb']
      ring
    rw [hcov, Complex.norm_real, Real.norm_eq_abs] at h
    have e1 : ∫ γ, F γ * G γ ∂d.π ∅ r = ∫ γ, f (read d r W γ) * g (read d r W' γ) ∂d.π ∅ r := by
      refine integral_congr_ae ?_
      filter_upwards [hFa, hGa] with γ h1 h2
      rw [hF, hG, h1, h2]
    have e2 : ∫ γ, F γ ∂d.π ∅ r = windowMean d W f r := integral_congr_ae hFa
    have e3 : ∫ γ, G γ ∂d.π ∅ r = windowMean d W' g r := integral_congr_ae hGa
    rw [e1, e2, e3] at h
    refine h.trans (le_trans ?_ (hexp Bc vc (min va vc) (max Ba Bc) (Hist.setDistance A B) A.card
      hBc.le (le_max_right _ _) hvc.le (min_le_right _ _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ cc * d.b := mul_nonneg hcc.le hb0
    linarith

/-- The field equal to `u` on `W` and to `q₀` elsewhere. -/
def glue (W : Finset X) (q₀ : Config X n) (u : Config W n) : Config X n :=
  fun x => if h : x ∈ W then u ⟨x, h⟩ else q₀ x

omit [Fintype X] in
theorem glue_of_mem {W : Finset X} (q₀ : Config X n) (u : Config W n) {x : X} (h : x ∈ W) :
    glue W q₀ u x = u ⟨x, h⟩ := dite_eq_left h

omit [Fintype X] in
theorem measurable_glue (W : Finset X) (q₀ : Config X n) : Measurable (glue (n := n) W q₀) := by
  refine Measurable.of_eval fun x => ?_
  by_cases h : x ∈ W
  · simp only [glue, h, dite_true]
    exact measurable_pi_apply _
  · simp only [glue, h, dite_false]
    exact measurable_const

omit [Fintype X] in
/-- A function of the sites of `W` is a function of the restriction to `W`. -/
theorem glue_restrict {W : Finset X} (q₀ : Config X n) {f : Config X n → ℝ}
    (hf : ∀ q q', Set.EqOn q q' W → f q = f q') (q : Config X n) :
    f (glue W q₀ fun x => q x.val) = f q :=
  hf _ _ fun x hx => by
    have hx' : x ∈ W := hx
    simp [glue, hx']

end SigmaModel.CalPosteriorStep
