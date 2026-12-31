module

public import KPZ.Statements.Sec09a.Tails
import KPZ.Proofs.Sec09a.Tails.ExpTailBasic
import KPZ.Proofs.Sec09a.Tails.ExpTailMoment
import KPZ.Proofs.Foundations.Entropy.Variational
import Mathlib.Analysis.Convex.Integral
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# Lemma 9.2(a): the proof

Proof of `KPZ.ExponentialTail.partA.Stmt`. Adjoin `E ~ Exp(1)` to
both laws (`klDiv_compProd_left` of Mathlib: the relative entropy does not change). With
`G(z) = (P ⊗ Exp)[Y + E ≥ z]` and `f = -log G` (convex, nondecreasing, `≥ 0`), `G(Y + E)` is
stochastically at least uniform (`KPZ.Tails.lintegral_exp_le`: `E e^{λ f(Y+E)} ≤ 1/(1-λ)`), the
entropy inequality `KPZ.entropyInequality` gives `λ E'[f(Y+E)] ≤ J - log(1-λ)`, and Jensen's
inequality (`ConvexOn.map_integral_le`, `f ≥ 0` gives the integrability) gives
`λ f(E'[Y] + 1) ≤ λ E'[f(Y+E)]`, as `E'[E] = 1`. Finally `f` is nondecreasing and
`G(x) ≤ P[Y ≥ y] + e^{-(x-y)}`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.Tails

theorem exponentialTail_partA_aux : ExponentialTail.partA.Stmt := by
  intro Ω _ P _ Y hY hconc P' _ J hJ hkl hYint lam h0 h1 x y hxy hx
  set μ : Measure ℝ := expMeasure 1 with hμ
  set Q : Measure (Ω × ℝ) := P.prod μ with hQ
  set Q' : Measure (Ω × ℝ) := P'.prod μ with hQ'
  set W : Ω × ℝ → ℝ := fun q => Y q.1 + q.2 with hWdef
  have hW : Measurable W := (hY.comp measurable_fst).add measurable_snd
  set G : ℝ → ℝ := tailG P Y with hGdef
  have hG : ∀ z, G z = Q.real {q | z ≤ W q} := fun z => rfl
  have hcont : Continuous G := tailG_continuous hconc
  have hpos : ∀ z, 0 < G z := fun z => tailG_pos z
  have hG1 : ∀ z, G z ≤ 1 := fun z => tailG_le_one z
  have hlog0 : ∀ z, Real.log (G z) ≤ 0 := fun z => Real.log_nonpos (hpos z).le (hG1 z)
  -- relative entropy
  have hklQ : klDiv Q' Q = klDiv P' P := by
    rw [hQ, hQ', ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  have hkne : klDiv Q' Q ≠ ⊤ := by
    rw [hklQ]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hklJ : (klDiv Q' Q).toReal ≤ J := by
    rw [hklQ]; exact ENNReal.toReal_le_of_le_ofReal hJ hkl
  -- the exponent `X = λ f(W)`
  set X : Ω × ℝ → ℝ := fun q => -lam * Real.log (G (W q)) with hX
  have hXm : Measurable X :=
    (Real.measurable_log.comp (hcont.measurable.comp hW)).const_mul (-lam)
  have hX0 : ∀ q, 0 ≤ X q := fun q => by
    have := hlog0 (W q)
    simp only [hX]; nlinarith
  have hexpX : Integrable (fun q => Real.exp (X q)) Q := by
    refine ⟨(Real.measurable_exp.comp hXm).aestronglyMeasurable, ?_⟩
    have := lintegral_exp_le Q W G hG hcont hpos hW h0 h1
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 1 / (1 - lam)))
    refine le_trans (le_of_eq ?_) this
    refine lintegral_congr fun q => ?_
    rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
  have hint_le : ∫ q, Real.exp (X q) ∂Q ≤ 1 / (1 - lam) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => (Real.exp_pos _).le)
      (Real.measurable_exp.comp hXm).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by apply div_nonneg <;> linarith) ?_
    exact lintegral_exp_le Q W G hG hcont hpos hW h0 h1
  have hint_ge : 1 ≤ ∫ q, Real.exp (X q) ∂Q := by
    have := integral_mono (integrable_const (1 : ℝ)) hexpX
      (fun q => (Real.one_le_exp (hX0 q)))
    simpa using this
  -- entropy inequality on `Ω × ℝ`
  obtain ⟨hmain, -⟩ := KPZ.entropyInequality (Ω × ℝ) Q Q' hkne
  obtain ⟨hmaxint, -, hfull⟩ := hmain X hXm hexpX
  have hXint : Integrable X Q' := by
    refine hmaxint.congr (ae_of_all _ fun q => ?_)
    exact max_eq_left (hX0 q)
  have hDV := hfull hXint
  have hlogle : Real.log (∫ q, Real.exp (X q) ∂Q) ≤ -Real.log (1 - lam) := by
    calc Real.log (∫ q, Real.exp (X q) ∂Q) ≤ Real.log (1 / (1 - lam)) :=
          Real.log_le_log (by linarith) hint_le
      _ = -Real.log (1 - lam) := by rw [one_div, Real.log_inv]
  -- Jensen's inequality for `f = -log G` under `Q'`
  set f : ℝ → ℝ := fun w => -Real.log (G w) with hf
  have hfconv : ConvexOn ℝ univ f := hconc.neg
  have hfcont : Continuous f := by
    have : Continuous fun w => Real.log (G w) :=
      continuousOn_univ.1 (hconc.continuousOn isOpen_univ)
    exact this.neg
  have hfX : ∀ q, X q = lam * f (W q) := fun q => by simp only [hX, hf]; ring
  have hfint : Integrable (fun q => f (W q)) Q' := by
    have := hXint.const_mul lam⁻¹
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only [hfX]
    field_simp
  have hWint : Integrable W Q' := by
    have h1' : Integrable (fun q : Ω × ℝ => Y q.1) Q' := hYint.comp_fst μ
    have h2' : Integrable (fun q : Ω × ℝ => q.2) Q' := integrable_id_expMeasure.comp_snd P'
    exact h1'.add h2'
  have hWmean : ∫ q, W q ∂Q' = (∫ ω, Y ω ∂P') + 1 := by
    have h1' : Integrable (fun q : Ω × ℝ => Y q.1) Q' := hYint.comp_fst μ
    have h2' : Integrable (fun q : Ω × ℝ => q.2) Q' := integrable_id_expMeasure.comp_snd P'
    show ∫ q, (Y q.1 + q.2) ∂Q' = _
    rw [integral_add h1' h2', hQ', integral_fun_fst (fun ω => Y ω),
      integral_fun_snd (fun e : ℝ => e), hμ, integral_id_expMeasure]
    simp
  have hjensen : f (∫ q, W q ∂Q') ≤ ∫ q, f (W q) ∂Q' :=
    hfconv.map_integral_le hfcont.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
      hWint hfint
  have hXint_eq : ∫ q, X q ∂Q' = lam * ∫ q, f (W q) ∂Q' := by
    simp_rw [hfX]; rw [integral_const_mul]
  -- monotonicity of `f` and conclusion
  have hfmono : f x ≤ f ((∫ ω, Y ω ∂P') + 1) := by
    simp only [hf]
    have := Real.log_le_log (hpos _) (tailG_anti hx)
    linarith
  have hfx : lam * f x ≤ J - Real.log (1 - lam) := by
    rw [hWmean] at hjensen
    have h2 : lam * f x ≤ lam * ∫ q, f (W q) ∂Q' :=
      mul_le_mul_of_nonneg_left (hfmono.trans hjensen) h0.le
    rw [← hXint_eq] at h2
    linarith
  have hfx' : f x ≤ (J - Real.log (1 - lam)) / lam := by
    rw [le_div_iff₀ h0]; linarith
  have hGx : Real.exp (-((J - Real.log (1 - lam)) / lam)) ≤ G x := by
    have : -((J - Real.log (1 - lam)) / lam) ≤ Real.log (G x) := by
      simp only [hf] at hfx'; linarith
    calc _ ≤ Real.exp (Real.log (G x)) := Real.exp_le_exp.2 this
      _ = G x := Real.exp_log (hpos x)
  have hGle : G x ≤ P.real {ω | y ≤ Y ω} + Real.exp (-(x - y)) := by
    have := tailG_le_add (P := P) (Y := Y) (A := Ici y) (x := x) (b := x - y) (by linarith)
      (fun a e hae => by
        by_cases ha : y ≤ a
        · exact Or.inl ha
        · exact Or.inr (by have := not_le.1 ha; linarith))
    exact this
  linarith

end KPZ.Tails
