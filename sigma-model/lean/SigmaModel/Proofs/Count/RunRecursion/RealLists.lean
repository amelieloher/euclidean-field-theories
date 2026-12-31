module

public import SigmaModel.Statements.Count.Runs
public import SigmaModel.Statements.Step.RestoreAssembly

/-! Real coefficient lists and density identities for CountRunRecursion (L6944, L7060). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel.CountRunRecursionAux

variable {n : ℕ} {G : Type} [AddCommGroup G]

def reTerms (F : TermFamily ℂ n G) : TermFamily ℝ n G :=
  fun o P E q => (F o P E q).re

def reWeights (K : WeightFamily ℂ n G) : WeightFamily ℝ n G :=
  fun P E q => (K P E q).re

theorem reTerms_regular {F : TermFamily ℂ n G} {U : Periods G} {r M : ℕ}
    {u p δ : ℝ} (h : F.IsRegular U r M u p δ) :
    (reTerms F).IsRegular U r M u p δ where
  scale_pos := h.scale_pos
  supp o P E hf := h.supp o P E fun hz => hf (by funext q; simp [reTerms, hz])
  isLocal o P E q q' hq := congrArg Complex.re (h.isLocal o P E hq)
  invariant o P E g q := congrArg Complex.re (h.invariant o P E g q)
  smooth o P E q hq m A :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (h.smooth o P E q hq m A)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    refine ⟨N, fun o P E => ?_, hb⟩
    obtain ⟨a, ha, hj⟩ := hN o P E
    refine ⟨a, ha, fun m hm q hq A hA => ?_⟩
    have e := Complex.reCLM.iteratedFDeriv_comp_left (h.smooth o P E q hq m A)
      (i := m) (by exact_mod_cast hm)
    change ‖iteratedFDeriv ℝ m
      (Complex.reCLM ∘ fun z => F o P E (rotateSpins A z q)) 0 _‖ ≤ _
    rw [e]
    exact (Complex.abs_re_le_norm _).trans (hj m hm q hq A hA)

theorem reWeights_regular {K : WeightFamily ℂ n G} {U : Periods G} {M : ℕ}
    {u p ω : ℝ} (h : K.IsRegular U M u p ω) :
    (reWeights K).IsRegular U M u p ω where
  scale_pos := h.scale_pos
  measurable P E := Complex.continuous_re.measurable.comp (h.measurable P E)
  isLocal P E q q' hq := congrArg Complex.re (h.isLocal P E hq)
  active P E q hk := h.active P E q fun hz => hk (by simp [reWeights, hz])
  invariant P E g q := congrArg Complex.re (h.invariant P E g q)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    exact ⟨N, fun P E q => (Complex.abs_re_le_norm _).trans (hN P E q), hb⟩

private theorem deriv_cast_real (f : ℝ → ℝ) :
    deriv (fun t => (f t : ℂ)) = fun t => ((deriv f t : ℝ) : ℂ) := by
  funext t
  by_cases h : DifferentiableAt ℝ f t
  · exact h.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt,
      Complex.ofReal_zero]
    intro h'
    exact h (Complex.reCLM.differentiableAt.comp t h')

def reBulk (D : BulkPart ℂ n) : BulkPart ℝ n :=
  ⟨D.vol.re, reTerms D.smooth, reWeights D.cover⟩

theorem reBulk_regular {D : BulkPart ℂ n} {sym : Finset (Bool × Bool × Bool)}
    {r M : ℕ} {u p δ ω : ℝ} (h : D.IsRegular sym r M u p δ ω)
    (hreal : ∀ o P E q, (D.smooth o P E q).im = 0) :
    (reBulk D).IsRegular sym r M u p δ ω where
  smooth := reTerms_regular h.smooth
  cover := reWeights_regular h.cover
  translate a o P E q :=
    ⟨congrArg Complex.re (h.translate a o P E q).1,
      congrArg Complex.re (h.translate a o P E q).2⟩
  square g hg o P E q :=
    ⟨congrArg Complex.re (h.square g hg o P E q).1,
      congrArg Complex.re (h.square g hg o P E q).2⟩
  affine o P E e v hf := by
    obtain ⟨h0, h2⟩ := h.affine o P E e v hf
    refine ⟨by simp [reBulk, reTerms, h0], ?_⟩
    let f (t : ℝ) := D.smooth o P E (fun x => tilt hf (t * (x 0 - o 0 : ℤ)))
    have hc : f = fun t => ( (f t).re : ℂ) := by
      funext t
      apply Complex.ext
      · simp
      · simpa [f] using hreal o P E (fun x => tilt hf (t * (x 0 - o 0 : ℤ)))
    change iteratedDeriv 2 f 0 = 0 at h2
    change iteratedDeriv 2 (fun t => (f t).re) 0 = 0
    rw [hc, iteratedDeriv_succ, iteratedDeriv_one, deriv_cast_real, deriv_cast_real] at h2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using congrArg Complex.re h2

theorem reBulk_agrees {D : BulkPart ℂ n} {U : Periods G} {w : ℝ}
    {F : TermFamily ℂ n G} {K : WeightFamily ℂ n G} (h : D.Agrees U w F K) :
    (reBulk D).Agrees U w (reTerms F) (reWeights K) := by
  intro P E hP hE q
  exact ⟨fun o ho => congrArg Complex.re ((h P E hP hE q).1 o ho),
    congrArg Complex.re (h P E hP hE q).2⟩

/-- Real lists allow the original real density formula to be used. -/
theorem densityForm_re [Fintype G] (U : Periods G) (S : StepGeometry) (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b u : ℝ) (a : PolyCoef) (v : ℝ)
    (F : TermFamily ℂ n G) (K : WeightFamily ℂ n G)
    (hF : ∀ o P E q, (F o P E q).im = 0)
    (hK : ∀ P E q, (K P E q).im = 0) (q : Config G n) :
    ((U.densityForm S i sym b u a v (reTerms F) (reWeights K) q : ℝ) : ℂ) =
      U.densityForm S i sym b u a (v : ℂ) F K q := by
  classical
  have hf o P E : ((reTerms F o P E q : ℝ) : ℂ) = F o P E q :=
    Complex.ext rfl (by simpa using (hF o P E q).symm)
  have hk P E : ((reWeights K P E q : ℝ) : ℂ) = K P E q :=
    Complex.ext rfl (by simpa using (hK P E q).symm)
  have hc : ((U.coverSum (reWeights K) u q : ℝ) : ℂ) = U.coverSum K u q := by
    simp only [Periods.coverSum, Complex.ofReal_sum, Complex.ofReal_prod, hk]
  have hs : ((∑ o, ∑ P, ∑ E, if U.Short u E q then reTerms F o P E q else 0 : ℝ) : ℂ) =
      ∑ o, ∑ P, ∑ E, if U.Short u E q then F o P E q else 0 := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun P _ =>
      Finset.sum_congr rfl fun E _ => ?_
    split_ifs <;> simp [hf]
  unfold Periods.densityForm
  rw [← Real.exp_eq_exp_ℝ, ← Complex.exp_eq_exp_ℂ]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Complex.coe_algebraMap,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_natCast, hc, hs]

/-- Factoring a constant from a complex density. -/
theorem densityForm_volume [Fintype G] (U : Periods G) (S : StepGeometry) (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b u : ℝ) (a : PolyCoef) (v : ℂ)
    (F : TermFamily ℂ n G) (K : WeightFamily ℂ n G) (q : Config G n) :
    U.densityForm S i sym b u a v F K q =
      Complex.exp (v * Fintype.card G) * U.densityForm S i sym b u a 0 F K q := by
  unfold Periods.densityForm
  simp only [← Complex.exp_eq_exp_ℂ, sub_eq_add_neg, zero_mul, zero_add, Complex.exp_add]
  ring

omit [AddCommGroup G] in
/-- The total smooth and cover lists of a real remainder have real values. -/
theorem smooth_real {a : CountRemainder n G} (h : a.IsReal) :
    ∀ o P E q, (a.smooth o P E q).im = 0 := by
  intro o P E q
  change (a.foldedSmooth o P E q + a.periodSmooth o P E q).im = 0
  simp [h.2.2.1 o P E q]

omit [AddCommGroup G] in
theorem cover_real {a : CountRemainder n G} (h : a.IsReal) :
    ∀ P E q, (a.cover P E q).im = 0 := by
  intro P E q
  change (a.foldedCover P E q + a.periodCover P E q).im = 0
  simp [h.2.2.2 P E q]

end SigmaModel.CountRunRecursionAux
