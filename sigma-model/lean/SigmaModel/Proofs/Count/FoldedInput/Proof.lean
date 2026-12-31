module

public import SigmaModel.Statements.Count.Runs

/-!
# CountFoldedInput (L6891–L6911, L6953–L6959)

With the V21 convention, the regular torus families give the period lists
and the folded lists are zero.

-/

public section

open MeasureTheory

namespace SigmaModel

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The same family with complex values. -/
private def castTerms (F : TermFamily ℝ n G) : TermFamily ℂ n G :=
  fun o P E q => (F o P E q : ℂ)

/-- The same family with complex values. -/
private def castWeights (K : WeightFamily ℝ n G) : WeightFamily ℂ n G :=
  fun P E q => (K P E q : ℂ)

private theorem castTerms_isRegular {F : TermFamily ℝ n G} {T : Periods G} {r M : ℕ} {u s δ : ℝ}
    (h : F.IsRegular T r M u s δ) : (castTerms F).IsRegular T r M u s δ where
  scale_pos := h.scale_pos
  supp o P X hF := h.supp o P X fun h0 => hF (by funext q; simp [castTerms, h0])
  isLocal o P X q q' hq := congrArg Complex.ofReal (h.isLocal o P X hq)
  invariant o P X g q := congrArg Complex.ofReal (h.invariant o P X g q)
  smooth o P X q hq m A :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h.smooth o P X q hq m A)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    refine ⟨N, fun o P X => ?_, hb⟩
    obtain ⟨a, ha, hj⟩ := hN o P X
    refine ⟨a, ha, fun m hm q hq A hA => ?_⟩
    have e := Complex.ofRealCLM.iteratedFDeriv_comp_left (h.smooth o P X q hq m A)
      (i := m) (by exact_mod_cast hm)
    change ‖iteratedFDeriv ℝ m
      (Complex.ofRealCLM ∘ fun z => F o P X (rotateSpins A z q)) 0 _‖ ≤ _
    rw [e]
    change ‖((iteratedFDeriv ℝ m (fun z => F o P X (rotateSpins A z q)) 0
      (fun j => Pi.single j 1) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact hj m hm q hq A hA

private theorem castWeights_isRegular {K : WeightFamily ℝ n G} {T : Periods G} {M : ℕ} {u s κ : ℝ}
    (h : K.IsRegular T M u s κ) : (castWeights K).IsRegular T M u s κ where
  scale_pos := h.scale_pos
  measurable P J := Complex.measurable_ofReal.comp (h.measurable P J)
  isLocal P J q q' hq := congrArg Complex.ofReal (h.isLocal P J hq)
  active P J q hK := h.active P J q fun h0 => hK (by simp [castWeights, h0])
  invariant P J g q := congrArg Complex.ofReal (h.invariant P J g q)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    exact ⟨N, fun P J q => by simpa [castWeights] using hN P J q, hb⟩

private theorem deriv_ofReal_comp' (g : ℝ → ℝ) :
    deriv (fun t => (g t : ℂ)) = fun t => ((deriv g t : ℝ) : ℂ) := by
  funext t
  by_cases h : DifferentiableAt ℝ g t
  · exact h.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt,
      Complex.ofReal_zero]
    intro h'
    exact h (Complex.reCLM.differentiableAt.comp t h')

private theorem castBulk_isRegular {D : BulkPart ℝ n} {sym : Finset (Bool × Bool × Bool)} {r M : ℕ}
    {u s δ κ : ℝ} (h : D.IsRegular sym r M u s δ κ) :
    (⟨0, castTerms D.smooth, castWeights D.cover⟩ : BulkPart ℂ n).IsRegular sym r M u s δ κ where
  smooth := castTerms_isRegular h.smooth
  cover := castWeights_isRegular h.cover
  translate a o P X q := ⟨congrArg Complex.ofReal (h.translate a o P X q).1,
    congrArg Complex.ofReal (h.translate a o P X q).2⟩
  square g hg o P X q := ⟨congrArg Complex.ofReal (h.square g hg o P X q).1,
    congrArg Complex.ofReal (h.square g hg o P X q).2⟩
  affine o P X e v hf := by
    obtain ⟨h1, h2⟩ := h.affine o P X e v hf
    refine ⟨by simp [castTerms, h1], ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2 ⊢
    unfold castTerms
    rw [deriv_ofReal_comp', deriv_ofReal_comp']
    exact congrArg Complex.ofReal h2

private theorem termFamily_zero_isRegular (T : Periods G) {r M : ℕ} (hM : 0 < M)
    {u s δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : TermFamily ℂ n G).IsRegular T r M u s δ where
  scale_pos := hM
  supp _ _ _ h := absurd rfl h
  isLocal _ _ _ _ _ _ := rfl
  invariant _ _ _ _ _ := rfl
  smooth _ _ _ _ _ _ _ := contDiffAt_const
  bound := ⟨fun _ _ _ => 0, fun o P X => ⟨fun _ => 0, by simp, fun m _ q _ A _ => by
      change ‖iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℂ)) 0 _‖ ≤ 0
      rw [iteratedFDeriv_fun_zero]; simp⟩, fun _ _ => by simpa using hδ⟩

private theorem weightFamily_zero_isRegular (T : Periods G) {M : ℕ} (hM : 0 < M)
    {u s κ : ℝ} (hκ : 0 ≤ κ) :
    (0 : WeightFamily ℂ n G).IsRegular T M u s κ where
  scale_pos := hM
  measurable _ _ := measurable_const
  isLocal _ _ _ _ _ := rfl
  active _ _ _ h := absurd rfl h
  invariant _ _ _ _ := rfl
  bound := ⟨fun _ _ => 0, fun _ _ _ => by simp, fun _ _ _ => by simpa using hκ⟩

private theorem coverSum_cast [Fintype G] (T : Periods G) (K : WeightFamily ℝ n G)
    (u : ℝ) (q : Config G n) :
    T.coverSum (castWeights K) u q = ((T.coverSum K u q : ℝ) : ℂ) := by
  simp [Periods.coverSum, castWeights]

/-- The statement, with `folded = 0` and the list of the density as period list. -/
theorem CountFoldedInput.proof : CountFoldedInput.Stmt := by
  classical
  intro n G _ _ U K s i b w hδ hω hw hU Y f hY hf
  obtain ⟨F, W, hF, hW, hag, hguard, heq⟩ := hf
  have h1 : s.δ i ≤ 2 * s.δ i := by linarith
  have h2 : s.ω i ≤ 2 * s.ω i := by linarith
  let e : CountRemainder n G := ⟨castTerms Y.smooth, castWeights Y.cover, 0, 0, castTerms F,
    castWeights W⟩
  have hs : e.smooth = castTerms F := zero_add _
  have hc : e.cover = castWeights W := zero_add _
  refine ⟨e, ⟨fun _ _ _ _ => Complex.ofReal_im _, fun _ _ _ => Complex.ofReal_im _,
    fun _ _ _ _ => ⟨rfl, Complex.ofReal_im _⟩, fun _ _ _ => ⟨rfl, Complex.ofReal_im _⟩⟩,
    ⟨(castBulk_isRegular hY).mono h1 h2, termFamily_zero_isRegular _ hF.scale_pos (by linarith),
      (castTerms_isRegular hF).mono h1, weightFamily_zero_isRegular _ hF.scale_pos (by linarith),
      (castWeights_isRegular hW).mono h2, fun P X hP hX q => ?_⟩,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun x => ?_⟩
  · rw [hs, hc]
    exact ⟨fun o ho => congrArg Complex.ofReal ((hag P X hP hX q).1 o ho),
      congrArg Complex.ofReal (hag P X hP hX q).2⟩
  · rw [heq x]
    unfold CountRemainder.density Periods.densityForm
    rw [hs, hc, coverSum_cast]
    have h3 : (∑ o, ∑ P, ∑ X, if U.Short (s.u i) X x then castTerms F o P X x else 0) =
        ((∑ o, ∑ P, ∑ X, if U.Short (s.u i) X x then F o P X x else 0 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun P _ =>
        Finset.sum_congr rfl fun X _ => ?_
      split_ifs <;> simp [castTerms]
    rw [h3]
    rw [← Real.exp_eq_exp_ℝ, ← Complex.exp_eq_exp_ℂ,
      sub_eq_add_neg (Y.vol * _), Real.exp_add,
      zero_mul, zero_sub]
    generalize Real.exp
      (-b * U.energy K.geom i (s.u i) x - U.polySum K.sym (K.poly i) b (s.u i) x) = c
    push_cast
    simp only [RCLike.ofReal_real_eq_id, id_eq, Complex.coe_algebraMap]
    ring

end SigmaModel
