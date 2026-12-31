module

public import SigmaModel.Proofs.Exp.IntegralBase.LocalJets
public import SigmaModel.Proofs.Exp.IntegralBase.PowerUniform
public import SigmaModel.Proofs.Exp.IntegralBase.Pattern

/-! # Uniform bounds for the common physical test (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open IntegralBase Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Validity of the mark pattern and its local graphs is sufficient; connectivity of
the whole selection is unnecessary here. -/
theorem selection_state_good (C : Finset (StepLabel G G')) (V : Config G' n) (q : Config G n)
    (hV : X.GoodOutput C V) :
    let B := X.selections.support C
    let s : StepState n G G' := ⟨B,StepOn.patternOf C,V,q⟩
    X.IsPlaced s ∧ X.IsGoodAtMarks s ∧
      ∀ l ∈ C, X.supp l ⊆ B ∧ X.IsGood s (X.supp l) := by
  classical
  intro B s
  have hSupp (l) (hl : l ∈ C) : X.supp l ⊆ B :=
    fun y hy => Finset.mem_biUnion.mpr ⟨l,hl,hy⟩
  have hGood (l) (hl : l ∈ C) : X.IsGood s (X.supp l) := hV l hl
  have hget (k : Mark G G') (hk : k ∈ s.m) :
      ∃ l ∈ C, X.supp (StepOn.markLabel k) = X.supp l := by
    obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp hk
    refine ⟨l, hl, ?_⟩
    cases l with
    | fineMark e b =>
      simp only [StepLabel.marks, Finset.mem_singleton] at hkl
      subst k
      simp [StepOn.markLabel, StepOn.supp, StepOn.place, StepLabel.IsMark]
    | blockMark Y =>
      simp only [StepLabel.marks, Finset.mem_singleton] at hkl
      subst k
      rfl
    | outMark f =>
      simp only [StepLabel.marks, Finset.mem_singleton] at hkl
      subst k
      rfl
    | old | prof | chart | term => simp [StepLabel.marks] at hkl
  refine ⟨?_,?_,fun l hl => ⟨hSupp l hl,hGood l hl⟩⟩
  · intro k hk
    obtain ⟨l,hl,he⟩ := hget k hk
    rw [he]
    exact hSupp l hl
  · intro k hk
    obtain ⟨l,hl,he⟩ := hget k hk
    rw [he]
    exact hGood l hl

omit [AddCommGroup G] [AddCommGroup G'] in
/-- If there are no marked output labels there are no output marks in the pattern. -/
theorem selection_no_output (C : Finset (StepLabel G G'))
    (hC : ∀ l ∈ C, l.outs = ∅) : ¬ hasOutput (StepOn.patternOf C) := by
  classical
  rintro ⟨f,hf⟩
  obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hf
  have he : l = .outMark f := by cases l <;> simp_all [StepLabel.marks]
  subst l
  simpa [StepLabel.outs] using hC _ hl

/-- With exponent and old-weight bounds at most one, every optional envelope has
the same upper bound. -/
theorem factor_envelope_le (s : StepState n G G') (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (w : TermKind → G' → Finset G' → ℝ)
    (hw₀ : ∀ k o P, 0 ≤ w k o P) (hw₁ : ∀ k o P, w k o P ≤ 1)
    (l : StepLabel G G') : factorEnvelope X s C₀ w (fun _ _ => 1) l ≤ C₀ := by
  classical
  cases l <;> simp only [factorEnvelope]
  · exact hC₀
  · exact hC₀
  · exact hC₀
  · exact hC₀
  · split <;> linarith
  · split <;> linarith
  · exact mul_le_of_le_one_right (zero_le_one.trans hC₀)
        (pow_le_one₀ (hw₀ _ _ _) (hw₁ _ _ _))

/-- The test differentiated with the physical arguments held has a bound independent of
the particular output and fixed spins on the walk domain. -/
theorem unmarked_test_jets (C : Finset (StepLabel G G')) (V : Config G' n) (q : Config G n)
    (choice : G' → Option Lattice) (hno : ∀ l ∈ C, l.outs = ∅)
    (hgood : X.GoodOutput C V) (hchoice : ∀ Y k, choice Y = some k → k ∈ X.g.block)
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {δ κ : ℝ} (hF : X.F.IsRegular X.T 8 X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (hKc : 0 < X.Kc) (hW : 0 < X.W)
    (D C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hpow : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ 8 f x →
      (∀ j ≤ 8, ‖iteratedFDeriv ℝ j f x‖ ≤ w * d ^ j) →
      ContDiffAt ℝ 8 (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C₀ * w ^ (p.val + 1)) * (4 * d) ^ j)
    (hcut : ∀ s, CutoffJets X s D)
    (w : TermKind → G' → Finset G' → ℝ)
    (hw : ∀ k, X.KindBound 8 k (w k)) (hw' : ∀ k o P, w k o P ≤ 1)
    (hN : ∀ P J q, ‖X.K P J q‖ ≤ 1)
    (hmark : JetAt 8 X.u' (fun W => X.marked
      ⟨X.selections.support C,StepOn.patternOf C,W,q⟩ (fixedAct X C) choice) V 1)
    {j : ℕ} (A : Fin j → G' → Skew n) :
    let f := fun z => X.integrand (X.selections.support C) C (rotateSpins A z V) choice
      (X.moveInput (physicalSites X (X.selections.support C) C ∪
        X.fixed (X.selections.support C) (StepOn.patternOf C)) A z q)
    ContDiffAt ℝ 8 f 0 ∧
      (j ≤ 8 → (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) → ∀ k ≤ 8,
        ‖iteratedFDeriv ℝ k f 0‖ ≤ C₀^C.card*(jetScale X C D)^k) := by
  classical
  intro f
  let s : StepState n G G' := ⟨X.selections.support C,StepOn.patternOf C,V,q⟩
  obtain ⟨_,_,hgood'⟩ := selection_state_good X C V q hgood
  have hno' := selection_no_output C hno
  have hs := moving_integrand_smooth X s C hg.lawful hc havg hM hR hu hmask rfl
    (fun l hl => (hgood' l hl).1) hsym hF hK (hcut s) hw hno' hKc
    (fun l hl => (hgood' l hl).2) (fixedAct X C) choice hchoice 1 hmark le_rfl A
  refine ⟨hs,fun hj hA k hk => ?_⟩
  have hh := moving_integrand_jets X s C hg.lawful hc havg hM hR hu hmask rfl
    (fun l hl => (hgood' l hl).1) hsym hF hK (hcut s) hw hno' hKc le_rfl
    hC₀ hpow hw' (fun _ _ => zero_le_one) hN hW (fun l hl => (hgood' l hl).2)
    (fixedAct X C) choice hchoice zero_le_one hmark A hA
  have hprod : (∏ l ∈ C, factorEnvelope X s C₀ w (fun _ _ => 1) l) ≤ C₀^C.card := by
    calc
      _ ≤ ∏ _ ∈ C, C₀ := Finset.prod_le_prod₀
        (fun l _ => factorEnvelope_nonneg X s (zero_le_one.trans hC₀)
          (fun k => (hw k).nonneg) (fun _ _ => zero_le_one) l)
        (fun l _ => factor_envelope_le X s C₀ hC₀ w (fun k => (hw k).nonneg) hw' l)
      _ = _ := by simp
  have hD := (hcut s).one_le
  have hj' : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  have hscale : (j : ℝ) + C.card * ((D+4)*(j+1)*((X.free s.B s.m).card+1)) ≤
      jetScale X C D := by
    have hj9 : (j:ℝ) ≤ 9 := by linarith
    have hh : (D+4)*(j+1:ℝ) ≤ (D+4)*9 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc
      _ ≤ 9+C.card*(((D+4)*9)*((X.free s.B s.m).card+1)) :=
        add_le_add hj9 (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
      _ = _ := by dsimp [jetScale,s]; ring
  exact (hh.2 k hk).trans (by
    rw [one_mul]
    exact mul_le_mul hprod (pow_le_pow_left₀ (by positivity) hscale k)
      (by positivity) (by positivity))

end SigmaModel.WeightLaw
