module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Proofs.Tools.History.Norms

/-!
# Combining the prediction and error budgets
The local fields and spatial defect estimates applied in L5020–L5024.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

theorem SpinPredictionTests.mono_budget {n l k j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A A' : ℝ} {d : ℕ}
    {D : SpinPredictionData n l g b k} (h : SpinPredictionTests C B j A d D)
    (hAA : A ≤ A') (hB : ∀ i ≤ j, 0 < B i) (hk : k ≤ j) (hB1 : ∀ i ≤ j, 1 ≤ B i) :
    SpinPredictionTests C B j A' d D := by
  intro m hm x
  have hi : k + m ≤ j := by omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h m hm x
  refine ⟨h₁, h₂, h₃, h₄, ?_, ?_, ?_, ?_⟩
  · intro hm'
    exact ⟨(h₅ hm').1, (h₅ hm').2.trans (mul_le_mul_of_nonneg_right hAA (by positivity))⟩
  · exact h₆.trans (div_le_div_of_nonneg_right hAA (hB _ hi).le)
  · intro o ho
    obtain ⟨R, hR, he, hdef, hsemi, hpar⟩ := h₇ o ho
    exact ⟨R, hR, he, hdef, hsemi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hAA (by unfold spinNoise; positivity))),
      hpar.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hAA (by unfold spinNoise; positivity)))⟩
  · intro q
    refine ⟨(h₈ q).1.trans hAA, fun y => ⟨?_, ?_⟩⟩
    · exact (h₈ q).2 y |>.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        hAA (by unfold spinDecay; positivity)))
    · intro o ho
      refine ((h₈ q).2 y |>.2 o ho).trans (ENNReal.ofReal_le_ofReal ?_)
      have hlog := Real.log_nonneg (hB1 _ hi)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAA (sq_nonneg _))
        (by positivity)

theorem SpinPredictionMoments.mono_budget {n l k j : ℕ} {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A A' M β : ℝ} {p : ℝ≥0}
    {X : TorusChain} {D : SpinPredictionData n l g b k}
    (h : SpinPredictionMoments C B j β p M A X D) (hAA : A ≤ A')
    (hk : k ≤ j) (hb : ∀ i ≤ j, 0 ≤ b i) (hB : ∀ i ≤ j, 0 ≤ B i) :
    SpinPredictionMoments C B j β p M A' X D := by
  intro m hm x
  have hi : k + m ≤ j := by omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h m hm x
  refine ⟨h₁.mono (mul_le_mul_of_nonneg_right hAA (by unfold spinNoise; positivity)),
    h₂.mono (mul_le_mul_of_nonneg_right hAA (sq_nonneg _)), ?_, ?_, ?_⟩
  · intro o ho
    exact ⟨(h₃ o ho).1.mono (mul_le_mul_of_nonneg_right hAA (by unfold spinNoise; positivity)),
      (h₃ o ho).2.mono (mul_le_mul_of_nonneg_right hAA (by positivity))⟩
  · intro hm'
    exact (h₄ hm').mono (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg (hb _ hi) _))
  · exact h₅.mono (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg (hB _ hi) _))

theorem SpinLocalErrors.mono_budget {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {D : SpinPredictionData n l g b k} {β : ℝ} {X : TorusChain} {m : ℕ}
    {x : Lattice} {p : ℝ≥0} {M A A' : ℝ} (h : SpinLocalErrors D β X m x p M A)
    (hAA : A ≤ A') (hb : 0 ≤ b (k + m)) : SpinLocalErrors D β X m x p M A' := by
  obtain ⟨U, err, hU, herr, hweak, hfield⟩ := h
  refine ⟨U, err, hU, herr.mono (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg hb _)),
    hweak, fun y => ⟨?_, ?_, ?_⟩⟩
  · intro q V j
    refine ⟨(hfield y).1 q V j |>.1, ((hfield y).1 q V j |>.2).trans ?_⟩
    have hw : 0 ≤ spinDecay ((X.per (k + m)).dist y
      ((X.per (k + m)).proj (ancestor g k x m))) := by unfold spinDecay; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAA (sq_nonneg _)) hw
  · apply (hfield y).2.1.mono
    gcongr
    · unfold spinDecay
      positivity
    · unfold spinNoise
      positivity
  · apply (hfield y).2.2.mono
    gcongr
    · unfold spinDecay
      positivity
    · unfold spinNoise
      positivity

end SigmaModel

namespace SigmaModel.CostAngleTensor

variable {n l h : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
  {β : ℝ} {D : SpinPredictionData n 2 g b l}

noncomputable section

/-- The test at one relative depth, as a function on the history. -/
@[expose] def historyTest (D : SpinPredictionData n 2 g b l) (X : TorusChain) (h : ℕ)
    (m : ℕ) (x : Lattice) (q : X.LocHistory (l + h) n) : Tensor n 2 :=
  if hm : m ≤ h then D.eval (X.per (l + m)) m x (q ⟨l + m, by omega⟩) else 0

theorem historyTest_at (m : ℕ) (hm : m ≤ h) (x : Lattice) (q : X.LocHistory (l + h) n) :
    historyTest D X h m x q = D.eval (X.per (l + m)) m x (q ⟨l + m, by omega⟩) := by
  simp [historyTest, hm]

theorem historyTest_zero {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (ht : SpinPredictionTests C B (l + h) A d D) (x : X.Grp l)
    (q : X.LocHistory (l + h) n) :
    historyTest D X h 0 ((X.per l).lift x) q =
      harmonic 2 (q ⟨l, by omega⟩ x : Amb n) := by
  let z := (X.per l).lift x
  have hz : z ∈ spinPredWindow g b l 0 z := spinWindow_centre z _
  have he := (ht 0 (by omega) z).2.2.1 rfl
    (spinRestrict (X.per l) (spinPredWindow g b l 0 z) (q ⟨l, by omega⟩)) ⟨z, hz⟩ rfl
  simpa [historyTest, SpinPredictionData.eval, spinRestrict, z, (X.per l).proj_lift] using he

/-- The central spin at depth m, and the linear row on the same window. -/
@[expose] def historyCentre {_D : SpinPredictionData n 2 g b l} (X : TorusChain)
    (m : ℕ) (hm : m ≤ h) (x : Lattice) (q : X.LocHistory (l + h) n) : Sph n :=
  q ⟨l + m, by omega⟩ ((X.per (l + m)).proj (ancestor g l x m))

@[expose] def historyLinear (X : TorusChain) (C : ℕ → Lattice → Lattice → ℝ)
    (m : ℕ) (hm : m ≤ h) (x : Lattice) (q : X.LocHistory (l + h) n) : Tensor n 2 :=
  spinPredLinear 2 g C b l m x ⟨_, spinWindow_centre _ _⟩
    (Bg.ambientConfig (spinRestrict (X.per (l + m)) (spinPredWindow g b l m x)
      (q ⟨l + m, by omega⟩)))

theorem historyCentre_measurable (m : ℕ) (hm : m ≤ h) (x : Lattice) :
    Measurable (historyCentre (_D := D) X m hm x : X.LocHistory (l + h) n → Sph n) := by
  unfold historyCentre
  fun_prop

theorem history_moments {C : ℕ → Lattice → Lattice → ℝ} {A M : ℝ} {p : ℝ≥0}
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hX : X.IsCompatible g (l + h))
    (hr : ∀ i < l + h, (g i).IsRegular Ag ∧ 0 < b i)
    (hMom : SpinPredictionMoments C B (l + h) β p M A X D)
    (m : ℕ) (hm : m ≤ h) (x : Lattice) :
    let μ := X.locHistoryLaw (n := n) g b β (l + h)
    let F := historyTest D X h m x
    let E := fun q => harmonic 2 (historyCentre (_D := D) X m hm x q : Amb n)
    let G := historyLinear (n := n) (g := g) (b := b) (l := l) X C m hm x
    let a := spinNoise (b (l + m))
    SpinLpLe μ p (F - E) (A * a) ∧
    SpinLpLe μ p (fun q => inner ℝ (F q) (E q) - 1) (A * a ^ 2) ∧
    SpinLpLe μ p (F - G) (A * a ^ 3) := by
  intro μ F E G a
  let i : Fin (l + h + 1) := ⟨l + m, by omega⟩
  have hpres := Tools.history_level_measurePreserving (β := β) hn hX hr i
  obtain ⟨h₁, h₂, h₃, _, _⟩ := hMom m (by omega) x
  refine ⟨?_, ?_, ?_⟩
  · simpa [F, E, μ, a, historyTest, hm, historyCentre, Function.comp_def, i, Pi.sub_def]
      using h₁.pullback hpres
  · simpa [F, E, μ, a, historyTest, hm, historyCentre, Function.comp_def, i, Pi.sub_def]
      using h₂.pullback hpres
  · have h := (h₃ ⟨_, spinWindow_centre _ _⟩ rfl).1.pullback hpres
    simpa [F, G, μ, a, historyTest, hm, historyLinear, Function.comp_def, i, Pi.sub_def] using h

end

end SigmaModel.CostAngleTensor

