module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Statements.Pin.History

/-! t.pin.primitive, L4577–L4596 and L4683–L4710. The assembly uses the chosen
orders and one real history for disintegration and coefficient counting. -/

@[expose] public section

open scoped Matrix
namespace SigmaModel

theorem pinHistoryField_of_def : PinHistoryField.Stmt := by
  classical
  intro n L J hL X D i A q
  constructor
  · intro x τ
    simp [TorusChain.pinField, TorusChain.pinProduct, Matrix.submatrix,
      Matrix.mulVec, Matrix.one_apply, dotProduct]
  · intro l hi x τ
    have hne : l.val ≠ i.val := Nat.ne_of_gt hi
    simp [TorusChain.pinField, TorusChain.pinProduct, hne, Nat.not_le.mpr hi]

theorem pinPrimitive_of_inputs (hInputs : PinPrimitiveInputs.Stmt)
    (hIdentity : PinPrimitiveIdentity.Stmt) (hBounds : PinPrimitiveBounds.Stmt) :
    PinPrimitive.Stmt := by
  unfold PinPrimitive.Stmt PinPrimitiveInputs.Stmt PinQuantified at *
  intro n hn φ A F hφ
  obtain ⟨L₀, hL₀⟩ := hInputs n hn φ A F hφ
  refine ⟨L₀, ?_⟩
  intro L instL hL hLarge hDyad K CL σ d c C hRules hσ hc hcC
  obtain ⟨Cr, transportMin, hCr, hTransport, hrest⟩ :=
    hL₀ L hL hLarge hDyad K CL σ d c C hRules hσ hc hcC
  refine ⟨Cr, transportMin, hCr, hTransport, ?_⟩
  intro transport hTr P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨Cp, C₂p, hCp, hC₂p, hrest⟩ := hrest transport hTr P Dlog H M₀ hP hH hM₀ p hp
  refine ⟨Cp, C₂p, hCp, hC₂p, ?_⟩
  intro M hM
  obtain ⟨a, m, liftMin, pinMin, q, ha, hm, hq, hrest⟩ := hrest M hM
  refine ⟨a, m, liftMin, pinMin, q, ha, hm, hq, ?_⟩
  intro qScore hqs actionOrder hAction Jorder hLift J' hPin jet score hscore
  obtain ⟨Ce, P₀, hCe, hP₀, hrest⟩ :=
    hrest qScore hqs actionOrder hAction Jorder hLift J' hPin jet score hscore
  refine ⟨Ce, P₀, hCe, hP₀, ?_⟩
  intro Pper hPper
  obtain ⟨B₀, hB₀, hHist⟩ := hrest Pper hPper
  refine ⟨B₀, hB₀, ?_⟩
  intro s β b B Y κ Cfree J m₀ j t w it iw hForm hLap hFree hReg hMargin hStrength D hFamily hScore
  have hReady := hHist s β b B Y κ Cfree J m₀ j t w
    hForm hLap hFree hReg hMargin hStrength D hFamily hScore
  intro k hk S a hStart
  obtain ⟨hFuture, hRange, hFibre, hCount⟩ := hReady k hk S a hStart
  constructor
  · intro _
    refine ⟨?_, hRange, hIdentity t w _ k a S hStart hFibre⟩
    intro i hi
    obtain ⟨hTensor, hAlt, _, _⟩ := hFibre.2.2.2.2.2.2.2 i hi
    exact ⟨hTensor, hFuture i hi, hAlt⟩
  · intro _ hSquare
    exact hBounds _ _ _ _ _ p M Cp Ce Cp j hp hCp hCe hCp.le le_rfl (hCount hSquare)

/-- Combine monotone conclusions on one transport multiplier, score moment, and set of orders. -/
theorem PinQuantified.and {test₁ test₂ : (n L J : ℕ) → [NeZero L] →
    (t w : ℕ → ℕ) → [∀ i, NeZero (t i)] → [∀ i, NeZero (w i)] →
    PinRun n L → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h₁ : PinQuantified test₁) (h₂ : PinQuantified test₂)
    (m₁ : ∀ n L J [NeZero L] t w
      [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] R B m₀ j p M Cr Cr' Cp Cp' Ce Ce',
      Cr ≤ Cr' → Cp ≤ Cp' → Ce ≤ Ce' → test₁ n L J t w R B m₀ j p M Cr Cp Ce →
        test₁ n L J t w R B m₀ j p M Cr' Cp' Ce')
    (m₂ : ∀ n L J [NeZero L] t w
      [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] R B m₀ j p M Cr Cr' Cp Cp' Ce Ce',
      Cr ≤ Cr' → Cp ≤ Cp' → Ce ≤ Ce' → test₂ n L J t w R B m₀ j p M Cr Cp Ce →
        test₂ n L J t w R B m₀ j p M Cr' Cp' Ce') :
    PinQuantified fun n L J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
      test₁ n L J t w R B m₀ j p M Cr Cp Ce ∧ test₂ n L J t w R B m₀ j p M Cr Cp Ce := by
  intro n hn φ A F hφ
  obtain ⟨L₁, h₁⟩ := h₁ n hn φ A F hφ
  obtain ⟨L₂, h₂⟩ := h₂ n hn φ A F hφ
  refine ⟨max L₁ L₂, ?_⟩
  intro L _ hL hLL hD K CL σ d c C a1 a2 a3 a4
  obtain ⟨Cr₁, T₁, hCr₁, hT₁, h₁⟩ :=
    h₁ L hL (le_trans (le_max_left _ _) hLL) hD K CL σ d c C a1 a2 a3 a4
  obtain ⟨Cr₂, T₂, hCr₂, hT₂, h₂⟩ :=
    h₂ L hL (le_trans (le_max_right _ _) hLL) hD K CL σ d c C a1 a2 a3 a4
  refine ⟨max Cr₁ Cr₂, max T₁ T₂, lt_max_of_lt_left hCr₁, lt_max_of_lt_left hT₁, ?_⟩
  intro T hT P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨Cp₁, C₂₁, hCp₁, hC₂₁, h₁⟩ :=
    h₁ T (le_trans (le_max_left _ _) hT) P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨Cp₂, C₂₂, hCp₂, hC₂₂, h₂⟩ :=
    h₂ T (le_trans (le_max_right _ _) hT) P Dlog H M₀ hP hH hM₀ p hp
  refine ⟨max Cp₁ Cp₂, max C₂₁ C₂₂, lt_max_of_lt_left hCp₁, lt_max_of_lt_left hC₂₁, ?_⟩
  intro M hM
  obtain ⟨a₁, n₁, l₁, k₁, q₁, x₁, y₁, z₁, h₁⟩ := h₁ M hM
  obtain ⟨a₂, n₂, l₂, k₂, q₂, x₂, y₂, z₂, h₂⟩ := h₂ M hM
  refine ⟨max a₁ a₂, max n₁ n₂, max l₁ l₂, max k₁ k₂, max q₁ q₂, ?_, ?_, ?_, ?_⟩
  · rcases le_total C₂₁ C₂₂ with h | h
    · rw [max_eq_right h]; exact x₂.trans_le (le_max_right _ _)
    · rw [max_eq_left h]; exact x₁.trans_le (le_max_left _ _)
  · rcases le_total a₁ a₂ with h | h
    · rw [max_eq_right h]; exact y₂.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact y₁.trans (le_max_left _ _)
  · exact z₁.trans (by exact_mod_cast le_max_left q₁ q₂)
  intro q hq ao hao jo hjo j' hj' jet cs hcs
  obtain ⟨Ce₁, P₁, b1, b2, h₁⟩ :=
    h₁ q ((le_max_left _ _).trans hq) ao ((le_max_left _ _).trans hao)
    jo ((le_max_left _ _).trans hjo) j' ((le_max_left _ _).trans hj') jet cs hcs
  obtain ⟨Ce₂, P₂, b3, b4, h₂⟩ :=
    h₂ q ((le_max_right _ _).trans hq) ao ((le_max_right _ _).trans hao)
    jo ((le_max_right _ _).trans hjo) j' ((le_max_right _ _).trans hj') jet cs hcs
  refine ⟨max Ce₁ Ce₂, max P₁ P₂, lt_max_of_lt_left b1, lt_max_of_lt_left b2, ?_⟩
  intro Pp hPp
  obtain ⟨B₁, c1, h₁⟩ := h₁ Pp ((le_max_left _ _).trans hPp)
  obtain ⟨B₂, c2, h₂⟩ := h₂ Pp ((le_max_right _ _).trans hPp)
  refine ⟨max B₁ B₂, lt_max_of_lt_left c1, ?_⟩
  intro s β b B Y κ Cf J m₀ j t w _ _ e1 e2 e3 e4 e5 e6 D e7 e8
  exact ⟨m₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (h₁ s β b B Y κ Cf J m₀ j t w e1 e2 e3 e4 e5 ((le_max_left _ _).trans e6) D e7 e8),
    m₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (h₂ s β b B Y κ Cf J m₀ j t w e1 e2 e3 e4 e5 ((le_max_right _ _).trans e6) D e7 e8)⟩

/-- Two statements in the frame hold on one history with one transport multiplier, one score moment
and one set of orders. Each keeps its own constants, bounded by the common ones. -/
theorem PinQuantified.both {test₁ test₂ : (n L J : ℕ) → [NeZero L] →
    (t w : ℕ → ℕ) → [∀ i, NeZero (t i)] → [∀ i, NeZero (w i)] →
    PinRun n L → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h₁ : PinQuantified test₁) (h₂ : PinQuantified test₂) :
    PinQuantified fun n L J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
      (∃ Cr' Cp' Ce', (0 < Cr' ∧ Cr' ≤ Cr) ∧ (0 < Cp' ∧ Cp' ≤ Cp) ∧ (0 < Ce' ∧ Ce' ≤ Ce) ∧
        test₁ n L J t w R B m₀ j p M Cr' Cp' Ce') ∧
      ∃ Cr' Cp' Ce', (0 < Cr' ∧ Cr' ≤ Cr) ∧ (0 < Cp' ∧ Cp' ≤ Cp) ∧ (0 < Ce' ∧ Ce' ≤ Ce) ∧
        test₂ n L J t w R B m₀ j p M Cr' Cp' Ce' := by
  have w₁ : PinQuantified fun n L J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
      ∃ Cr' Cp' Ce', (0 < Cr' ∧ Cr' ≤ Cr) ∧ (0 < Cp' ∧ Cp' ≤ Cp) ∧ (0 < Ce' ∧ Ce' ≤ Ce) ∧
        test₁ n L J t w R B m₀ j p M Cr' Cp' Ce' := by
    intro n hn φ A F hφ
    obtain ⟨L₀, h⟩ := h₁ n hn φ A F hφ
    refine ⟨L₀, fun L _ a1 a2 a3 K CL σ d c C b1 b2 b3 b4 => ?_⟩
    obtain ⟨Cr, T, hCr, hT, h⟩ := h L a1 a2 a3 K CL σ d c C b1 b2 b3 b4
    refine ⟨Cr, T, hCr, hT, fun T' hT' P D H M₀ c1 c2 c3 p hp => ?_⟩
    obtain ⟨Cp, C₂, hCp, hC₂, h⟩ := h T' hT' P D H M₀ c1 c2 c3 p hp
    refine ⟨Cp, C₂, hCp, hC₂, fun M hM => ?_⟩
    obtain ⟨a, x, l, k, q, d1, d2, d3, h⟩ := h M hM
    refine ⟨a, x, l, k, q, d1, d2, d3, fun q' hq x' hx l' hl k' hk Cj Cs hCs => ?_⟩
    obtain ⟨Ce, P₀, hCe, hP, h⟩ := h q' hq x' hx l' hl k' hk Cj Cs hCs
    refine ⟨Ce, P₀, hCe, hP, fun Pp hPp => ?_⟩
    obtain ⟨B₀, hB, h⟩ := h Pp hPp
    refine ⟨B₀, hB, ?_⟩
    intro s β b B Y κ Cf J m₀ j t w _ _ e1 e2 e3 e4 e5 e6 D e7 e8
    exact ⟨Cr, Cp, Ce, ⟨hCr, le_rfl⟩, ⟨hCp, le_rfl⟩, ⟨hCe, le_rfl⟩,
      h s β b B Y κ Cf J m₀ j t w e1 e2 e3 e4 e5 e6 D e7 e8⟩
  have w₂ : PinQuantified fun n L J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
      ∃ Cr' Cp' Ce', (0 < Cr' ∧ Cr' ≤ Cr) ∧ (0 < Cp' ∧ Cp' ≤ Cp) ∧ (0 < Ce' ∧ Ce' ≤ Ce) ∧
        test₂ n L J t w R B m₀ j p M Cr' Cp' Ce' := by
    intro n hn φ A F hφ
    obtain ⟨L₀, h⟩ := h₂ n hn φ A F hφ
    refine ⟨L₀, fun L _ a1 a2 a3 K CL σ d c C b1 b2 b3 b4 => ?_⟩
    obtain ⟨Cr, T, hCr, hT, h⟩ := h L a1 a2 a3 K CL σ d c C b1 b2 b3 b4
    refine ⟨Cr, T, hCr, hT, fun T' hT' P D H M₀ c1 c2 c3 p hp => ?_⟩
    obtain ⟨Cp, C₂, hCp, hC₂, h⟩ := h T' hT' P D H M₀ c1 c2 c3 p hp
    refine ⟨Cp, C₂, hCp, hC₂, fun M hM => ?_⟩
    obtain ⟨a, x, l, k, q, d1, d2, d3, h⟩ := h M hM
    refine ⟨a, x, l, k, q, d1, d2, d3, fun q' hq x' hx l' hl k' hk Cj Cs hCs => ?_⟩
    obtain ⟨Ce, P₀, hCe, hP, h⟩ := h q' hq x' hx l' hl k' hk Cj Cs hCs
    refine ⟨Ce, P₀, hCe, hP, fun Pp hPp => ?_⟩
    obtain ⟨B₀, hB, h⟩ := h Pp hPp
    refine ⟨B₀, hB, ?_⟩
    intro s β b B Y κ Cf J m₀ j t w _ _ e1 e2 e3 e4 e5 e6 D e7 e8
    exact ⟨Cr, Cp, Ce, ⟨hCr, le_rfl⟩, ⟨hCp, le_rfl⟩, ⟨hCe, le_rfl⟩,
      h s β b B Y κ Cf J m₀ j t w e1 e2 e3 e4 e5 e6 D e7 e8⟩
  refine SigmaModel.PinQuantified.and w₁ w₂ ?_ ?_ <;>
  · rintro n L J _ t w _ _ R B m₀ j p M Cr Cr' Cp Cp' Ce Ce' h1 h2 h3 ⟨x, y, z, ⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩, h⟩
    exact ⟨x, y, z, ⟨x1, x2.trans h1⟩, ⟨y1, y2.trans h2⟩, ⟨z1, z2.trans h3⟩, h⟩

/-- A statement in the frame holds at twice the moment on the same histories. -/
theorem PinQuantified.double {test : (n L J : ℕ) → [NeZero L] →
    (t w : ℕ → ℕ) → [∀ i, NeZero (t i)] → [∀ i, NeZero (w i)] →
    PinRun n L → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : PinQuantified test) :
    PinQuantified fun n L J => fun [_] t w [_] [_] R B m₀ j p M Cr Cp Ce =>
      test n L J t w R B m₀ j (2 * p) M Cr Cp Ce := by
  intro n hn φ A F hφ
  obtain ⟨L₀, h⟩ := h n hn φ A F hφ
  refine ⟨L₀, fun L _ a1 a2 a3 K CL σ d c C b1 b2 b3 b4 => ?_⟩
  obtain ⟨Cr, T, hCr, hT, h⟩ := h L a1 a2 a3 K CL σ d c C b1 b2 b3 b4
  refine ⟨Cr, T, hCr, hT, fun T' hT' P D H M₀ c1 c2 c3 p hp => ?_⟩
  obtain ⟨Cp, C₂, hCp, hC₂, h⟩ := h T' hT' P D H M₀ c1 c2 c3 (2 * p) (by linarith)
  refine ⟨Cp, C₂, hCp, hC₂, fun M hM => ?_⟩
  obtain ⟨a, x, l, k, q, d1, d2, d3, h⟩ := h M hM
  exact ⟨a, x, l, k, q, d1, d2, by linarith, h⟩

/-- The constant of the rules is nonnegative: the empty partial sum of a coefficient norm. -/
theorem LocRegularRules.nonneg {K : StepRules} {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {A : ℕ → ℝ} {C : ℝ} {σ : ℕ → ℕ → ℝ}
    (h : LocRegularRules K φ L A C σ) : 0 ≤ C := by
  have := (h.2.2.2.2.2 0 (1, 2) (by simp [polyOrders])).2 ∅
  simpa using this

/-- A larger bound of the old polynomial gives a weaker local class. -/
theorem LiftStepData.IsLocal.mono_poly {n L : ℕ} {D : LiftStepData n L} {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass}
    {σ : ℕ → ℕ → ℝ} {C C' : ℝ} {d : ℕ → ℕ} {Cj : ℕ → ℝ} (hC : C ≤ C') (h : D.IsLocal φ A F σ C d Cj) :
    D.IsLocal φ A F σ C' d Cj :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => ⟨(h.2.2.2.2.1 p hp).1,
    fun S => ((h.2.2.2.2.1 p hp).2 S).trans hC⟩, h.2.2.2.2.2⟩

end SigmaModel

