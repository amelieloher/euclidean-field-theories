module

public import SigmaModel.Statements.Count.RuleAssembly

/-! # Raw continuity and quantitative restoration (L7062–L7092) -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- The smooth lists alone, or the cover lists alone. -/
def CountRemainder.part {n : ℕ} {G : Type} (cover : Bool) (e : CountRemainder n G) :
    CountRemainder n G :=
  match cover with
  | false => ⟨e.bulkSmooth, 0, e.foldedSmooth, 0, e.periodSmooth, 0⟩
  | true => ⟨0, e.bulkCover, 0, e.foldedCover, 0, e.periodCover⟩

/-- Quantities which depend on one admitted input and on two towers. -/
abbrev CountNearQuantity := ∀ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'], IsFrame e v → StepData → StepData → Periods G → Periods G' →
  StepScales n → ℕ → CountRemainder n G → ℝ≥0∞

/-- The quantity tends to zero at every fixed remaining depth, uniformly in the strength and in the
input (L7055–L7062). -/
def CountNear (D : CountNearQuantity) : Prop :=
  CountContinuityFrame fun {n} {_ _} h T V 𝒞 φ L H P Dlog W Kc C₀ =>
  CountDepthDomain n φ L H C₀ fun j U U' w _ =>
    ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
        a.Admitted U turnCodes s i 8 64 2 w →
        D h (T.stepData 𝒞 s i b W Kc) (V.stepData 𝒞 s i b W Kc) U U' s i a ≤ ENNReal.ofReal ε

/-- The smooth lists (`LogTupleBounds`, translations) or the cover lists (`LogJoinBounds`, after the
smooth lists) of the raw output. -/
def CountRuleRawNearPart.At (cover : Bool) (p : ℝ) : Prop :=
  CountNear fun _ X Y U U' s i a =>
    ((countRawLists X U U' a - countRawLists Y U U' a).part cover).atLevel U' s (i + 1) 7 p

/-- `CountRuleRawNearPart` for the exponents that the assembly uses: the target of the proof. -/
def CountRuleRawNearPart.Stmt : Prop := ∀ p : ℝ, 32 ≤ p → ∀ cover : Bool, CountRuleRawNearPart.At cover p

open Classical in
noncomputable def countRawSmoothTrunc {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn ℂ n G G') (A : ℕ) :
    TermFamily ℂ n G' :=
  fun o P E V => if X.T'.load X.M' P ≤ A then
    X.selections.smoothPart X.T' X.u' (fun c => c.1 + 1 ≤ A) o P E V else 0

open Classical in
noncomputable def countRawCoverTrunc {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn ℂ n G G') (A : ℕ) :
    WeightFamily ℂ n G' :=
  fun P J V => if X.T'.load X.M' P ≤ A then
    ∑' D : Finset (Selections.CorrKey G' ⊕ Finset (StepLabel G G')),
      if D.card ≤ A then X.selections.coverSummand X.T' X.u' P J D V else 0
    else 0

noncomputable def countRawTrunc {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepData) (U : Periods G) (U' : Periods G') (a : CountRemainder n G)
    (A : ℕ) : CountRemainder n G' :=
  let Y := X.onTorus U U' a.smooth a.cover
  let Z := X.onPlane a.bulk
  ⟨countRawSmoothTrunc Z A, countRawCoverTrunc Z A, 0, 0,
    countRawSmoothTrunc Y A, countRawCoverTrunc Y A⟩
 
/-- Uniform load and item-count tails of the literal raw sums (L7062–L7071).
The smoothness and positive normalizers permit the weighted triangle estimate. -/
def CountRuleRawTail.At (p : ℝ) (cover : Bool) : Prop :=
  CountContinuityFrame fun {n} {_ _} _ T V 𝒞 φ L H P Dlog W Kc C₀ =>
  CountDepthDomain n φ L H C₀ fun j U U' w _ =>
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ i, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
        a.Admitted U turnCodes s i 8 64 2 w →
        ∀ F : CountTower, F = T ∨ F = V →
        let X := F.stepData 𝒞 s i b W Kc
        let f := (countRawLists X U U' a).part cover
        let g := (countRawTrunc X U U' a A).part cover
        0 < s.δ (i + 1) ∧ 0 < s.ω (i + 1) ∧
        f.IsSmooth U' 7 (s.u (i + 1)) ∧ g.IsSmooth U' 7 (s.u (i + 1)) ∧
        (f - g).atLevel U' s (i + 1) 7 p ≤ ENNReal.ofReal ε ∧
        (g - f).atLevel U' s (i + 1) 7 p ≤ ENNReal.ofReal ε

/-- `CountRuleRawTail` for the exponents that the assembly uses: the target of the proof. -/
def CountRuleRawTail.Stmt : Prop := ∀ p : ℝ, 32 ≤ p → ∀ cover : Bool, CountRuleRawTail.At p cover
 
/-- Uniform retained-pattern comparison (L7073–L7092). For covers use the full
smooth comparison, since each correction reads a full smooth coefficient. -/
def CountRuleRawKeptNear.At (p : ℝ) (cover : Bool) : Prop :=
  (cover = true → CountRuleRawNearPart.At false p) →
  CountContinuityFrame fun {n} {_ _} _ T V 𝒞 φ L H P Dlog W Kc C₀ =>
  CountDepthDomain n φ L H C₀ fun j U U' w _ =>
    ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
        a.Admitted U turnCodes s i 8 64 2 w →
        let X := T.stepData 𝒞 s i b W Kc
        let Y := V.stepData 𝒞 s i b W Kc
        ((countRawTrunc X U U' a A).part cover -
          (countRawTrunc Y U U' a A).part cover).atLevel
            U' s (i + 1) 7 p ≤ ENNReal.ofReal ε

/-- `CountRuleRawKeptNear` for the exponents that the assembly uses: the target of the proof. -/
def CountRuleRawKeptNear.Stmt : Prop := ∀ p : ℝ, 32 ≤ p → ∀ cover : Bool, CountRuleRawKeptNear.At p cover


/-- Uniform local transfer of a tolerance, at fixed periods and depth (L7071). -/
def CountNearTransferAt (D E : CountNearQuantity) : Prop :=
  CountContinuityFrame fun {n} {_ _} h T V 𝒞 φ L H P Dlog W Kc C₀ =>
  CountDepthDomain n φ L H C₀ fun j U U' w _ =>
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
        a.Admitted U turnCodes s i 8 64 2 w →
        let X := T.stepData 𝒞 s i b W Kc
        let Y := V.stepData 𝒞 s i b W Kc
        D h X Y U U' s i a ≤ ENNReal.ofReal η → E h X Y U U' s i a ≤ ENNReal.ofReal ε

/-- The raw smooth or cover distance at exponent p (L7064–L7071). -/
noncomputable def countRawDistance (cover : Bool) (p : ℝ) : CountNearQuantity :=
  fun _ X Y U U' s i a =>
    ((countRawLists X U U' a - countRawLists Y U U' a).part cover).atLevel U' s (i + 1) 7 p

/-- Strength differences at a fixed input (L7017–L7019). -/
noncomputable def countStrengthDistance : CountNearQuantity :=
  fun h X Y _ _ _ _ a =>
    ENNReal.ofReal ‖(X.restoration a.bulk h).strength - (Y.restoration a.bulk h).strength‖

/-- Restored smooth or cover distance at exponent 32 (L7095–L7099). -/
noncomputable def countRestoredDistance (cover : Bool) : CountNearQuantity :=
  fun h X Y U U' s i a =>
    (((countRule h _ _ X U U' a).remainder - (countRule h _ _ Y U U' a).remainder).part
      cover).atLevel U' s (i + 1) 7 32

/-- Continuity of affine coefficient extraction (L7005–L7019, L7071). -/
def CountTransferStrength.Stmt : Prop :=
  ∃ p : ℝ, 32 ≤ p ∧ CountNearTransferAt (countRawDistance false p) countStrengthDistance

/-- Counterterms, changes of polynomial powers, folding and gathering (L7005–L7021). -/
def CountTransferSmooth.Stmt : Prop :=
  ∃ p : ℝ, 32 ≤ p ∧ CountNearTransferAt
    (fun h X Y U U' s i a =>
      max (countRawDistance false p h X Y U U' s i a) (countStrengthDistance h X Y U U' s i a))
    (countRestoredDistance false)

/-- Mask changes and the joined cover (L7023–L7028). -/
def CountTransferCover.Stmt : Prop :=
  ∃ p : ℝ, 32 ≤ p ∧ CountNearTransferAt
    (fun h X Y U U' s i a =>
      max (countRawDistance false p h X Y U U' s i a)
        (max (countRawDistance true p h X Y U U' s i a) (countStrengthDistance h X Y U U' s i a)))
    (countRestoredDistance true)

/-- The triangle inequality at the exponent required by the raw majorants (L7062). -/
def CountRawTriangle.Stmt : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] (U : Periods G) (s : StepScales n) (i : ℕ)
    (p : ℝ), 0 < s.δ i → 0 < s.ω i → ∀ a b c : CountRemainder n G,
      a.IsSmooth U 7 (s.u i) → b.IsSmooth U 7 (s.u i) → c.IsSmooth U 7 (s.u i) →
      (a - c).atLevel U s i 7 p ≤ (a - b).atLevel U s i 7 p + (b - c).atLevel U s i 7 p


theorem smoothNorm_zero {n : ℕ} {J : Type} [AddCommGroup J] (T : Periods J) (r M : ℕ) (u s : ℝ) :
    CountRemainder.smoothNorm T r M u s (0 : TermFamily ℂ n J) = 0 := by
  have h : ∀ (o : J) (E : Finset (EdgeOf J)),
      CountRemainder.jet T r u o E (0 : Config J n → ℂ) = 0 := fun o E => by
    refine le_antisymm ?_ bot_le
    refine (iInf_le _ ⟨0, fun _ => 0, by simp, fun m _ q _ A _ => ?_⟩).trans (by simp)
    change ‖iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℂ)) 0 _‖ ≤ 0
    rw [show (fun _ : Fin m → ℝ => (0 : ℂ)) = 0 from rfl, iteratedFDeriv_zero]
    simp
  simp only [CountRemainder.smoothNorm]
  refine le_antisymm (iSup_le fun o => ?_) bot_le
  simp only [show ∀ p : Finset J × Finset (EdgeOf J), (0 : TermFamily ℂ n J) o p.1 p.2 = 0 from
    fun _ => rfl, h, mul_zero, tsum_zero, le_refl]

theorem coverNorm_zero {n : ℕ} {J : Type} [AddCommGroup J] (T : Periods J) (M : ℕ) (s : ℝ) :
    CountRemainder.coverNorm T M s (0 : WeightFamily ℂ n J) = 0 := by
  classical
  simp [CountRemainder.coverNorm]

theorem CountRemainder.atLevel_eq_max {n : ℕ} {G : Type} [AddCommGroup G] (e : CountRemainder n G)
    (T : Periods G) (s : StepScales n) (i r : ℕ) (p : ℝ) :
    e.atLevel T s i r p = max ((e.part false).atLevel T s i r p)
      ((e.part true).atLevel T s i r p) := by
  simp [CountRemainder.atLevel, CountRemainder.norm, CountRemainder.part, smoothNorm_zero,
    coverNorm_zero]

theorem CountNear.of_le_max {D D₁ D₂ : CountNearQuantity} (h₁ : CountNear D₁) (h₂ : CountNear D₂)
    (h : ∀ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (f : IsFrame e v)
      X Y (U : Periods G) (U' : Periods G') s i a,
      D f X Y U U' s i a ≤ max (D₁ f X Y U U' s i a) (D₂ f X Y U U' s i a)) : CountNear D := by
  apply CountContinuityFrame.map (CountContinuityFrame.and h₁ h₂)
  intro n e v f T V Cl φ L H P Dl W K C _ _ hh j hj G G' _ _ _ _ U U' w w' hc hl hl' hs hm hm' ε hε
  obtain ⟨i₁, h1⟩ := hh.1 j hj G G' U U' w w' hc hl hl' hs hm hm' ε hε
  obtain ⟨i₂, h2⟩ := hh.2 j hj G G' U U' w w' hc hl hl' hs hm hm' ε hε
  refine ⟨max i₁ i₂, fun i hi hi0 b hb a ha => (h _ _ _ _ _ _ _ _).trans (max_le ?_ ?_)⟩
  · exact h1 i ((le_max_left _ _).trans hi) hi0 b hb a ha
  · exact h2 i ((le_max_right _ _).trans hi) hi0 b hb a ha


theorem countRuleNear_iff : CountRuleNear.Stmt ↔ CountNear fun h X Y U U' s i a =>
    ((countRule h _ _ X U U' a).remainder - (countRule h _ _ Y U U' a).remainder).atLevel
      U' s (i + 1) 7 32 := by
  unfold CountRuleNear.Stmt CountNear CountDepthDomain
  exact Iff.rfl


/-- The part projection commutes with differences. -/
theorem CountRemainder.part_sub {n : ℕ} {G : Type} (cover : Bool)
    (a b : CountRemainder n G) : (a - b).part cover = a.part cover - b.part cover := by
  cases cover <;> simp [CountRemainder.part, HSub.hSub, Sub.sub] <;> exact ⟨rfl, rfl⟩

/-- Combine the two absolute truncation errors and the retained comparison (L7062–L7092). -/
theorem countRuleRawNearPart (p : ℝ) (cover : Bool)
    (ht : CountRuleRawTail.At p cover) (hk : CountRuleRawKeptNear.At p cover)
    (hs : cover = true → CountRuleRawNearPart.At false p)
    (htri : CountRawTriangle.Stmt) : CountRuleRawNearPart.At cover p := by
  apply CountContinuityFrame.map (CountContinuityFrame.and ht (hk hs))
  intro n e v h T V Cl φ L H P D W K C _ _ hh j hj G G' _ _ _ _ U U' w w'
    hc hl hl' hww hm hm' ε hε
  obtain ⟨A, hA⟩ := hh.1 j hj G G' U U' w w' hc hl hl' hww hm hm' (ε / 3) (by positivity)
  obtain ⟨i₀, hi₀⟩ := hh.2 j hj G G' U U' w w' hc hl hl' hww hm hm' A (ε / 3) (by positivity)
  refine ⟨i₀, ?_⟩
  intro i hi hi' s b hb a ha
  let X := T.stepData Cl s i b W K
  let Y := V.stepData Cl s i b W K
  let f := (countRawLists X U U' a).part cover
  let g := (countRawTrunc X U U' a A).part cover
  let f' := (countRawLists Y U U' a).part cover
  let g' := (countRawTrunc Y U U' a A).part cover
  obtain ⟨hδ, hω, hf, hg, hfg, _⟩ := hA i hi' b hb a ha T (.inl rfl)
  obtain ⟨_, _, hf', hg', _, hgf'⟩ := hA i hi' b hb a ha V (.inr rfl)
  have hgg' := hi₀ i hi hi' b hb a ha
  have h1 := htri U' s (i + 1) p hδ hω f g f' hf hg hf'
  have h2 := htri U' s (i + 1) p hδ hω g g' f' hg hg' hf'
  change ((countRawLists X U U' a - countRawLists Y U U' a).part cover).atLevel
    U' s (i + 1) 7 p ≤ ENNReal.ofReal ε
  rw [CountRemainder.part_sub]
  refine h1.trans ((add_le_add hfg (h2.trans (add_le_add hgg' hgf'))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have heq : ε / 3 + (ε / 3 + ε / 3) = ε := by ring
  rw [heq]

/-- Pass a raw estimate through a local tolerance estimate (L7071). -/
theorem CountNear.transfer {D E : CountNearQuantity} (hD : CountNear D)
    (hE : CountNearTransferAt D E) : CountNear E := by
  apply CountContinuityFrame.map (CountContinuityFrame.and hD hE)
  intro n e v h T V Cl φ L H P Dl W K C _ _ hh j hj G G' _ _ _ _ U U' w w'
    hc hl hl' hs hm hm' ε hε
  obtain ⟨η, hη, i₂, h₂⟩ := hh.2 j hj G G' U U' w w' hc hl hl' hs hm hm' ε hε
  obtain ⟨i₁, h₁⟩ := hh.1 j hj G G' U U' w w' hc hl hl' hs hm hm' η hη
  refine ⟨max i₁ i₂, fun i hi hi0 b hb a ha => ?_⟩
  exact h₂ i ((le_max_right ..).trans hi) hi0 b hb a ha
    (h₁ i ((le_max_left ..).trans hi) hi0 b hb a ha)

/-- The three local transfers and four raw estimates give one-input continuity. -/
theorem countRuleNear_of_parts
    (ht : ∀ p : ℝ, 32 ≤ p → ∀ cover, CountRuleRawTail.At p cover)
    (hk : ∀ p : ℝ, 32 ≤ p → ∀ cover, CountRuleRawKeptNear.At p cover)
    (htri : CountRawTriangle.Stmt)
    (hs : CountTransferStrength.Stmt) (hf : CountTransferSmooth.Stmt)
    (hc : CountTransferCover.Stmt) : CountRuleNear.Stmt := by
  have hRawSmooth (p : ℝ) (hp : 32 ≤ p) : CountRuleRawNearPart.At false p :=
    countRuleRawNearPart p false (ht p hp false) (hk p hp false)
      (fun hfalse => Bool.noConfusion hfalse) htri
  have hRaw (p : ℝ) (hp : 32 ≤ p) (cover : Bool) : CountNear (countRawDistance cover p) :=
    countRuleRawNearPart p cover (ht p hp cover) (hk p hp cover) (fun _ => hRawSmooth p hp) htri
  obtain ⟨p₁, hp₁, hs⟩ := hs
  obtain ⟨p₂, hp₂, hf⟩ := hf
  obtain ⟨p₃, hp₃, hc⟩ := hc
  have hS : CountNear countStrengthDistance :=
    @CountNear.transfer (countRawDistance false p₁) countStrengthDistance
      (fun {n} => hRaw p₁ hp₁ false (n := n)) @hs
  have hFinput : CountNear (fun h X Y U U' s i a =>
      max (countRawDistance false p₂ h X Y U U' s i a) (countStrengthDistance h X Y U U' s i a)) :=
    @CountNear.of_le_max _ (countRawDistance false p₂) countStrengthDistance
      (fun {n} => hRaw p₂ hp₂ false (n := n)) @hS (fun _ _ _ _ _ _ _ _ => le_rfl)
  have hF : CountNear (countRestoredDistance false) := @CountNear.transfer _ _ @hFinput @hf
  have hCinput₁ : CountNear (fun h X Y U U' s i a =>
      max (countRawDistance true p₃ h X Y U U' s i a) (countStrengthDistance h X Y U U' s i a)) :=
    @CountNear.of_le_max _ (countRawDistance true p₃) countStrengthDistance
      (fun {n} => hRaw p₃ hp₃ true (n := n)) @hS (fun _ _ _ _ _ _ _ _ => le_rfl)
  have hCinput : CountNear (fun h X Y U U' s i a =>
      max (countRawDistance false p₃ h X Y U U' s i a)
        (max (countRawDistance true p₃ h X Y U U' s i a)
          (countStrengthDistance h X Y U U' s i a))) :=
    @CountNear.of_le_max _ (countRawDistance false p₃) _
      (fun {n} => hRaw p₃ hp₃ false (n := n)) @hCinput₁ (fun _ _ _ _ _ _ _ _ => le_rfl)
  have hC : CountNear (countRestoredDistance true) := @CountNear.transfer _ _ @hCinput @hc
  have key : CountNear _ := @CountNear.of_le_max
    (fun h X Y U U' s i a => ((countRule h _ _ X U U' a).remainder -
      (countRule h _ _ Y U U' a).remainder).atLevel U' s (i + 1) 7 32) _ _ @hF @hC
    fun _ _ _ _ _ _ _ _ => (CountRemainder.atLevel_eq_max _ _ _ _ _ _).le
  intro n
  exact countRuleNear_iff.2 @key

/-- The complete continuity assembly from the raw and local transfer estimates. -/
theorem assembleCountRotationContinuity (hr : CountRuleRestores.Stmt)
    (hh : CountRuleHolomorphic.Stmt) (hd : CountRuleDisk.Stmt)
    (hn : CountAdmittedNorm.Stmt) (ht : CountDistanceLaws.Stmt) (hc : CountContract.Stmt)
    (hTail : ∀ p : ℝ, 32 ≤ p → ∀ cover, CountRuleRawTail.At p cover)
    (hKept : ∀ p : ℝ, 32 ≤ p → ∀ cover, CountRuleRawKeptNear.At p cover)
    (htri : CountRawTriangle.Stmt) (hs : CountTransferStrength.Stmt)
    (hf : CountTransferSmooth.Stmt) (hw : CountTransferCover.Stmt) :
    CountRotationContinuity.Stmt :=
  countRotationContinuity hr hh hd hn ht hc (countRuleNear_of_parts hTail hKept htri hs hf hw)

end SigmaModel
