module

public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Statements.Step.NominalFold
public import SigmaModel.Statements.Exp.Bulk

/-! Assembly of the raw error (l.step.restore/low, L2008–L2010, L2064–L2114). -/

@[expose] public section


namespace SigmaModel


private theorem gather_add {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (M : ℕ) (F H : TermFamily 𝕜 n G) :
    (F + H).gather T M = F.gather T M + H.gather T M := by
  classical
  funext Y P E V
  simp only [TermFamily.gather, Pi.add_apply]
  split_ifs
  · simp only [Finset.sum_add_distrib]
  · simp
  · rfl

/-- Separate the high and low orders and the single old smooth vertex. -/
theorem rawError_decomposition {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (N : TermFamily 𝕜 n Lattice)
    (h : ∀ o P E V, X.smoothOut o P E V = X.lowOut o P E V + X.highOut o P E V) :
    (X.smoothOut - X.T'.foldTerms N).gather X.T' X.M' =
      X.highOut.gather X.T' X.M' + X.transfer +
        ((X.lowOut - X.smoothSingles) - X.T'.foldTerms N).gather X.T' X.M' := by
  have hs : X.smoothOut - X.T'.foldTerms N =
      X.highOut + X.smoothSingles + ((X.lowOut - X.smoothSingles) - X.T'.foldTerms N) := by
    funext Y P E V
    simp only [Pi.add_apply, Pi.sub_apply, h]
    abel
  rw [hs, gather_add, gather_add]
  rfl

theorem TermFamily.addTestedBounds {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r M : ℕ} {u s A B : ℝ} {F H : TermFamily 𝕜 n G}
    (hF : F.IsLocal T r u ∧ F.NormLe T r M u s A)
    (hH : H.IsLocal T r u ∧ H.NormLe T r M u s B) :
    (F + H).IsLocal T r u ∧ (F + H).NormLe T r M u s (A + B) := by
  obtain ⟨f, hf, hf'⟩ := hF.2
  obtain ⟨g, hg, hg'⟩ := hH.2
  have localJet := fun o P E => Periods.SmoothLe.add
    (show T.SmoothLe r u o E (F o P E) (f o P E) from ⟨hF.1.smooth o P E, hf o P E⟩)
    (show T.SmoothLe r u o E (H o P E) (g o P E) from ⟨hH.1.smooth o P E, hg o P E⟩)
  refine ⟨⟨?_, ?_, ?_, fun o P E => (localJet o P E).1⟩, fun o P E => f o P E + g o P E,
    fun o P E => (localJet o P E).2, ?_⟩
  · intro o P E h
    by_cases hz : F o P E = 0
    · apply hH.1.supp o P E
      intro hg0
      apply h
      simp only [Pi.add_apply, hz, hg0, add_zero]
    · exact hF.1.supp o P E hz
  · intro o P E q q' hq
    exact congrArg₂ (· + ·) (hF.1.isLocal o P E hq) (hH.1.isLocal o P E hq)
  · intro o P E g q
    exact congrArg₂ (· + ·) (hF.1.invariant o P E g q) (hH.1.invariant o P E g q)
  · intro o S
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hf' o S) (hg' o S)

/-- Small-support agreement restricted to the old singleton list (L2008–L2010, L2112).
Uses TorusSelectionGeometry and TorusSelectionIntegral before summing the singletons. -/
def SmoothSinglesAgreement.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ w X₀ D X =>
      let B : BulkPart 𝕜 n := ⟨0, (X₀.onPlane D).smoothSingles, 0⟩
      B.Agrees X.T' w X.smoothSingles 0

/-- Transport the gathered ball at its lifted anchor (L2008–L2010, L2097–L2114).
OutputAgrees handles the low lists, with a separate restriction to old singletons.
The nominal part uses FoldGather and FoldSmallCovariant. -/
def LowBallTransport.Stmt : Prop :=
  OutputAgrees.Stmt → SmoothSinglesAgreement.Stmt → FoldGather.Stmt → FoldSmallCovariant.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ G'} _ _ _ _ _ _ _ w X₀ D X =>
      4 * (X₀.M' : ℝ) + 4 ≤ w →
      ∀ (Y : G') (V : Config G' n),
        let P := X.T'.ball X₀.M' Y
        let E := X.T'.bondsIn P
        let Y₀ := X.T'.lift Y
        let P₀ := Periods.plane.ball X₀.M' Y₀
        let E₀ := Periods.plane.bondsIn P₀
        let B : StepOn 𝕜 n Lattice Lattice := X₀.onPlane D
        (∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X₀.u') →
        (X.lowOut - X.smoothSingles).gather X.T' X₀.M' Y P E V =
          (B.lowOut - B.smoothSingles).gather Periods.plane X₀.M' Y₀ P₀ E₀
            (fun x => V (X.T'.proj x))

/-- The complementary raw estimate. The nominal away terms are folded only on tested
graphs. LowAway supplies the old-polynomial displacement tail before folding. -/
def RawAwayBounds.Stmt : Prop :=
  LowAway.Stmt → NominalTerms.Stmt → StepIncrementBound.Stmt → LargeStep.Stmt →
  FoldGather.Stmt → FoldTermBound.Stmt → NominalRegularity.Stmt →
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ m K r _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let N := (X₀.restoration D h).nominal ((X₀.drop n : ℝ) : 𝕜)
          ((X₀.increment n : ℝ) : 𝕜)
        ((X.lowOut - X.smoothSingles - X.T'.foldTerms N).away X.T' X₀.M').NormLe
          X.T' r X₀.M' X₀.u' s (K * X₀.eps ^ 6 * X₀.big ^ m)

/-- The separate estimates used in the raw-error sum. The low estimate transports
the plane ball by RawAgreement and FoldGather and uses LowAway outside the ball.
The high estimate uses ExpLogDisk and the bounded load of the gather ball. -/
def RawErrorPieces.Stmt : Prop :=
  ExpLogDisk.Stmt → Contract.At true → LowMoments.Stmt → LowKernels.Stmt → ModelTaylor.Stmt →
  RawAgreement.At false → LowAway.Stmt → NominalTerms.Stmt → StepIncrementBound.Stmt →
  FoldGather.Stmt → FoldSmallCovariant.Stmt → NominalFoldAbsolute.Stmt →
  OutputAgrees.Stmt → SmoothSinglesAgreement.Stmt → LargeStep.Stmt → FoldTermBound.Stmt →
  NominalRegularity.Stmt → LowBallTransport.Stmt → RawAwayBounds.Stmt →
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ Cs : ℝ, 0 < Cs ∧
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ m K r δ _ _ X₀ D X =>
      (∀ o P E V, X.smoothOut o P E V = X.lowOut o P E V + X.highOut o P E V) ∧
      let H := X.highOut.gather X.T' X.M'
      let A := K * X₀.eps ^ 6 * X₀.big ^ m
      H.IsLocal X.T' r X₀.u' ∧ H.NormLe X.T' r X₀.M' X₀.u' s (A / 2) ∧
      X.transfer.IsLocal X.T' r X₀.u' ∧
      X.transfer.NormLe X.T' r X₀.M' X₀.u' s (Cs / (X₀.g.side : ℝ) ^ 2 * δ) ∧
      ∀ (e v : Amb n) (h : IsFrame e v),
        let N := (X₀.restoration D h).nominal ((X₀.drop n : ℝ) : 𝕜)
          ((X₀.increment n : ℝ) : 𝕜)
        let L := ((X.lowOut - X.smoothSingles) - X.T'.foldTerms N).gather X.T' X.M'
        L.IsLocal X.T' r X₀.u' ∧ L.NormLe X.T' r X₀.M' X₀.u' s (A / 2)

/-- The analytic pieces imply RawError after adding their anchored jet budgets. -/
theorem rawError (h : RawErrorPieces.Stmt) (hE : ExpLogDisk.Stmt) (hC : Contract.At true)
    (hM : LowMoments.Stmt) (hK : LowKernels.Stmt) (hT : ModelTaylor.Stmt)
    (hA : RawAgreement.At false) (hL : LowAway.Stmt) (hN : NominalTerms.Stmt)
    (hI : StepIncrementBound.Stmt) (hG : FoldGather.Stmt) (hF : FoldSmallCovariant.Stmt)
    (hAbs : NominalFoldAbsolute.Stmt) (hOut : OutputAgrees.Stmt)
    (hSingles : SmoothSinglesAgreement.Stmt) (hS : LargeStep.Stmt) (hFold : FoldTermBound.Stmt)
    (hReg : NominalRegularity.Stmt) (hBall : LowBallTransport.Stmt) (hAway : RawAwayBounds.Stmt) :
    RawError.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨Cs, hCs, h⟩ := h hE hC hM hK hT hA hL hN hI hG hF hAbs
    hOut hSingles hS hFold hReg hBall hAway n Cl s hn hCl hs
  refine ⟨Cs, hCs, Uniformly.mono (by omega) h ?_⟩
  intro m K X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hOver e v hf
  obtain ⟨split, hi, hiN, tr, trN, low⟩ := H 𝕜 G G' D X r δ κ w hOver
  have eqM : X.M' = X₀.M' := congrArg StepData.M' hOver.data
  dsimp only
  rw [← eqM, rawError_decomposition X _ split]
  have h := (TermFamily.addTestedBounds (TermFamily.addTestedBounds ⟨hi, hiN⟩ ⟨tr, trN⟩)
    (low e v hf)).2
  rw [← eqM] at h
  exact h.mono (by ring_nf; exact le_rfl)

end SigmaModel

