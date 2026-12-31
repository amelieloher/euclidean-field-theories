module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Stiff.ClockFamilies.General

/-!
# `ClockFamilies`: the input of the move theorems (P2:L1508–1536, L1651–1684, L1769)

From the passes and the estimates of one level, both grids satisfy `ObservationMoveInput.Valid`
for all trial ratios, the reference is symmetric and matched with the actual grid, and the folded
plane kernel is the invariant comparison matrix which the case n = 3 needs.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockFamilies

/-- What the move theorems ask of an actual and a reference input, with the comparison matrix
`Kbar` of the case n = 3. -/
structure PairInput {d : ℕ} (r : ClockRules d) (P : PassConstants r.t.τ) (C b : ℝ) (D : ℕ)
    (a a' : ObservationMoveInput (d+1)) (Kbar : Matrix a.g.X a.g.X ℝ) : Prop where
  actual : ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → a.Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
    (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ
  reference : ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → a'.Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
    (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ
  remainder : a'.g.remainder = 0
  symmetry : ReferenceSymmetry r.t.τ a'.I.U
  fine : a.g.fine ≤ a'.g.fine
  increment : IncrementMatch false r.t.τ C r.η r.s₀ a.I.U a'.I.U
  quadratic : IsQuadratic (min r.c r.aPred) r.B r.csp Kbar
  sparse : SparseDefect r.ε r.csp a.I.K Kbar
  translation : ∀ v x y, Kbar (x + v) (y + v) = Kbar x y

/-- The input of the moves on every pair of grids at every level. The constant `C` of the
energies is that of `StepRegularEnergy`; it precedes the tests. -/
theorem exists_pairInput {d : ℕ} (hd : 2 ≤ d) (hSH : ScalarHessianMatrix.Stmt)
    (r : ClockRules d) (hsize : r.Sizes) (hloc : r.LocalTests) (hpred : r.Predictions)
    (P : PassConstants r.t.τ) (hpass : r.Passes P) {C : ℝ} (hC : 1 ≤ C)
    (hE : ∀ (R : ℕ) [NeZero R] (τ b p : ℝ) (U : Config (Site R R) (d+1) → ℝ)
      (K : Matrix (Site R R) (Site R R) ℝ), 0 < τ → τ ≤ 1 →
      StepRegular τ r.csp b r.M r.M' p U K → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      (∀ x y, |K x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y)) →
      IsRegularEnergy τ C r.csp U)
    (htr : ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], MoveTruncation (R := R) (n := d+1) r.t) :
    ∃ b₀ N₀ : ℝ, 1 ≤ b₀ ∧ ∀ g g' : Grid, r.Pair g g' → N₀ ≤ g.coarse → ∀ b ≥ b₀,
      ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
      r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
      ∀ D : ℕ, 100 * (D + 1) ≤ g.coarse →
      ∃ Kbar, PairInput r P C b D (r.input P g I S) (r.input P g' I' S') Kbar := by
  have hn : 3 ≤ d+1 := by omega
  have hτ : 0 < r.t.τ := hloc.valid.2.2.2.2.1
  have hτ1 : r.t.τ ≤ 1 := hloc.valid.2.2.2.2.2.1.le
  have hB : 0 ≤ r.B := hsize.precision.2.1.le
  obtain ⟨bP, hbP, hpred⟩ := hpred
  obtain ⟨bS, N₀, -, hpass⟩ := hpass
  refine ⟨max bP bS, N₀, le_max_of_le_left hbP,
    fun g g' hp hN b hb k I I' κ hlev S S' hcen D hD => ?_⟩
  have hbP' : bP ≤ b := (le_max_left _ _).trans hb
  obtain ⟨hpa, hpa'⟩ := hpass g g' hp hN b ((le_max_right _ _).trans hb) k I I' κ hlev S S' hcen
  -- the bounds of one energy, from the level estimates and the prediction
  have key : ∀ g₁ : Grid, g₁.Legal → g₁.L = r.L → ∀ I₁ : Incoming g₁ (d+1),
      StepRegular r.t.τ r.csp b r.M r.M' r.p I₁.U I₁.K →
      IncrementMatch true r.t.τ 1 r.η r.s₀ I₁.U I₁.U →
      StripBound r.L r.α r.A r.E r.cK I₁.K (planeFold g₁.fine (convKer κ)) →
      I₁.Valid r.φ r.t.τ C r.csp (min r.c r.aPred) r.B r.csp r.η r.s₀ ∧
        IsQuadratic r.c r.B r.csp (planeFold g₁.fine (convKer κ)) ∧
        SparseDefect r.ε r.csp I₁.K (planeFold g₁.fine (convKer κ)) := by
    intro g₁ hg hgL I₁ hreg hm hstrip
    obtain ⟨hsym, hsum⟩ :=
      hSH (d+1) hn g₁.fine r.t.τ r.csp b r.M r.M' r.p I₁.U I₁.K hτ hreg
    obtain ⟨hQ, hQbar, hSp, -, -, -, -, hPB, -⟩ :=
      hpred b hbP' g₁ hg hgL k κ I₁.K hlev.bound hsym hsum hstrip
    have hen := hE g₁.fine r.t.τ b r.p I₁.U I₁.K hτ hτ1 hreg hsym hsum hQ.2.2.2
    refine ⟨⟨hen, hreg.2.2.1, quadratic_mono (min_le_left _ _) hQ, fun x Y μ => ?_,
      match_mono hC hm⟩, hQbar, hSp⟩
    refine (hPB x Y μ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  obtain ⟨hv, hQbar, hSp⟩ := key g hp.legal.1 hp.block.1 I hlev.actual.1 hlev.actual.2 hlev.strip
  obtain ⟨hv', -, -⟩ := key g' hp.legal.2 hp.block.2 I' hlev.reference.1 hlev.reference.2 (by
    rw [hlev.kernel]
    exact stripBound_self hsize.strip.1.le hsize.strip.2.1.le _)
  have hfine : ∀ g₁ : Grid, g₁.Legal → 3 ≤ g₁.fine := by
    intro g₁ hg
    obtain ⟨h1, h2, h3, -⟩ := hg
    have := Nat.mul_le_mul h2 h1
    omega
  have hroom := hp.room
  have valid : ∀ g₁ : Grid, g₁.Legal → g₁.L = r.L → 100 * (D + 1) ≤ g₁.coarse →
      ∀ (I₁ : Incoming g₁ (d+1)) (S₁ : Config g₁.Y (d+1) → Config g₁.X (d+1)),
      I₁.Valid r.φ r.t.τ C r.csp (min r.c r.aPred) r.B r.csp r.η r.s₀ →
      r.PassInput P b (r.input P g₁ I₁ S₁) → ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
      (r.input P g₁ I₁ S₁).Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
        (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ := by
    intro g₁ hg hgL hD₁ I₁ S₁ hI hP θ hθ hθ'
    exact ⟨hg, hgL, hD₁, hI, htr g₁.fine (hfine g₁ hg), hP.passes θ ⟨hθ, hθ'⟩⟩
  refine ⟨planeFold g.fine (convKer κ), ?_⟩
  exact
    { actual := valid g hp.legal.1 hp.block.1 hD I S hv hpa
      reference := valid g' hp.legal.2 hp.block.2 (by omega) I' S' hv' hpa'
      remainder := hp.reference
      symmetry := hlev.symmetry
      fine := show g.fine ≤ g'.fine by omega
      increment := match_mono hC hlev.pair
      quadratic := quadratic_mono (min_le_left _ _) hQbar
      sparse := hSp
      translation := planeFold_translate κ }

end SigmaModel.ClockFamilies
