module

public import SigmaModel.Proofs.Stiff.ClockFamilies.Input

/-!
# `ClockFamilies`: the families for fixed rules (P2:L1508–1536, L1651–1684, L1769)

The conclusions of the two move theorems at the tests of the rules give `ClockRules.Families`.

* n ≥ 4: the patch radius is `⌈B (1 + log b)⌉`, and the grids are large by a multiple of
  `1 + log b`.
* n = 3: the patch radius `D` is fixed. The constant `b₀` is taken above `exp D`, so that
  `D ≤ B (1 + log b)`. There are no paths, so the path constant of the moves may be 1.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockFamilies

/-- Without paths the path constant is not read. -/
private theorem good_cpath {n : ℕ} {a : ObservationMoveInput n} {φ : ℝ → ℝ} {t : Tests}
    {cτ : PassProfile (t.τ/4) (t.τ/2)} {cm : PassProfile (1/4) (1/2)}
    {b θ B c₀ cpath cpath' cnoise : ℝ} {k D N : ℕ} {rules : a.Rules}
    (h : a.Good φ t cτ cm b θ B c₀ cpath cnoise k D N false rules) :
    a.Good φ t cτ cm b θ B c₀ cpath' cnoise k D N false rules := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun j => ⟨(h3 j).1, (h3 j).2.1, fun h => absurd h Bool.false_ne_true,
    (h3 j).2.2.2⟩, h4⟩

/-- The families for n ≥ 4 from the conclusion of `CompactObservationMatchedMoves` at the tests
of the rules, P2:L1509–1536, L1769. -/
theorem families_matched {d : ℕ} (hd : 3 ≤ d) (hSH : ScalarHessianMatrix.Stmt)
    (r : ClockRules d) (hsize : r.Sizes) (hloc : r.LocalTests) (hpred : r.Predictions)
    (P : PassConstants r.t.τ) (hpass : r.Passes P) {C : ℝ} (hC : 1 ≤ C)
    (hE : ∀ (R : ℕ) [NeZero R] (τ b p : ℝ) (U : Config (Site R R) (d+1) → ℝ)
      (K : Matrix (Site R R) (Site R R) ℝ), 0 < τ → τ ≤ 1 →
      StepRegular τ r.csp b r.M r.M' p U K → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      (∀ x y, |K x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y)) →
      IsRegularEnergy τ C r.csp U)
    (htr : ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], MoveTruncation (R := R) (n := d+1) r.t)
    (H : ∃ (B c₀ cpath cnoise b₀ : ℝ) (k N : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 0 < cpath ∧ 0 < cnoise ∧ 1 ≤ b₀ ∧ 0 < k ∧
      ∀ b : ℝ, b₀ ≤ b → let D := ⌈B * (1 + Real.log b)⌉₊
      ∀ ref : ObservationMoveInput (d+1),
        (∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → ref.Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
          (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ) →
        ref.g.remainder = 0 → ReferenceSymmetry r.t.τ ref.I.U →
      ∃ baseRef : ref.Rules, ∃ ratiosRef : ∀ j, (baseRef j).RatioFamily,
        ref.ReferenceRules r.φ r.t P.cτ P.cm b B c₀ cpath cnoise k D N true
          baseRef ratiosRef ∧
      ∀ a : ObservationMoveInput (d+1),
        (∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → a.Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
          (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ) →
        a.g.fine ≤ ref.g.fine →
        IncrementMatch false r.t.τ C r.η r.s₀ a.I.U ref.I.U →
      ∃ base : a.Rules, ∃ ratios : ∀ j, (base j).RatioFamily,
        a.ActualRules ref r.φ r.t P.cτ P.cm b B c₀ cpath cnoise k D N true
          baseRef ratiosRef base ratios) :
    ∃ K : MoveConstants, K.Positive ∧ r.Families P K := by
  obtain ⟨bI, N₀, hbI, hinput⟩ :=
    exists_pairInput (by omega) hSH r hsize hloc hpred P hpass hC hE htr
  obtain ⟨Bm, c₀, cpath, cnoise, bm, k, N, hBm, hc₀, hcpath, hcnoise, -, hk, H⟩ := H
  refine ⟨⟨Bm, c₀, cpath, cnoise, k, N⟩, ⟨hBm, hc₀, hcpath, hcnoise, hk⟩, ?_⟩
  refine ⟨max bI bm, max (100 * (Bm+2)) N₀, 1, le_max_of_le_left hbI,
    lt_max_of_lt_left (by linarith), fun g g' hp b hb hg k' I I' κ hlev S₁ S₁' hcen => ?_⟩
  have hb1 : 1 ≤ b := hbI.trans ((le_max_left _ _).trans hb)
  have hlog : 1 ≤ 1 + Real.log b := by linarith [Real.log_nonneg hb1]
  rw [pow_one] at hg
  have hN : N₀ ≤ g.coarse := by
    refine le_trans ?_ hg
    refine (le_max_right (100 * (Bm+2)) N₀).trans (le_mul_of_one_le_right ?_ hlog)
    exact le_trans (by linarith) (le_max_left _ _)
  have hBl : 0 ≤ Bm * (1 + Real.log b) := mul_nonneg (by linarith) (by linarith)
  have hDlt := Nat.ceil_lt_add_one hBl
  have hD : 100 * (⌈Bm * (1 + Real.log b)⌉₊ + 1) ≤ g.coarse := by
    have h1 : (100 : ℝ) * (⌈Bm * (1 + Real.log b)⌉₊ + 1) ≤ g.coarse := by
      refine le_trans ?_ hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (100 * (Bm+2)) N₀)
        (by linarith : (0 : ℝ) ≤ 1 + Real.log b))
      nlinarith only [hDlt, hlog, hBm]
    exact_mod_cast h1
  obtain ⟨Kbar, hin⟩ := hinput g g' hp hN b ((le_max_left _ _).trans hb) k' I I' κ hlev
    S₁ S₁' hcen _ hD
  obtain ⟨baseRef, ratiosRef, href, hact⟩ := H b ((le_max_right _ _).trans hb)
    (r.input P g' I' S₁') hin.reference hin.remainder hin.symmetry
  obtain ⟨base, ratios, hact⟩ := hact (r.input P g I S₁) hin.actual hin.fine hin.increment
  have h4 : decide (4 ≤ d+1) = true := decide_eq_true (by omega)
  refine ⟨_, base, ratios, baseRef, ratiosRef, ⟨hDlt.le, ?_, ?_⟩⟩
  · rw [h4]
    exact href
  · rw [h4]
    exact hact

/-- The families for n = 3 from the conclusion of `CompactObservationReplacementMoves` at the
tests of the rules, P2:L1508–1526, L1651–1684. -/
theorem families_replacement (hSH : ScalarHessianMatrix.Stmt)
    (r : ClockRules 2) (hsize : r.Sizes) (hloc : r.LocalTests) (hpred : r.Predictions)
    (P : PassConstants r.t.τ) (hpass : r.Passes P) {C ε : ℝ} (hC : 1 ≤ C) (hε : r.ε ≤ ε)
    (hE : ∀ (R : ℕ) [NeZero R] (τ b p : ℝ) (U : Config (Site R R) (2+1) → ℝ)
      (K : Matrix (Site R R) (Site R R) ℝ), 0 < τ → τ ≤ 1 →
      StepRegular τ r.csp b r.M r.M' p U K → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      (∀ x y, |K x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y)) →
      IsRegularEnergy τ C r.csp U)
    (htr : ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], MoveTruncation (R := R) (n := 2+1) r.t)
    (H : ∃ (B c₀ cnoise b₀ : ℝ) (k D N : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 0 < cnoise ∧ 1 ≤ b₀ ∧ 0 < k ∧ 0 < D ∧
      ∀ b : ℝ, b₀ ≤ b →
      ∀ ref : ObservationMoveInput 3,
        (∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → ref.Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
          (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ) →
        ref.g.remainder = 0 → ReferenceSymmetry r.t.τ ref.I.U →
      ∃ baseRef : ref.Rules, ∃ ratiosRef : ∀ j, (baseRef j).RatioFamily,
        ref.ReferenceRules r.φ r.t P.cτ P.cm b B c₀ 0 cnoise k D N false
          baseRef ratiosRef ∧
      ∀ (a : ObservationMoveInput 3) (Kbar : Matrix a.g.X a.g.X ℝ),
        (∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → a.Valid r.φ r.t P.cτ P.cm r.L r.s₀ P.k₀ D C r.csp
          (min r.c r.aPred) r.B r.csp r.η P.Cpass b θ) →
        IsQuadratic (min r.c r.aPred) r.B r.csp Kbar → SparseDefect ε r.csp a.I.K Kbar →
        (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) →
        a.g.fine ≤ ref.g.fine →
        IncrementMatch false r.t.τ C r.η r.s₀ a.I.U ref.I.U →
      ∃ base : a.Rules, ∃ ratios : ∀ j, (base j).RatioFamily,
        a.ActualRules ref r.φ r.t P.cτ P.cm b B c₀ 0 cnoise k D N false
          baseRef ratiosRef base ratios) :
    ∃ K : MoveConstants, K.Positive ∧ r.Families P K := by
  obtain ⟨bI, N₀, hbI, hinput⟩ :=
    exists_pairInput le_rfl hSH r hsize hloc hpred P hpass hC hE htr
  obtain ⟨Bm, c₀, cnoise, bm, k, D, N, hBm, hc₀, hcnoise, -, hk, -, H⟩ := H
  refine ⟨⟨Bm, c₀, 1, cnoise, k, N⟩, ⟨hBm, hc₀, one_pos, hcnoise, hk⟩, ?_⟩
  refine ⟨max (max bI bm) (Real.exp D), max (100 * (D+1)) N₀, 0,
    le_max_of_le_left (le_max_of_le_left hbI),
    lt_max_of_lt_left (by positivity), fun g g' hp b hb hg k' I I' κ hlev S₁ S₁' hcen => ?_⟩
  have hbI' : bI ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hbm' : bm ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hlog : (D : ℝ) ≤ Real.log b := by
    have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hb)
    rwa [Real.log_exp] at h
  rw [pow_zero, mul_one] at hg
  have hN : N₀ ≤ g.coarse := (le_max_right _ _).trans hg
  have hD : 100 * (D + 1) ≤ g.coarse := by
    exact_mod_cast (le_max_left (100 * ((D : ℝ)+1)) N₀).trans hg
  have hrange : (D : ℝ) ≤ Bm * (1 + Real.log b) + 1 := by
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have h := le_mul_of_one_le_left (by linarith : 0 ≤ 1 + Real.log b) hBm
    linarith
  obtain ⟨Kbar, hin⟩ := hinput g g' hp hN b hbI' k' I I' κ hlev S₁ S₁' hcen D hD
  obtain ⟨baseRef, ratiosRef, href, hact⟩ := H b hbm'
    (r.input P g' I' S₁') hin.reference hin.remainder hin.symmetry
  have hr0 : 0 ≤ r.ε := hsize.strip.2.2.2.le
  obtain ⟨base, ratios, hact⟩ := hact (r.input P g I S₁) Kbar hin.actual hin.quadratic
    (sparse_mono hr0 hε hin.sparse) hin.translation hin.fine hin.increment
  refine ⟨D, base, ratios, baseRef, ratiosRef, ⟨hrange, ?_, ?_⟩⟩
  · refine ⟨href.1, fun θ hθ hθ' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := href.2 θ hθ hθ'
    exact ⟨good_cpath h1, h2, h3⟩
  · refine ⟨hact.1, fun θ hθ hθ' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hact.2 θ hθ hθ'
    exact ⟨good_cpath h1, h2, h3⟩

end SigmaModel.ClockFamilies
