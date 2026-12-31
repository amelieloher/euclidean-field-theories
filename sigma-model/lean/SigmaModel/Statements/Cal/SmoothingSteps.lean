module

public import SigmaModel.Statements.Cal.Smoothing
public import SigmaModel.Statements.Cal.Assembly

/-!
# u.cal.cancel-local in three pieces, P2:L4889–4928
Existence and regularity of the recursion, the localisation error, and the derivative bound
of the first step. The last two hold for every family with the recursion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Cal

/-- The localized tests exist, with the regularity which the contraction uses.
P2:L4889–4928. -/
def CalCancelRecursion.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∀ χ : PassProfile 1 2, ∀ Dlag : ℝ, 0 < Dlag →
    ∃ Dmin : ℝ, 0 < Dmin ∧ ∀ Dpatch ≥ Dmin,
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let m := ⌈Dpatch*logScale b⌉₊
    let ε := b^(-(1/4 : ℝ))
    b₀ ≤ b → i₁.val-i₀.val ≤ ⌈Dlag*logScale b+logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    ∃ S : SmoothTests s l,
      S.Geometry i₀ i₁ m ∧ S.Recursive D r χ mode child i₀ i₁ m ε F ∧
      S.Regular hs mode i₀ i₁ m ε B

/-- The localized tests are close to the true ones on good patches. P2:L4908–4928. -/
def CalCancelLocalisation.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∀ χ : PassProfile 1 2, ∀ M Dlag : ℝ, 0 < M → 0 < Dlag →
    ∃ Dmin : ℝ, 0 < Dmin ∧ ∀ Dpatch ≥ Dmin,
    ∃ C₁ b₀ : ℝ, 0 < C₁ ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let m := ⌈Dpatch*logScale b⌉₊
    let ε := b^(-(1/4 : ℝ))
    b₀ ≤ b → i₁.val-i₀.val ≤ ⌈Dlag*logScale b+logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    ∀ S : SmoothTests s l,
      S.Geometry i₀ i₁ m → S.Recursive D r χ mode child i₀ i₁ m ε F →
      S.Regular hs mode i₀ i₁ m ε B →
    ∀ i, i₀ < i → i ≤ i₁ → ∀ x V, V ∈ levelSupport D r.t true i →
      cancelGood i x m ε V →
      ‖S.f i x V-F i x V‖ ≤ C₁*(i.val-i₀.val : ℕ)*b^(-M)

/-- The derivative of the first localized test. The exponent is fixed before the lag and the
patch radius. P2:L4915–4928. -/
def CalCancelFirstDerivative.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∀ χ : PassProfile 1 2, ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ Dpatch Dlag : ℝ, 0 < Dpatch → 0 < Dlag →
    ∃ C₁ b₀ : ℝ, 0 < C₁ ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let m := ⌈Dpatch*logScale b⌉₊
    let ε := b^(-(1/4 : ℝ))
    b₀ ≤ b → i₁.val-i₀.val ≤ ⌈Dlag*logScale b+logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    ∀ S : SmoothTests s l,
      S.Geometry i₀ i₁ m → S.Recursive D r χ mode child i₀ i₁ m ε F →
      S.Regular hs mode i₀ i₁ m ε B →
    ∀ i : Fin s.J, i.castSucc = i₀ → ∀ x,
      S.derivativeLe hs i.succ x m ε (C₁*b^a₀)

theorem Cal.SmoothTests.derivativeLe_mono {s : Schedule} {hs : s.Valid} {l : ℕ}
    {S : SmoothTests s l} {i : Fin (s.J+1)} {x : s.LevelSite true i} {m : ℕ} {ε a a' : ℝ}
    (h : S.derivativeLe hs i x m ε a) (ha : a ≤ a') : S.derivativeLe hs i x m ε a' :=
  fun V hV w hw => (h V hV w hw).trans ha

theorem calCancelSmoothing_of (rec : CalCancelRecursion.Stmt)
    (loc : CalCancelLocalisation.Stmt) (der : CalCancelFirstDerivative.Stmt) :
    CalCancelSmoothing.Stmt := by
  unfold CalCancelRecursion.Stmt at rec
  unfold CalCancelLocalisation.Stmt at loc
  unfold CalCancelFirstDerivative.Stmt at der
  unfold CalCancelSmoothing.Stmt
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and rec (Cal.forLargeRules_and loc der))
  intro r _ ⟨⟨Hr, hHr, rec⟩, ⟨Hl, _, loc⟩, ⟨Hd, _, der⟩⟩
  refine ⟨max Hr (max Hl Hd), hHr.trans (le_max_left _ _), ?_⟩
  intro l B C c P hB hC hc χ
  obtain ⟨a₀, ha₀, der⟩ := der l B C c P hB hC hc χ
  refine ⟨a₀, ha₀, fun M Dlag hM hDl => ?_⟩
  obtain ⟨Dr, hDr, rec⟩ := rec l B C c P hB hC hc χ Dlag hDl
  obtain ⟨Dl, _, loc⟩ := loc l B C c P hB hC hc χ M Dlag hM hDl
  have hD : 0 < max Dr Dl := hDr.trans_le (le_max_left _ _)
  obtain ⟨br, hbr, rec⟩ := rec (max Dr Dl) (le_max_left _ _)
  obtain ⟨Cl, bl, hCl, _, loc⟩ := loc (max Dr Dl) (le_max_right _ _)
  obtain ⟨Cd, bd, _, _, der⟩ := der (max Dr Dl) Dlag hD hDl
  refine ⟨max Dr Dl, max Cl Cd, max br (max bl bd), hD, hCl.trans_le (le_max_left _ _),
    hbr.trans (le_max_left _ _), ?_⟩
  intro s hs D hH E hE i₀ i₁ hi b m ε hb hlag mode child F hF hT
  have h1 : br ≤ b := (le_max_left _ _).trans hb
  have h2 : bl ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have h3 : bd ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨S, hg, hR, hreg⟩ := rec s hs D ((le_max_left _ _).trans hH) E hE i₀ i₁ hi h1 hlag
    mode child F hF hT
  refine ⟨S, hg, hR, hreg, ?_, ?_⟩
  · intro i hi0 x
    refine Cal.SmoothTests.derivativeLe_mono
      (der s hs D ((le_max_right _ _).trans ((le_max_right _ _).trans hH)) E hE i₀ i₁ hi h3
        hlag mode child F hF hT S hg hR hreg i hi0 x) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb0 _)
  · intro i hi0 hi1 x V hV hgood
    refine (loc s hs D ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) E hE i₀ i₁ hi h2
      hlag mode child F hF hT S hg hR hreg i hi0 hi1 x V hV hgood).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hb0 _)

end SigmaModel
