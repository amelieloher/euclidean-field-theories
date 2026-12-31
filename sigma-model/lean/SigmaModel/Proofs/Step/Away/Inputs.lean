module

public import SigmaModel.Proofs.Step.Away.KindEnvelope
public import SigmaModel.Proofs.Step.Away.SiteEnvelope
public import SigmaModel.Proofs.Exp.MatrixTerms.Proof
public import SigmaModel.Proofs.Exp.TailTerms.Proof
public import SigmaModel.Proofs.Exp.LocalTerms.OldLabels
public import SigmaModel.Proofs.Exp.LocalTerms.SingleLabels
public import SigmaModel.Proofs.Exp.SmoothTerms.Proof
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Count.RawTail.ScaleInput

/-! Uniformly combining the input estimates for the away logarithm (L2008–L2010). -/

public section

namespace SigmaModel.Away

open Classical ExpPolynomialTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] def PolyInput (t : ℝ) (m : ℕ) (K : ℝ) (r : ℕ) : Prop :=
  X.g.IsLawful ∧ (2000 : ℝ) ≤ X.g.side ∧
    ∀ j : Fin 2, X.KindBound r (.poly j) (majorant X j) ∧
      SiteLe X.T' X.M' t (fun l : G' × Finset G' => X.supp (.term (.poly j) l.1 l.2 0))
        (fun l => longBoost X (.term (.poly j) l.1 l.2 0) * majorant X j l.1 l.2)
        (K*X.big^m*X.eps^(2*((j : ℕ)+1)))

@[expose] def OldInput (t : ℝ) (m : ℕ) (K κ : ℝ) : Prop :=
  ∃ N : Finset G → Finset (EdgeOf G) → ℝ,
    (∀ P J, 0 ≤ N P J) ∧ (∀ P J q, ‖X.K P J q‖ ≤ N P J) ∧
    (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) ∧
    SiteLe X.T' X.M' t (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
      (fun α => N α.1 α.2) (K*X.big^m*κ)

@[expose] def SingleInput (m : ℕ) (K : ℝ) : Prop :=
  (∀ l : StepLabel G G', l.IsSingle →
    X.T'.Connected (X.supp l) ∧ (X.T'.load X.M' (X.supp l) : ℝ) ≤ K) ∧
  ∀ y (Y : Finset (StepLabel G G')), (∀ l ∈ Y, l.IsSingle ∧ y ∈ X.supp l) →
    (Y.card : ℝ) ≤ K*X.big^m

@[expose] def IntegralInput (m : ℕ) (K : ℝ) (r : ℕ) : Prop :=
  ∀ (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ),
    (∀ κ, X.KindBound r κ (w κ)) → (∀ κ o P, w κ o P ≤ 1) →
    (∀ P J, 0 ≤ N P J) → (∀ P J q, ‖X.K P J q‖ ≤ N P J) →
    (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) →
      X.selections.HasBounds X.T' X.u' r X.M' K X.big m (labelBound K X.p w N)

/-- All open and established inputs at the same regular-step thresholds. -/
structure Inputs (t : ℝ) (m : ℕ) (K : ℝ) (r : ℕ) (δ κ : ℝ) : Prop where
  kinds : X.HasKinds t 2 m K r δ
  poly : PolyInput X t m K r
  prec : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0
  locality : X.selections.IsLocal X.T' X.u'
  old : OldInput X t m K κ
  single : SingleInput X m K
  integral : IntegralInput X m K r

private theorem polyMono (n : ℕ) (t : ℝ) :
    IsMonotoneForDiskSteps n fun m K r _ _ X => PolyInput X t m K r := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm hK hKK h
  refine ⟨h.1,h.2.1,fun j => ⟨(h.2.2 j).1,?_⟩⟩
  have hcoef := mul_le_mul hKK (pow_le_pow_right₀ hN.big hm)
    (pow_nonneg (zero_le_one.trans hN.big) _) (zero_le_one.trans (hK.trans hKK))
  exact (h.2.2 j).2.mono le_rfl (fun _ => le_rfl)
    (fun p => mul_nonneg (zero_le_one.trans (kindBoost_ge_one X hN.strength
      (.poly j) p.1 p.2)) ((h.2.2 j).1.nonneg _ _))
    (mul_le_mul_of_nonneg_right hcoef (by unfold StepData.eps; positivity))

private theorem kindMono (n : ℕ) (t : ℝ) :
    IsMonotoneForDiskSteps n fun m K r δ _ X => X.HasKinds t 2 m K r δ := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm hK hKK h k
  exact (h k).mono (kindSize_mono hKK (zero_le_one.trans hK) (pow_le_pow_right₀ hN.big hm)
    (pow_nonneg (zero_le_one.trans hN.big) _) (by unfold StepData.eps; positivity) hR.small.1 k)

private theorem trivialMono (n : ℕ)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

private theorem precision_uniform (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ x y, X.range < X.T.dist x y → X.prec x y = 0 := by
  refine Uniformly.mono (by omega) (PrecisionAt.proof n Cl hn hCl) ?_
  intro m K X₀ _ _ H 𝕜 _ G G' _ _ X r δ κ hdata hR x y hxy
  subst X₀
  have hr := (H G G' X.T X.T' hR.coarse).range x y
  by_contra h
  exact (not_le_of_gt hxy) (hr h)

/-- The large-step estimates used here have already been assembled
from the proved scalar scales. -/
theorem largeStep : LargeStep.Stmt := LargeStep.proof_of CountRawTail.scaleInput

theorem inputs_uniform (hLocal : LocalTerms.Stmt) (hRes : ResidualTerms.Stmt)
    (hLoc : SelectionsLocal.Stmt) (hI : SelectionIntegral.Stmt)
    (n : ℕ) (Cl : StepClass) (t : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (ht : 0 ≤ t) :
    ForDiskSteps n Cl fun m K r δ κ X => Inputs X t m K r δ κ := by
  have hn₂ : 2 ≤ n := by omega
  have hk := (kinds_of hn hCl ht hLocal (MatrixTerms.proof_of largeStep)
    hRes (TailTerms.proof_of largeStep) (PolynomialTerms.proof_of largeStep)
    SmoothTerms.proof).atAccuracy 2
  have hp := boosted_poly_uniform largeStep n Cl t hn ht
  have hprec := precision_uniform n Cl hn hCl
  have hl := hLoc n Cl hn hCl
  have ho := OldLabels.proof_of largeStep n Cl t hn hCl ht
  have hsingle := SingleLabels.proof_of largeStep n Cl hn hCl
  have hi := hI n Cl hn hCl
  have mk := kindMono n t
  have mp := polyMono n t
  have mr := trivialMono n (fun X => ∀ x y, X.range < X.T.dist x y → X.prec x y = 0)
  have ml := trivialMono n (fun X => X.selections.IsLocal X.T' X.u')
  have mo := oldMono (n := n) (s := t)
  have ms := singleMono (n := n)
  have mi := integralMono (n := n)
  have h₁ := ForDiskSteps.and hn₂ hk hp mk mp
  have m₁ := mk.and mp
  have h₂ := ForDiskSteps.and hn₂ h₁ hprec m₁ mr
  have m₂ := m₁.and mr
  have h₃ := ForDiskSteps.and hn₂ h₂ hl m₂ ml
  have m₃ := m₂.and ml
  have h₄ := ForDiskSteps.and hn₂ h₃ ho m₃ mo
  have m₄ := m₃.and mo
  have h₅ := ForDiskSteps.and hn₂ h₄ hsingle m₄ ms
  have m₅ := m₄.and ms
  have h₆ := ForDiskSteps.and hn₂ h₅ hi m₅ mi
  refine Uniformly.mono hn₂ h₆ ?_
  intro m K X₀ _ _ H 𝕜 _ G G' _ _ X r δ κ hdata hR
  obtain ⟨⟨⟨⟨⟨⟨hk,hp⟩,hr⟩,hl⟩,ho⟩,hs⟩,hi⟩ := H 𝕜 G G' X r δ κ hdata hR
  exact ⟨hk,hp,hr,hl,ho,hs,hi⟩

end SigmaModel.Away
