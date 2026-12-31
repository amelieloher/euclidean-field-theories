module

public import SigmaModel.Defs.Hist.Match
public import SigmaModel.Statements.Prob.Calculus

/-!
# u.hist.insertjets, u.hist.localjets (P2:L2213–2276)

Derivatives keep distinct occurrence labels. Distinguished zero local factors
can be inserted on their closed supports. Their derivatives are integrated
against the original mark laws, with no division by a local factor.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Hist

open Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

def subsetJet (f : State X Y n → ℝ) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (A : Finset (Fin m)) : ℝ :=
  jointJet f r (I ∘ A.orderEmbOfFin rfl) (v ∘ A.orderEmbOfFin rfl)

def StepData.normalizedJet (E : Set d.Word) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (A : Finset (Fin m)) : ℝ :=
  subsetJet (d.Z E) r I v A / d.Z E r

def StepData.logJet (E : Set d.Word) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) : ℝ :=
  jointJet (fun r => Real.log (d.Z E r)) r I v

def jetSites (I : Fin m → X ⊕ Y) (A : Finset (Fin m)) : Finset (Site R R) :=
  A.image (d.blockOf ∘ I)

def insertMany {S : Finset (Finset (Fin m))} (g : S → d.Word) (γ : d.Collection) :
    d.Collection :=
  S.attach.toList.foldl (fun η j => Collection.insert η (g j)) γ

def insertionAllowed {S : Finset (Finset (Fin m))} (g : S → d.Word)
    (E permitted : Set d.Word) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (γ : d.Collection) : Prop :=
  (∀ j, (g j).IsHistory d.cap ∧ g j ∉ E ∧ g j ∈ permitted ∧
    r ∈ d.closedSupport (g j) ∧ jetSites d I j.val ⊆ (g j).sites ∧
    ∀ h ∈ memberList γ, (g j).compatible h) ∧
  ∀ j k : S, j ≠ k → (g j).compatible (g k)

def insertionTerm (E permitted : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection)
    {A : Finset (Fin m)} (P : Finpartition (Finset.univ \ A)) : ℝ := by
  classical
  exact ∫ g : P.parts → d.Word,
    if insertionAllowed d g E permitted r I γ then
      let η := insertMany d g γ
      Real.exp (d.exponent r η - d.exponent r γ) *
        (∑ Q : Finpartition A, ∏ K ∈ Q.parts,
          subsetJet (fun r' => d.exponent r' η) r I v K) *
        ∏ j : P.parts, subsetJet (d.localWeight (g j)) r I v j.val
    else 0
    ∂Measure.pi (fun _ => historyReference (rules := d.rules) (budget := d.budget) d.cap)

/-- The test is zero at collections of weight zero: there the undone states can leave
the chart, where the energy is arbitrary. The paper only integrates against the history
law (P2:L2213–2241). -/
def insertionTest (E permitted : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection) : ℝ := by
  classical
  exact if d.active E r γ then
    ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∑ P : Finpartition (Finset.univ \ A), insertionTerm d E permitted r I v γ P
  else 0

def shortHistory (M : ℝ) (s : ℕ) : Set d.Word :=
  {g | 8 * M * g.1.count ≤ s}

def shortCollection (E : Set d.Word) (r : State X Y n) (M : ℝ) (s : ℕ)
    (I : Fin m → X ⊕ Y) (γ : d.Collection) : d.Collection := by
  classical
  exact fun j => match γ j with
    | Sum.inl _ => Sum.inl ()
    | Sum.inr g => if g ∉ E ∧ g ∈ shortHistory d M s ∧ 0 < d.localWeight g r ∧
      (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty
      then Sum.inr g else Sum.inl ()

def shortInsertionTest (E : Set d.Word) (r : State X Y n) (M : ℝ) (s : ℕ)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection) : ℝ :=
  insertionTest d E (shortHistory d M s) r I v (shortCollection d E r M s I γ)

end
end SigmaModel.Hist


