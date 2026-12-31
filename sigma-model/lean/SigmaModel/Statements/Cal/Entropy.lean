module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Statements.Entropy.Windows
public import SigmaModel.Statements.Entropy.TotalVariation

/-!
# l.cal.entropy (P2:L4728–4816)
Integrated conditional variation, transfer of joint windows, and the
uniform form of the fixed-depth joint limit. Finite entropy is explicit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

universe u

/-- P2:L4728–4735,L4752–4793. Auxiliary data can retain previously visited
fields; the Markov condition is the joint-measure identity. -/
def Cal.EntropyDirection {s : Schedule} (dir : Option Bool) (tr : Transition s) : Prop :=
  match dir with
  | none => True
  | some true => tr.isForward
  | some false => ¬ tr.isForward

def Cal.EntropyPinskerFor (dir : Option Bool) : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ radius : ℕ, 1 ≤ radius →
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ tr : Transition s, EntropyDirection dir tr →
    depth tr.source ≤ k → depth tr.target ≤ k →
    ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true tr.target),
      tr.windowsValid true A diam mult →
    ∀ (Z : Type*) [MeasurableSpace Z] (aux : Run s true → Z), Measurable aux →
    let inp := fun z => (tr.input E z, aux z)
    let out := tr.result E
    let K := (tr.kernel E).comap Prod.fst measurable_fst
    E.P.map (fun z => (inp z,out z)) = (E.P.map inp) ⊗ₘ K →
    ∀ T : Measure (Run s true), IsProbabilityMeasure T → T ≪ E.P → klDiv T E.P ≠ ∞ →
    ∀ η : Kernel (Level s true tr.source × Z) (Level s true tr.target),
      IsMarkovKernel η →
      T.map (fun z => (inp z,out z)) = (T.map inp) ⊗ₘ η →
      let cost := fun a v =>
        Bg.tv ((η.map (restrictField (A a))) v) ((K.map (restrictField (A a))) v)
      (∀ a, Measurable (cost a)) ∧
      (∑ a : Fin m, ∫ v, (cost a v).toReal ∂T.map inp) / m ≤
        C * Real.exp (-c*radius) + Real.sqrt (Cs*(klDiv T E.P).toReal/m)

/-- Reverse restoration uses pinned conditional reveals and history entropy.
P2:L4756–4778. -/
def CalEntropyReverse.Stmt : Prop := EntropyPinskerFor.{u} (some false)

/-- Forward restoration uses one restricted selection per colour.
P2:L4780–4793. -/
def CalEntropyForward.Stmt : Prop := EntropyPinskerFor.{u} (some true)

/-- Both directions, with common constants, P2:L4728–4735. -/
def CalEntropyPinsker.Stmt : Prop := EntropyPinskerFor.{u} none

/-- P2:L4795–4801,L4815. The already visited window values are retained in
the input coupling. This quantitative joint form includes marginal TV
transfer when each retained type is Unit. -/
def CalEntropyTransfer.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ radius : ℕ, 1 ≤ radius →
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ tr : Transition s, depth tr.source ≤ k → depth tr.target ≤ k →
    ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true tr.target),
      tr.windowsValid true A diam mult →
    ∀ (Z : Type*) [MeasurableSpace Z] (aux : Run s true → Z), Measurable aux →
    let inp := fun z => (tr.input E z, aux z)
    let K := (tr.kernel E).comap Prod.fst measurable_fst
    E.P.map (fun z => (inp z,tr.result E z)) = (E.P.map inp) ⊗ₘ K →
    ∀ (Y : Fin m → Type*) [∀ a, MeasurableSpace (Y a)]
      (keep : ∀ a, Z → Y a), (∀ a, Measurable (keep a)) →
    ∀ T S : Measure (Run s true), IsProbabilityMeasure T → IsProbabilityMeasure S →
      T ≪ E.P → S ≪ E.P → klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ →
    let input := fun a z =>
      (keep a (aux z), restrictField (tr.inputWindow hs true (A a) (2*radius))
        (tr.input E z))
    let output := fun a z => (keep a (aux z), restrictField (A a) (tr.result E z))
    (∑ a : Fin m, (Bg.tv (T.map (output a)) (S.map (output a))).toReal) / m ≤
      (∑ a : Fin m, (Bg.tv (T.map (input a)) (S.map (input a))).toReal) / m +
        C * Real.exp (-c*radius) +
        Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m)

/-- At a noisy forward step an arbitrary coupling of local input windows
can substitute for TV, with its mean maximum chord cost.
P2:L4803–4813. -/
def CalEntropyChordTransfer.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ radius : ℕ, 1 ≤ radius →
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ i : Fin s.J, depth i.castSucc ≤ k →
    let tr := Transition.forward i
    ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true i.succ),
      tr.windowsValid true A diam mult →
    ∀ T S : Measure (Run s true), IsProbabilityMeasure T → IsProbabilityMeasure S →
      T ≪ E.P → S ≪ E.P → klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ →
    let B := fun a => tr.inputWindow hs true (A a) (2*radius)
    let input := fun a z => restrictField (B a) (z.v i.castSucc)
    let out := fun a z => restrictField (A a) (z.v i.succ)
    ∀ π : ∀ a : Fin m, Measure (Config (B a) s.n × Config (B a) s.n),
      (∀ a, IsProbabilityMeasure (π a) ∧
        (π a).map Prod.fst = T.map (input a) ∧ (π a).map Prod.snd = S.map (input a)) →
    (∑ a : Fin m, (Bg.tv (T.map (out a)) (S.map (out a))).toReal) / m ≤
      Cs * (∑ a : Fin m, ∫ z, ⨆ x : B a, ‖(z.1 x : Amb s.n)-(z.2 x : Amb s.n)‖
        ∂π a) / m + C*Real.exp (-c*radius) +
        Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m)

/-- Joint-window stability for T₀ and Uₖ, P2:L4744–4748,L4815.
The number of visited levels is fixed while the size and beta diverge. -/
def CalEntropyJoint.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k diam mult : ℕ,
    ∀ ε : ℝ, 0 < ε →
    ∃ (m₀ : ℕ) (β₀ δ : ℝ), 0 < m₀ ∧ H ≤ β₀ ∧ 0 < δ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    β₀ ≤ s.β → ∀ E : Reference D true, E.Valid r →
    ∀ i : Fin (s.J+1), depth i = k →
    ∀ m ≥ m₀, ∀ A : Fin m → JointWindows s true i, JointWindows.valid A diam mult →
    ∀ T : Measure (Run s true), IsProbabilityMeasure T → T ≪ E.P →
      klDiv T E.P ≤ ENNReal.ofReal (δ*m) →
    ∀ S : Measure (Run s true), (S = E.T0 T ∨ S = E.Uk i T) →
    (∑ a : Fin m, (Bg.tv (T.map ((A a).read E)) (S.map ((A a).read E))).toReal) / m ≤ ε

end
end SigmaModel

