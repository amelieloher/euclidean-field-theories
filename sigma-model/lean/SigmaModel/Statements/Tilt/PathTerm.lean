module

public import SigmaModel.Statements.Tilt.PathParts
public import SigmaModel.Statements.Tilt.Growth

/-!
# u.tilt.pathsum (P2:L5719–5733): the parts of `TiltPathTerm`
Hölder's inequality separates the endpoint with the margins, the gains of the two runs, and the
failures. The failures are bounded by `TiltFailRuns`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

open Classical in
/-- The endpoint and the margins of one path (P2:L5726–5730): each margin has a fractional
moment given everything before its step, and the endpoint has the moment of its mean. -/
def TiltMarginChain.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Cal.Reference D true), E.Valid r →
  ∀ (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ)
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)),
    (∀ l, IsReplayKernel r D l C P Cs (κ l)) →
  ∀ k lo hi : Fin (s.J+1), k ≤ lo → lo ≤ hi →
  ∀ (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T], T ≪ E.P →
  ∀ π : Measure (FieldPair s lo),
    Bg.IsCoupling ((E.Uk k T).map (Cal.Run.v lo)) (E.P.map (Cal.Run.v lo)) π →
  ∀ Q : Measure (DescentSample D), IsDescent D lo hi κ π Q →
  ∀ (m : ℕ) (γ : BlockPath s hs), IsPath D lo hi m γ → ∀ a : ℝ, 0 < a → a < 1 →
    (∫⁻ ω, (chordAt ω lo (γ.1 lo))^a * ∏ l ∈ stepsIn s lo hi,
      (if γ.2 l = ∅ then 1 else ((ω.2 l).2 (γ.2 l))^a) ∂Q) ≤
    (∫⁻ z, edist (z.1 (γ.1 lo)) (z.2 (γ.1 lo)) ∂π)^a * ∏ l ∈ stepsIn s lo hi,
      (if γ.2 l = ∅ then 1 else
        ENNReal.ofReal (Cs a * (1+Real.log (D.b l.val))^P * (γ.2 l).card))

/-- The gains along the ordinary steps of a family of translated paths (P2:L5434–5446,
L5720–5726). For the reference run this is `TiltGrowth`. For `U_k` it is `TiltGrowth` for `T₀T`,
and the joint windows compare `U_k`, `T` and `T₀T` on average over the anchors. -/
def TiltPathGain.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ q : ℝ, 1 ≤ q → ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ i > j, ∀ N₀ : ℕ, ∀ δ : ℝ, 0 < δ → ∀ k ≥ i,
      UniformTilts r H j fun s hs D E hj T o h =>
        ∀ (hk : k ≤ s.J) (hi : i ≤ s.J),
        let ik := Cal.levelAt s k hk
        let ii := Cal.levelAt s i hi
        let ij := Cal.levelAt s j hj
        let G := square o h
        ∀ I ⊆ stepsIn s ii ij, ∀ b : Fin (s.J+1) → Site 0 0,
          (∀ k, ii ≤ k → k ≤ ij → b k ∈ offsetBox N₀) →
        let y : s.LevelSite true (Fin.last s.J) → (k : Fin (s.J+1)) → s.LevelSite true k :=
          fun x k => placed s.L (s.J-k.val) x (b k);
          (∀ x ∈ G, ∀ l ∈ I, (s.grid hs true l).index (y x l.castSucc) = y x l.succ) →
          let B := K^(1+(stepsIn s ii ij).card-I.card) * (D.b ii.val/D.b ij.val)^(5/4*q)
          (∀ x ∈ G, (∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I (y x) z)^q ∂E.P) ≤
            ENNReal.ofReal B) ∧
          (∑ x : G, ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I (y x.val) z)^q
            ∂(E.Uk ik T)) / (G.card : ℝ≥0∞) ≤ ENNReal.ofReal (B + δ)

/-- A coupling of finitely valued functions of two samples extends to a coupling of the samples.
With it `TiltFailRuns`, which speaks of the records at all steps, is applied to a descent, which
has only the records between two levels. -/
def TiltFiniteGlue.Stmt : Prop :=
  ∀ (Ω Ω' F F' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace F]
    [MeasurableSpace F'] [Finite F] [Finite F'] [MeasurableSingletonClass F]
    [MeasurableSingletonClass F'] (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : Ω → F) (f' : Ω' → F'), Measurable f → Measurable f' →
  ∀ ρ : Measure (F × F'), Bg.IsCoupling (μ.map f) (ν.map f') ρ →
  ∃ π : Measure (Ω × Ω'), Bg.IsCoupling μ ν π ∧ π.map (Prod.map f f') = ρ

end SigmaModel
