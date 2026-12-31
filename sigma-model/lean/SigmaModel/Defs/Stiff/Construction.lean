module

public import SigmaModel.Defs.Stiff.Export
public import SigmaModel.Defs.Drift.Map

/-!
# t.grad.scales, proof P2:L2973–3032: the induction hypothesis and the two extensions

A prefix is a full `Chain` whose fields are constrained only up to the reached level k, so the
final chain is the prefix with k = J and the terminal stage replaced.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred
open scoped ENNReal Matrix ContDiff

namespace SigmaModel.Stiff

noncomputable section

/-- The constants fixed before H, together with the side L, the period factor a and the
reference trajectory of Paper 1 with the constants of its jet errors. -/
structure ClockRules (d : ℕ) extends ClockData where
  /-- The block side. -/
  L : ℕ
  /-- The factor of the period, R ≥ a rβ. P2:L2950. -/
  a : ℝ
  /-- Width h₁ of the jet errors. P2:L2983–2988. -/
  h₁ : ℝ
  /-- A sequence of formal series. It is meant to be the formal trajectory of Paper 1 (P2:L2982),
  but no condition of this structure says so: the choice is made in the proof of
  `CompactClockConstruction`. -/
  T : ℕ → DriftSeries d Lattice
  /-- The constants a₂, a₄, a₆ of the jet errors. P2:L3022–3028. -/
  e : ℕ → ℝ

/-- The schedule of the rules with buffer D₀. -/
def ClockRules.schedule {d : ℕ} (r : ClockRules d) (D₀ H β : ℝ) (R : ℕ) : Schedule :=
  ⟨d+1, r.L, H, β, D₀, R, r.t.mesh⟩

variable {d : ℕ} (r : ClockRules d) {D₀ H β : ℝ} {R : ℕ}
  {hs : (r.schedule D₀ H β R).Valid}

/-- The induction hypothesis of P2:L2978–3032 at the reached level k: histories, energies and
kernels through level k, and the three jet errors `e_m ≤ a_m t^((7-m)/2)` on the reference. -/
structure Chain.Reached (D : Chain (r.schedule D₀ H β R) hs) (k : ℕ) : Prop where
  start : D.b (-1) = β ∧ D.b 0 = β
  ratio : (∀ i : ℕ, i ≤ k → 0 < D.b i) ∧
    ∀ i : ℕ, i < k → 1/2 ≤ D.b (i+1) / D.b i ∧ D.b (i+1) / D.b i ≤ 2
  initial : ∀ ref,
    (letI := (r.schedule D₀ H β R).levelNeZero hs ref 0
     ∀ q ∈ chart r.t.τ, 0 < (D.laws ref).Zinitial q ∧
       (D.laws ref).U 0 q = initialEnergy β (D.laws ref).Zinitial q) ∧
    (letI : NeZero ((r.schedule D₀ H β R).sideAt ref
         ((0 : Fin ((r.schedule D₀ H β R).J+1)) : ℕ)) :=
       (r.schedule D₀ H β R).levelNeZero hs ref 0
     letI : NeZero ((r.schedule D₀ H β R).sideAt ref 0) :=
       (r.schedule D₀ H β R).levelNeZero hs ref 0
     letI : LinearOrder (InitialLabel ((r.schedule D₀ H β R).sideAt ref
         ((0 : Fin ((r.schedule D₀ H β R).J+1)) : ℕ))) := (D.initial ref).order
     letI : LinearOrder (InitialLabel ((r.schedule D₀ H β R).sideAt ref 0)) :=
       (D.initial ref).order
     let p := (D.initial ref).data
     Hist.RuleProperties p r.Cmove r.Pmove r.cDrop r.cPath ∧
       Hist.RuleSmooth p r.Cmove r.Pmove ∧
       StageInputs p r.Cmove r.Pmove r.α r.s₀ r.radius true ∧
       Hist.InitialStep p r.t ∧ p.b = β ∧
       (D.laws ref).Zinitial = fun q => p.Z ∅ (Hist.spinState q))
  steps : ∀ ref (i : Fin (r.schedule D₀ H β R).J), i.val < k →
    letI := (D.steps ref i).order
    let p := (D.steps ref i).data
    let g := (r.schedule D₀ H β R).grid hs ref i
    let I := D.incoming ref i
    Hist.RuleProperties p r.Cmove r.Pmove r.cDrop r.cPath ∧
    Hist.RuleSmooth p r.Cmove r.Pmove ∧
    StageInputs p r.Cmove r.Pmove r.α r.s₀ r.radius (decide (4 ≤ d+1)) ∧
    Hist.ObservationStep g p r.φ r.t I.U ((D.laws ref).centres i)
      (D.b (i.val+1) / D.b i.val) (D.allocation ref i) ∧
    (D.allocation ref i).Bounds ∧ p.b = D.b i.val ∧ (D.laws ref).Zstep i = p.Z ∅ ∧
    (∀ V ∈ chart r.t.τ,
      0 < g.regularFactor r.φ r.t (D.b i.val) I.U ((D.laws ref).centres i)
        ((D.laws ref).Zstep i) V ∧
      (D.laws ref).U i.succ V = g.nextEnergy r.φ r.t (D.b i.val) (D.b (i.val+1)) I.U
        ((D.laws ref).centres i) ((D.laws ref).Zstep i) V) ∧
    (∃ Sstar, CompactCentreEstimates g r.φ I (D.b i.val) r.t.τ r.t.kpen r.t.δ r.t.σ
      r.Cc r.ac r.Ader r.j Sstar ((D.laws ref).centres i)) ∧
    (ref = true → g.ReferenceCentres r.t.τ ((D.laws ref).centres i)) ∧
    ∀ Y Z : g.Y, |D.b (i.val+1) / D.b i.val * D.K ref i.succ Y Z -
      GridSchur g r.φ (D.K ref i.castSucc) Y Z| ≤
        r.CL / D.b i.val * Real.exp (-r.csp * siteDist Y Z)
  levels : ∀ i : Fin ((r.schedule D₀ H β R).J+1), i.val ≤ k →
    (∀ ref, letI := (r.schedule D₀ H β R).levelNeZero hs ref i
      StepRegular r.t.τ r.csp (D.b i.val) r.M r.M' r.p ((D.laws ref).U i) (D.K ref i) ∧
      IncrementMatch true r.t.τ 1 r.η r.s₀ ((D.laws ref).U i) ((D.laws ref).U i)) ∧
    (letI := (r.schedule D₀ H β R).levelNeZero hs false i
     letI := (r.schedule D₀ H β R).levelNeZero hs true i
     ReferenceSymmetry r.t.τ ((D.laws true).U i) ∧
     IncrementMatch false r.t.τ 1 r.η r.s₀ ((D.laws false).U i) ((D.laws true).U i)) ∧
    ReferenceBound r.F r.h r.CL (D.b i.val) (D.κ i) (r.κ₀ i.val) ∧
    D.K true i = planeFold ((r.schedule D₀ H β R).sideAt true i) (convKer (D.κ i)) ∧
    (letI := (r.schedule D₀ H β R).levelNeZero hs false i
     StripBound r.L r.α r.A r.E r.cK (D.K false i)
       (planeFold ((r.schedule D₀ H β R).sideAt false i) (convKer (D.κ i)))) ∧
    (0 < i.val → driftAffine (D.κ i) = 1)
  jets : ∀ i : Fin ((r.schedule D₀ H β R).J+1), i.val ≤ k →
    letI := (r.schedule D₀ H β R).levelNeZero hs true i
    let t := (D.b i.val)⁻¹
    let S := (((r.T i.val).eval t).fold (Periods.square
      ((r.schedule D₀ H β R).sideAt true i) ((r.schedule D₀ H β R).sideAt true i)))
    driftStripNorm (fun y => D.κ i y - ((r.T i.val).eval t).K 0 y) r.h ≤
      ENNReal.ofReal (r.e 2 * t^(5/2 : ℝ)) ∧
    driftTensorNorm (fun x y => siteDist x y) r.h₁
      ((poleJet (m := 4) (d := d) ((D.laws true).U i)) - S.F) ≤
        ENNReal.ofReal (r.e 4 * t^(3/2 : ℝ)) ∧
    driftTensorNorm (fun x y => siteDist x y) r.h₁
      ((poleJet (m := 6) (d := d) ((D.laws true).U i)) - S.G) ≤
        ENNReal.ofReal (r.e 6 * t^(1/2 : ℝ))
  /-- At level zero the affine coefficient is not one, so its error enters the next step without
  a small factor. It has the constant 1, which is chosen before the constants `e`. P2:L2993. -/
  first : driftStripNorm (D.κ 0 - laplaceForm) r.h ≤ ENNReal.ofReal ((D.b 0)^(-(5/2 : ℝ)))
  /-- The reference data have the symmetries of `Chain.Symmetries` at every stage reached. They
  cannot be recovered later from the energies, since they concern the rules and their marks.
  P2:L1864, L2993. -/
  symmetry :
    (letI := (r.schedule D₀ H β R).levelNeZero hs true
         (0 : Fin ((r.schedule D₀ H β R).J+1))
     letI : NeZero ((r.schedule D₀ H β R).sideAt true 0) :=
       (r.schedule D₀ H β R).levelNeZero hs true 0
     letI := (D.initial true).order
     let p := (D.initial true).data
     ∀ v : (r.schedule D₀ H β R).LevelSite true 0,
       ∃ S : Hist.StepSymmetry p, S.Valid p ∧ ∀ x, S.fine x = x + v) ∧
    ∀ i : Fin (r.schedule D₀ H β R).J, i.val < k →
      letI := (D.steps true i).order
      let p := (D.steps true i).data
      let g := (r.schedule D₀ H β R).grid hs true i
      ∀ v : g.Y, ∃ S : Hist.StepSymmetry p, S.Valid p ∧
        (∀ y, S.observation y = y + v) ∧
        (∀ x, S.fine x = x + (((r.L * v.1.val : ℕ) : ZMod g.fine),
          ((r.L * v.2.val : ℕ) : ZMod g.fine)))
  /-- The reference kernel of level zero is the plane Laplacian plus the shortest lift of the
  history correction. P2:L2993. -/
  lift : ∀ x y : Lattice, D.κ 0 (y - x) = convKer laplaceForm x y +
    shortestLift ((r.schedule D₀ H β R).sideAt true
        ((0 : Fin ((r.schedule D₀ H β R).J+1)) : ℕ))
      (fun u v => D.K true 0 u v -
        planeFold ((r.schedule D₀ H β R).sideAt true 0) (convKer laplaceForm) u v) x y

/-- P2:L2817, L2890–2901, L2993–3032. The initial construction and one step for fixed rules:
any admissible prefix extends by one level, also when the new strength is the first below H.
The buffer D₀ and the constant C' of the growth bound are given before H. -/
def ClockRules.Extends (Cinc ρ : ℝ) : Prop :=
  ∀ D₀ C' : ℝ, 0 ≤ D₀ → 0 < C' → ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, r.a * rBeta (d+1) β ≤ R →
    let s := r.schedule D₀ H β R
    ∃ hs : s.Valid,
      (∃ D : Chain s hs, D.Reached r 0) ∧
      ∀ k < s.J, ∀ D : Chain s hs, D.Reached r k →
        (∀ i ≤ k, H ≤ D.b (i : ℕ)) →
        (∀ i ≤ k, D.b (i : ℕ) ≤ C' * (H + (s.J-i : ℕ))) →
        ∃ D' : Chain s hs, D'.Reached r (k+1) ∧ (∀ i ≤ k, D'.b (i : ℕ) = D.b (i : ℕ)) ∧
          |D'.b (k+1 : ℕ) - D.b (k : ℕ) + stiffGamma (d+1) r.L +
            stiffGamma (d+1) r.L / (2 * Real.pi * D.b (k : ℕ))| ≤
              Cinc * (ρ^k + (D.b (k : ℕ))^(-(3/2 : ℝ)))

/-- P2:L1463–1469, L1864, L4573–4582, L5819–5834. Only the terminal stage is new in a chain
whose prefix reaches the last level: the terminal rules, their copies at all levels, the
matching of the two grids, and the facts on sides. The strengths are not changed. -/
def ClockRules.Finishes : Prop :=
  ∀ D₀ C' : ℝ, 0 ≤ D₀ → 0 < C' → ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, r.a * rBeta (d+1) β ≤ R →
    let s := r.schedule D₀ H β R
    ∀ (hs : s.Valid) (D : Chain s hs), D.Reached r s.J →
      (∀ i ≤ s.J, H ≤ D.b (i : ℕ)) → (∀ i ≤ s.J, D.b (i : ℕ) ≤ C' * (H + (s.J-i : ℕ))) →
      ∃ D' : Chain s hs, D'.b = D.b ∧ D'.Complete r.toClockData

end
end SigmaModel.Stiff
