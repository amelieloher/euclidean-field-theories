module

public import SigmaModel.Defs.Grad.Weights
public import Mathlib.Analysis.Matrix.PosDef
public import SigmaModel.Defs.Stiff.Comparison

/-!
# u.grad.weightsRef, u.grad.weightsStrip, l.grad.weights
P2:L3216–3298. Plane weights fold exactly; the covariance terms in sigma
are computed on each actual torus, including unequal translates.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

noncomputable section

/-- Plane data already supplied by Sections 4–6; every finite readout is
the fold of the actual inverse. -/
def GradPlaneInput (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (A C : Lattice → Lattice → ℝ) (a B : ℝ) : Prop :=
  g.Legal ∧ PlanePeriodic g A ∧ PlanePeriodic g C ∧
  K = planeFold g.fine A ∧ g.IsLiftInverse φ A C ∧
  (∀ x y, |C x y| ≤ B*(g.L : ℝ)^2*Real.exp (-a*stepNorm (x-y)/g.L)) ∧
  PlanePredictionBound g φ C a B ∧ (∀ x, HasSum (g.liftP φ C x) 1) ∧
  planeFold g.fine C = g.C φ K ∧ (g.C φ K).PosDef ∧
  foldKernel (Periods.square g.fine g.fine).lift
    (Periods.square g.coarse g.coarse).proj (g.liftP φ C) = g.P φ K

def gradCutWeight (R : ℕ) (x : Lattice) : ℝ :=
  (1+(cutDistance ((Periods.square R R).proj x) : ℝ)) ^ (-(1/2 : ℝ))

/-- P2:L3230–3247. Reference weights and trace stability using the supplied
compact reference lift and the Paper 1 free tower. -/
def GradReferenceWeights.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ, IsBump φ → ∀ F : FormClass, ∀ a B h : ℝ, 0 < a → 0 < B → 0 < h →
    ∃ aW Cstar : ℝ, 0 < aW ∧ 0 < Cstar ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ B₀ : ℝ, 1 ≤ B₀ →
    ∃ CL H₀ : ℝ, 0 < CL ∧ 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid), s.n = n → s.L = L → H₀ ≤ s.H →
    ∀ b : ℤ → ℝ, (∀ i ≤ s.J, s.H ≤ b (i : ℕ)) →
      (∀ i j : ℕ, j ≤ i → i ≤ s.J → b (i : ℕ) ≤ B₀ * b (j : ℕ)) →
    ∀ (I : IncomingTower s hs true) (κ κ₀ : ℕ → Lattice → ℝ)
      (C C₀ : ℕ → Lattice → Lattice → ℝ),
      IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ → κ₀ 0 = laplaceForm →
      (∀ i, IsForm F (κ₀ i)) →
      (∀ i : Fin s.J,
        let g := s.grid hs true i
        GradPlaneInput g φ (I i).K (convKer (κ i)) (C i) a B ∧
        ReferenceBound F h B₀ (b i.val) (κ i) (κ₀ i) ∧
        (∀ x Y z, g.liftP φ (C i) (x+L • z) (Y+z) = g.liftP φ (C i) x Y)) →
      let W := referenceWeights s hs φ I
      let Wplane := referencePlaneWeights s hs φ (fun i => C i.val)
      (∀ i : Fin (s.J+1),
        planeFold (s.sideAt true i) (Wplane i) = W i ∧
        (∀ x y z, Wplane i (x+z) (y+z) = Wplane i x y) ∧
        (∀ x y, Wplane i x y = Wplane i y x) ∧
        ∀ x, HasSum (Wplane i x) 1 ∧
          Summable (fun y => Real.exp (aW*stepNorm (x-y))*|Wplane i x y|) ∧
          (∑' y, Real.exp (aW*stepNorm (x-y))*|Wplane i x y|) ≤ Cstar) ∧
      (∀ i : Fin (s.J+1), letI := s.levelNeZero hs true i
        (W i).PosSemidef ∧
        ∀ x, rowMass (W i) x = 1 ∧
          ∑ y, Real.exp (aW*siteDist x y)*|W i x y| ≤ Cstar) ∧
      ∀ i : Fin s.J,
        let c := referenceTrace s hs φ I i
        let R := s.sideAt true 0
        letI : NeZero R := s.levelNeZero hs true 0
        let c₀ := (∑ x : Site R R, torusPredVar (fun _ => ordinaryGrid φ L) C₀
          0 i.val (Periods.square R R) x) / (R : ℝ)^2
        0 ≤ c ∧ c ≤ CL ∧ |c-c₀| ≤ CL/b i.val ∧ 1/2 ≤ lambda s.n (b i.val) c

/-- P2:L3249–3297. One induction step on the plane. The hypotheses are the
aligned column comparison and the precision strip estimate from p.grad.grids. The reference
kernel is absolutely summable (P2:L2329): the resolvent identity of P2:L3288 needs it.
The finite sigma uses exact folding, not the plane diagonal. -/
def GradWeightStripStep.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a B A D α rate aW BW Bp : ℝ,
    0 < a → 0 < B → 0 < A → 0 < D → 0 < α → 0 < rate →
    0 < aW → 0 < BW → 0 < Bp →
    ∃ s : ℝ, 0 < s ∧ s < aW ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ Ctrace : ℝ, 0 < Ctrace →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g gb : Grid) (φ : ℝ → ℝ), IsBump φ → g.L = L → gb.L = L →
      gb.remainder = 0 → g.fine ≤ gb.fine →
    ∀ K Kb C Cb W Wb : Lattice → Lattice → ℝ,
      GradPlaneInput g φ (planeFold g.fine K) K C a B →
      GradPlaneInput gb φ (planeFold gb.fine Kb) Kb Cb a B →
      (∀ x y z, Kb (x+z) (y+z) = Kb x y) → Summable (fun z => |Kb 0 z|) →
      (∀ x Y z, gb.liftP φ Cb (x+L • z) (Y+z) = gb.liftP φ Cb x Y) →
      (∀ x y, |K x y-Kb x y| ≤ A/(L : ℝ) *
        (Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x)/L) +
          D*Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x))) *
          Real.exp (-rate*stepNorm (x-y))) →
      Stiff.PredictionComparison g gb φ C Cb α a Bp →
      PlanePeriodic g W → (∀ x y z, Wb (x+z) (y+z) = Wb x y) →
      (∀ x y, W x y = W y x ∧ Wb x y = Wb y x) →
      (∀ x, HasSum (Wb x) 1) →
      (∀ x, Summable (fun y => Real.exp (aW*stepNorm (x-y))*|Wb x y|) ∧
        (∑' y, Real.exp (aW*stepNorm (x-y))*|Wb x y|) ≤ BW) →
      (∀ x y, |W x y-Wb x y| ≤ (L : ℝ)^(-(1/4 : ℝ))*
        gradCutWeight g.fine x * Real.exp (-s*stepNorm (x-y))) →
    ∀ b ≥ b₀,
      let cf := traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb)
      0 ≤ cf → cf ≤ Ctrace → 1/2 ≤ lambda n b cf →
      let W₀ := planeWeightPush L (g.liftP φ C) W
      let Wb' := planeWeightPush L (gb.liftP φ Cb) Wb
      let D' := correctedWeight g n b cf (g.P φ (planeFold g.fine K))
        (planeFold g.fine W) (planeFold g.fine C) -
        pushWeight L (g.P φ (planeFold g.fine K)) (planeFold g.fine W)
      let W' := fun Y Z => W₀ Y Z + if Y = Z then
        D' ((Periods.square g.coarse g.coarse).proj Y)
          ((Periods.square g.coarse g.coarse).proj Y) else 0
      (∀ Y Z, |W' Y Z-Wb' Y Z| ≤ (L : ℝ)^(-(1/4 : ℝ)) *
        gradCutWeight g.coarse Y * Real.exp (-s*stepNorm (Y-Z))) ∧
      planeFold g.coarse W' = correctedWeight g n b cf (g.P φ (planeFold g.fine K))
        (planeFold g.fine W) (planeFold g.fine C) ∧
      planeFold gb.coarse Wb' =
        pushWeight L (gb.P φ (planeFold gb.fine Kb)) (planeFold gb.fine Wb)

/-- P2:L3219–3220, L3297. Folding the strip induction gives the finite
absolute row and mass bounds. -/
def GradWeightFoldBounds.Stmt : Prop :=
  ∀ s B : ℝ, 0 < s → 0 < B → ∃ aW Cstar : ℝ, 0 < aW ∧ 0 < Cstar ∧
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (R : ℕ) (hR : 3 ≤ R), ∀ W Wb : Lattice → Lattice → ℝ,
      (∀ x, HasSum (Wb x) 1 ∧
        Summable (fun y => Real.exp (s*stepNorm (x-y))*|Wb x y|) ∧
        (∑' y, Real.exp (s*stepNorm (x-y))*|Wb x y|) ≤ B) →
      (∀ x y, |W x y-Wb x y| ≤ (L : ℝ)^(-(1/4 : ℝ)) *
        gradCutWeight R x * Real.exp (-s*stepNorm (x-y))) →
      letI : NeZero R := ⟨by omega⟩
      ∀ x, (∑ y, Real.exp (aW*siteDist x y)*|planeFold R W x y|) ≤ Cstar ∧
        3/4 ≤ rowMass (planeFold R W) x ∧ rowMass (planeFold R W) x ≤ 5/4

/-- P2:L3251,L3297. The strip induction is over every reached level, with
the diagonal addition repeated with its own period. Its hypotheses are the
reference bounds and the lifted grid comparison of p.grad.grids. -/
def GradIrregularWeights.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ, IsBump φ →
    ∀ a B A D α rate aW BW Bp : ℝ,
      0 < a → 0 < B → 0 < A → 0 < D → 0 < α → 0 < rate →
      0 < aW → 0 < BW → 0 < Bp →
    ∃ a' Cstar : ℝ, 0 < a' ∧ 0 < Cstar ∧
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ Ctrace : ℝ, 0 < Ctrace →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid), s.n = n → s.L = L → H₀ ≤ s.H →
    ∀ b : ℤ → ℝ, (∀ i ≤ s.J, s.H ≤ b (i : ℕ)) →
    ∀ (I : IncomingTower s hs false) (Ib : IncomingTower s hs true)
      (κ : Fin (s.J+1) → Lattice → ℝ) (C Cb : Fin s.J → Lattice → Lattice → ℝ),
      (∀ i : Fin s.J,
        let g := s.grid hs false i
        let gb := s.grid hs true i
        g.fine ≤ gb.fine ∧ gb.remainder = 0 ∧
        GradPlaneInput g φ (I i).K (liftedK g.fine (κ i.castSucc) (I i).K) (C i) a B ∧
        GradPlaneInput gb φ (Ib i).K (convKer (κ i.castSucc)) (Cb i) a B ∧
        (∀ x Y z, gb.liftP φ (Cb i) (x+L • z) (Y+z) = gb.liftP φ (Cb i) x Y) ∧
        Summable (fun z => |κ i.castSucc z|) ∧
        StripBound L α A D rate (I i).K (planeFold g.fine (convKer (κ i.castSucc))) ∧
        Stiff.PredictionComparison g gb φ (C i) (Cb i) α a Bp ∧
        0 ≤ referenceTrace s hs φ Ib i ∧
        referenceTrace s hs φ Ib i ≤ Ctrace ∧
        1/2 ≤ lambda n (b i.val) (referenceTrace s hs φ Ib i)) →
      let Wbar := referencePlaneWeights s hs φ Cb
      (∀ i : Fin (s.J+1),
        planeFold (s.sideAt true i) (Wbar i) = referenceWeights s hs φ Ib i ∧
        (∀ x y z, Wbar i (x+z) (y+z) = Wbar i x y) ∧
        (∀ x y, Wbar i x y = Wbar i y x) ∧
        ∀ x, HasSum (Wbar i x) 1 ∧
          Summable (fun y => Real.exp (aW*stepNorm (x-y))*|Wbar i x y|) ∧
          (∑' y, Real.exp (aW*stepNorm (x-y))*|Wbar i x y|) ≤ BW) →
      let W := irregularWeights s hs φ b I Ib
      let Wplane := irregularPlaneWeights s hs φ b I Ib C
      ∀ i : Fin (s.J+1), letI := s.levelNeZero hs false i
        planeFold (s.sideAt false i) (Wplane i) = W i ∧
        (W i).transpose = W i ∧
        (∀ x y, |Wplane i x y-Wbar i x y| ≤ (L : ℝ)^(-(1/4 : ℝ))*
          gradCutWeight (s.sideAt false i) x*Real.exp (-a'*stepNorm (x-y))) ∧
        ∀ x, ∑ y, Real.exp (a'*siteDist x y)*|W i x y| ≤ Cstar ∧
          3/4 ≤ rowMass (W i) x ∧ rowMass (W i) x ≤ 5/4

/-- P2:L3274–3275. Translation by coarse blocks makes the reference
sigma constant. In the full sum the diagonal terms cancel by symmetry.
This supplies the mass inequality for the reference rule with no addition. -/
def GradReferenceSigma.Stmt : Prop :=
  ∀ (g : Grid), g.Legal → g.remainder = 0 →
    ∀ W C : Matrix g.X g.X ℝ, W.transpose = W → C.transpose = C →
      (∀ x, rowMass W x = 1) →
      (∀ (z : g.Y) x y,
        let shift : g.X := ((g.L*z.1.val : ZMod g.fine),(g.L*z.2.val : ZMod g.fine))
        W (x+shift) (y+shift) = W x y ∧ C (x+shift) (y+shift) = C x y) →
      ∀ Y, sigma g W C Y = -traceMean W C

end
end SigmaModel


