module

public import SigmaModel.Statements.Stiff.ClockSteps
public import SigmaModel.Statements.Stiff.Regular
public import SigmaModel.Statements.Drift.MapRegularity

/-!
# u.clk.initial, u.clk.finite-map-regularity, u.clk.reference-ratio
P2:L2993–3014, L3016–3032. Paper 1 L2341–2348 and L2350–2362.
Actual finite tensor variations are lifted with a fixed anchor and all
shortest ties shared independently. Only the differences are lifted.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix ContDiff

namespace SigmaModel

noncomputable section

/-- The literal finite-to-plane lift of higher derivatives. The first slot
is the anchor, including when labels coincide or the period is even. -/
def shortestTensorLift {d m R : ℕ} (T : DriftTensor d (Site R R) (m+1)) :
    DriftTensor d Lattice (m+1) :=
  fun I w => let P := Periods.square R R
    if ∀ j : Fin m, stepNorm (I j.succ-I 0) =
      siteDist 0 (P.proj (I j.succ-I 0)) then
      T (fun j => P.proj (I j)) w /
        ∏ j : Fin m, (shortestCount R (P.proj (I j.succ-I 0)) : ℝ)
    else 0

def FiniteTensorLift.Stmt : Prop :=
  ∀ d m R : ℕ, 3 ≤ R → ∀ h : ℝ, 0 < h →
  ∀ T : DriftTensor d (Site R R) (m+1),
    (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => Amb d) ℝ,
      ∀ w, T I w = A w) →
    (∀ x I w, T (fun j => x+I j) w = T I w) →
    driftTensorNorm (fun x y => siteDist x y) h T < (∞ : ℝ≥0∞) →
    let U := shortestTensorLift T
    driftFoldTensor (Periods.square R R) U = T ∧
    IsDriftTensor (h/4) U ∧
    driftTensorNorm (fun x y => euclNorm (x-y)) (h/4) U ≤
      driftTensorNorm (fun x y => siteDist x y) h T

/-- L2341–2348, P2:L2985–2991: the finite correction Lipschitz estimate
when the higher tensors are arbitrary actual periodic derivatives.
The scalar inputs still have the common plane neighbourhood. -/
def CompactFiniteMapRegularity.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ d : ℕ, 2 ≤ d →
  ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate/4 ∧
  ∀ h h₁ : ℝ, 0 < h → h ≤ h₀ → 0 < h₁ → h₁ ≤ h₀ →
  ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ L ≥ L₀, ∀ [NeZero L], ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
  ∀ (κ κ' : Lattice → ℝ), IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
  ∀ s : ℕ, ∀ [NeZero s], 3 ≤ s →
  let P := Periods.square (L*s) (L*s)
  let P' := Periods.square s s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
  ∀ (A A' : DriftTensors d (Site (L*s) (L*s))),
    A.K = planeFold (L*s) (convKer κ) → A'.K = planeFold (L*s) (convKer κ') →
    (∀ U ∈ ({A,A'} : Set (DriftTensors d (Site (L*s) (L*s)))),
      ∀ m, m = 4 ∨ m = 6 →
      driftTensorNorm P.dist h₁ (U.entry m) ≤ ENNReal.ofReal B ∧
      (∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, U.entry m I w = T w) ∧
      ∀ x I w, U.entry m (fun j => x+I j) w = U.entry m I w) →
    ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
      let δ := ∑ j ∈ ({2,4,6} : Finset ℕ),
        driftTensorNorm P.dist (min h h₁/2) (A.entry j-A'.entry j)
      DriftCorrectionLineBound P'.dist c C δ (fun u p =>
        let D := driftFiniteCorrections Q (A.mix A' u) m
        if p = 0 then D.1 else D.2)

/-- History bounds for the initial step, including the absolute increments
on possibly different components of the chart. P2:L2817,L2895,L2993. -/
def InitialHistoryBound {R n : ℕ} [NeZero R] (τ b C c v : ℝ)
    (Z : Config (Site R R) n → ℝ) : Prop :=
  (∀ q ∈ chart τ, 0 < Z q) ∧
  ContDiffOn ℝ ∞ (normalizedExtension Z) (ambientChart (chart τ)) ∧
  (∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, Z (rotConfig a q) = Z q) ∧
  (∀ m, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → Site R R) (w : Fin m → Amb n),
    (∀ j, ‖w j‖ ≤ 1) → ∀ q ∈ chart τ,
    |jet (fun q => Real.log (Z q)) q I w| ≤ C*Real.exp (-c*b-v*diameter I) ∧
    ∀ q' ∈ chart τ, ∀ j l, (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
      |jet (fun q => Real.log (Z q)) q I w -
        jet (fun q => Real.log (Z q)) q' I w| ≤ C*Real.exp (-c*b-v*l))

def CompactInitialGrid.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ F : FormClass, IsForm F laplaceForm →
  ∀ v h cK csp η α : ℝ, 0 < v → 0 < h → h < v/4 →
    0 < cK → cK < h/4 → 0 < csp → 8*csp < cK →
    0 < η → η < v/4 → 0 < α → α < min (cK/8) (η/100) →
  ∀ A E : ℝ, 0 < A → 0 < E → ∀ L : ℕ, 2 ≤ L →
  ∀ τ C c M' p CL : ℝ, 0 < τ → 0 < C → 0 < c → 0 < M' → 0 < p → 0 < CL →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ s₀ : ℕ, 1 ≤ s₀ →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ b ≥ b₀, ∀ R R' : ℕ, ∀ [NeZero R] [NeZero R'], 3 ≤ R → 4*R ≤ R' →
    ∀ Za : Config (Site R R) (d+1) → ℝ, ∀ Zr : Config (Site R' R') (d+1) → ℝ,
      InitialHistoryBound τ b C c v Za → InitialHistoryBound τ b C c v Zr →
      ReferenceSymmetry τ Zr →
      IncrementMatch true τ (C*Real.exp (-c*b)) v 0
        (fun q => Real.log (Za q)) (fun q => Real.log (Za q)) →
      IncrementMatch true τ (C*Real.exp (-c*b)) v 0
        (fun q => Real.log (Zr q)) (fun q => Real.log (Zr q)) →
      IncrementMatch false τ (C*Real.exp (-c*b)) v 0
        (fun q => Real.log (Za q)) (fun q => Real.log (Zr q)) →
      let U := initialEnergy b Za
      let Ubar := initialEnergy b Zr
      ∃ K Kbar, let κ := referenceLift R' laplaceForm Kbar
        StepRegular τ csp b M M' p U K ∧ StepRegular τ csp b M M' p Ubar Kbar ∧
        ReferenceSymmetry τ Ubar ∧ ReferenceBound F h CL b κ laplaceForm ∧
        Kbar = planeFold R' (convKer κ) ∧
        driftStripNorm (κ-laplaceForm) h ≤ ENNReal.ofReal (b^(-(5/2 : ℝ))) ∧
        (∀ m : ℕ, m = 4 ∨ m = 6 →
          driftTensorNorm (fun x y => siteDist x y) h
            (poleJet (m := m) Ubar -
              poleJet (m := m) (fun q => torusEnergy 1 q)) ≤
            ENNReal.ofReal (b^(-((7 : ℝ)-m)/2))) ∧
        IncrementMatch true τ 1 η s₀ U U ∧ IncrementMatch true τ 1 η s₀ Ubar Ubar ∧
        IncrementMatch false τ 1 η s₀ U Ubar ∧
        StripBound L α A E cK K (planeFold R (convKer κ))

/-- At the reference trial step use the full plane Schur discrepancy.
The input numbers e₂,e₄,e₆ are upper bounds on the errors. L₀ is fixed by the rates
alone; the bound B of the trajectory and the constant Creg of the regular energy are
chosen at fixed L. P2:L2995–3019; at level zero the unequal-affine error is O(t^{5/2}). -/
def ReferenceRatioEstimate.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ d : ℕ, 2 ≤ d →
    ∀ a : ℝ, 0 < a → ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < min (F.rate/4) (a/8) ∧
    ∀ h h₁ : ℝ, 0 < h → h ≤ h₀ → 0 < h₁ → h₁ ≤ h₀ →
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ [NeZero L],
    ∀ B Creg : ℝ, 0 < B → 0 < Creg →
    ∃ CL c t₀ : ℝ, 0 < CL ∧ 0 < c ∧ 0 < t₀ ∧ t₀ < 1 ∧
    ∀ (κ₀ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef)
      (T : ℕ → DriftSeries d Lattice) (M : ℕ → ℝ → DriftTensors d Lattice)
      (α ζ : ℕ → ℝ),
      IsDriftMapTrajectory φ L κ₀ polys T M α ζ →
      (∀ i, IsForm F (κ₀ i) ∧ IsDriftJetLocal (max h h₁) (T i) ∧
        driftSeriesNorm (max h h₁) (T i) ⟨0,0,0⟩ ≤ ENNReal.ofReal B ∧
        |α i|+|ζ i| ≤ B) →
      ∀ i : ℕ, ∀ g : Grid, g.Legal → g.L = L → g.remainder = 0 →
      ∀ D : ConditionalData g d, D.φ = φ → 0 < D.b → D.b⁻¹ ≤ t₀ →
      let t := D.b⁻¹
      let r := driftCoupling (α i) (ζ i) t
      ∀ κ, ReferenceBound F h Creg D.b κ (κ₀ i) →
      D.incoming.K = planeFold g.fine (convKer κ) →
      ReferenceSymmetry D.tests.τ D.incoming.U →
      ContDiffOn ℝ ∞ (normalizedExtension D.incoming.U) (ambientChart (chart D.tests.τ)) →
      IsScalarHessian D.incoming.U D.incoming.K →
      ∀ (e₂ e₄ e₆ : ℝ), 0 ≤ e₂ → 0 ≤ e₄ → 0 ≤ e₆ →
      e₄ ≤ 1 → e₆ ≤ 1 →
      driftStripNorm (fun y => κ y - ((T i).eval t).K 0 y) h ≤ ENNReal.ofReal e₂ →
      (driftAffine κ = 1 ∨ e₂ ≤ B*t^(5/2 : ℝ)) →
      (∀ m : ℕ, m = 4 ∨ m = 6 →
        driftTensorNorm (fun x y => siteDist x y) h₁
          (D.tensors.entry m - (((T i).eval t).fold
            (Periods.square g.fine g.fine)).entry m) ≤
            ENNReal.ofReal (if m=4 then e₄ else e₆)) →
      Real.exp (-c*g.coarse) ≤ t^2 →
      ∀ C Cstar : Lattice → Lattice → ℝ,
        (ordinaryGrid φ L).IsCovariance κ C →
        (ordinaryGrid φ L).IsCovariance (((T i).eval t).K 0) Cstar →
        let W := fun y => r*((T (i+1)).eval (t/r)).K 0 y +
          (ordinaryGrid φ L).nextForm C y - (ordinaryGrid φ L).nextForm Cstar y
        ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
        ∀ K' : Matrix g.Y g.Y ℝ,
          ReferenceSymmetry D.tests.τ (D.output θ) →
          IsScalarHessian (D.output θ) K' → K'.transpose = K' →
          (∀ x, ∑ y, K' x y = 0) →
          RegularJetErrors D θ Creg a K' →
          let kplus := referenceLift g.coarse W (θ • K')
          driftStripNorm (kplus-W) h +
            ENNReal.ofReal |driftAffine kplus-r| ≤
              ENNReal.ofReal (CL*(t*e₂+t*e₄+t^2*e₆+t^(5/2 : ℝ)))

/-- P2:L3016–3023. After choosing the ratio by the affine fixed point,
the three actual error norms obey the triangular recurrences. The formal
Ward identity is applied to differences with the lower-order truncations.
L₀ comes from the contraction factors alone and precedes B and Creg. -/
def ReferenceJetStep.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ d : ℕ, 2 ≤ d →
    ∀ a : ℝ, 0 < a → ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < min (F.rate/4) (a/8) ∧
    ∀ h h₁ : ℝ, 0 < h → h ≤ h₀ → 0 < h₁ → h₁ ≤ h₀ →
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ [NeZero L],
    ∀ B Creg : ℝ, 0 < B → 0 < Creg →
    ∃ CL c t₀ : ℝ, 0 < CL ∧ 0 < c ∧ 0 < t₀ ∧ t₀ < 1 ∧
    ∀ (κ₀ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef)
      (T : ℕ → DriftSeries d Lattice) (M : ℕ → ℝ → DriftTensors d Lattice)
      (α ζ : ℕ → ℝ),
      IsDriftMapTrajectory φ L κ₀ polys T M α ζ →
      (∀ i, IsForm F (κ₀ i) ∧ IsDriftJetLocal (max h h₁) (T i) ∧
        driftSeriesNorm (max h h₁) (T i) ⟨0,0,0⟩ ≤ ENNReal.ofReal B ∧
        |α i|+|ζ i| ≤ B) →
      ∀ i : ℕ, ∀ g : Grid, g.Legal → g.L = L → g.remainder = 0 →
      ∀ D : ConditionalData g d, D.φ = φ → 0 < D.b → D.b⁻¹ ≤ t₀ →
      let t := D.b⁻¹
      let r := driftCoupling (α i) (ζ i) t
      ∀ κ, ReferenceBound F h Creg D.b κ (κ₀ i) →
      D.incoming.K = planeFold g.fine (convKer κ) →
      ∀ e₂ e₄ e₆ : ℝ, 0 ≤ e₂ → 0 ≤ e₄ → 0 ≤ e₆ →
      e₂ ≤ 1 → e₄ ≤ 1 → e₆ ≤ 1 →
      driftStripNorm (fun y => κ y - ((T i).eval t).K 0 y) h ≤ ENNReal.ofReal e₂ →
      (driftAffine κ = 1 ∨ e₂ ≤ B*t^(5/2 : ℝ)) →
      (∀ m : ℕ, m = 4 ∨ m = 6 →
        driftTensorNorm (fun x y => siteDist x y) h₁
          (D.tensors.entry m - (((T i).eval t).fold
            (Periods.square g.fine g.fine)).entry m) ≤
            ENNReal.ofReal (if m=4 then e₄ else e₆)) →
      Real.exp (-c*g.coarse) ≤ t^2 →
      ∀ C Cstar : Lattice → Lattice → ℝ,
        (ordinaryGrid φ L).IsCovariance κ C →
        (ordinaryGrid φ L).IsCovariance (((T i).eval t).K 0) Cstar →
        let W := fun y => r*((T (i+1)).eval (t/r)).K 0 y +
          (ordinaryGrid φ L).nextForm C y - (ordinaryGrid φ L).nextForm Cstar y
        ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
        ∀ K' : Matrix g.Y g.Y ℝ,
          ContDiffOn ℝ ∞ (normalizedExtension D.incoming.U)
            (ambientChart (chart D.tests.τ)) →
          ReferenceSymmetry D.tests.τ D.incoming.U →
          (∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
            D.incoming.U (rotConfig a q) = D.incoming.U q) →
          D.outputRegular θ → ReferenceSymmetry D.tests.τ (D.output θ) →
          (∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
            D.output θ (rotConfig a q) = D.output θ q) →
          IsScalarHessian D.incoming.U D.incoming.K →
          IsScalarHessian (D.output θ) K' → K'.transpose = K' →
          (∀ x, ∑ y, K' x y = 0) →
          RegularJetErrors D θ Creg a K' →
          let kplus := referenceLift g.coarse W (θ • K')
          θ = driftAffine kplus →
          let κ' := fun y => kplus y / θ
          let Tnext := ((T (i+1)).eval (t/θ)).fold (Periods.square g.coarse g.coarse)
          driftAffine κ' = 1 ∧ K' = planeFold g.coarse (convKer κ') ∧
          driftStripNorm (fun y => θ*κ' y-(ordinaryGrid φ L).nextForm C y) h ≤
            ENNReal.ofReal (CL*t) ∧
          driftStripNorm (fun y => κ' y-((T (i+1)).eval (t/θ)).K 0 y) h ≤
            ENNReal.ofReal (e₂/4+CL*(t*e₄+t^2*e₆+t^(5/2 : ℝ))) ∧
          driftTensorNorm (fun x y => siteDist x y) h₁
            (poleJet (D.output θ) - Tnext.F) ≤
              ENNReal.ofReal (e₄/4+CL*(e₂+t*e₆+t^(3/2 : ℝ))) ∧
          driftTensorNorm (fun x y => siteDist x y) h₁
            (poleJet (D.output θ) - Tnext.G) ≤
              ENNReal.ofReal (e₆/4+CL*(e₂+e₄+t^(1/2 : ℝ)))

end
end SigmaModel
