module

public import SigmaModel.Defs.Drift.Ward
public import SigmaModel.Statements.Obs.Scalar

/-!
# p.drift.map, L2350–2373

The high-order pullback compares prediction rows at the fine sites.
The fine kernel `P` is the actual free prediction, as in L2250.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- L2350–2356. For the coefficient of degree j in t, retain precisely the
lower jets that appear at that same power. The remaining top tensor in the
order-one identity is the quartic. -/
def DriftWardIdentity.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : FormClass) (κ : Lattice → ℝ), IsForm F κ →
    ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (K : ℝ), CoefBound a σ K →
    ∀ (T : DriftSeries d Lattice) (h : ℝ), 0 < h →
      (∀ j, ∃ k, T.K j = convKer k ∧
        Summable (fun x => |k x| * Real.exp (h * euclNorm x))) →
      IsDriftTensor h (T.F 0) → IsDriftTensor h (T.F 1) → IsDriftTensor h T.G →
      IsDriftEnergyJet Finset.univ κ a T →
      let A : DriftTensors d Lattice := ⟨T.K 0, T.F 0, T.G⟩
      let B : DriftTensors d Lattice := ⟨T.K 1, T.F 1, 0⟩
      HasDriftWard A ∧
      HasDriftWardAt B 3 ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
        let P := Periods.square s s
        HasDriftWard (A.fold P) ∧ HasDriftWardAt (B.fold P) 3

/-- L2358–2373. The diagonal factor is proportional to `L^(3-m)`.
Finite quotients use the metric of the compatible period lattice, with
representatives used only to fold the prediction. Both estimates use the
scalar neighbourhood of L2310–2315. -/
def DriftHighPrediction.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ d : ℕ, 2 ≤ d →
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ B : ℝ, 0 < B ∧
        let g := ordinaryGrid φ L
        ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
          IsDriftScalar F h ε κ → g.IsCovariance κ C →
          (∀ (T : DriftTensors d Lattice) (m : ℕ), m = 4 ∨ m = 6 →
            HasDriftWardAt T (m - 1) → IsDriftTensor h (T.entry m) →
            (∀ I w (k : Equiv.Perm (Fin m)), T.entry m (I ∘ k) (w ∘ k) = T.entry m I w) →
            (∀ (I : Fin m → Lattice) (w : Fin m → Amb d), Summable (fun J : Fin m → Lattice =>
              (∏ a, g.pred C (J a) (I a)) * T.entry m J w)) ∧
            let N := fun j => driftTensorNorm (fun x y => euclNorm (y - x)) h (T.entry j)
            driftTensorNorm (fun x y => euclNorm (y - x)) c
              (driftTensorPrediction (g.pred C) (T.entry m)) ≤
              ENNReal.ofReal (A / (L : ℝ) ^ (m - 3)) * N m +
                ENNReal.ofReal B * (N 2 + if m = 6 then N 4 else 0)) ∧
          ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
            [DecidableEq X] [DecidableEq Y] (P : Periods X) (P' : Periods Y),
            Periods.IsCoarse g P P' →
            ∀ (T : DriftTensors d X) (m : ℕ), m = 4 ∨ m = 6 →
              HasDriftWardAt T (m - 1) →
              (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
                ∀ w, T.entry m I w = A w) →
              (∀ I w (k : Equiv.Perm (Fin m)), T.entry m (I ∘ k) (w ∘ k) = T.entry m I w) →
              let N := fun j => driftTensorNorm P.dist h (T.entry j)
              driftTensorNorm P'.dist c
                (driftTensorPrediction (foldKernel P.lift P'.proj (g.pred C)) (T.entry m)) ≤
                ENNReal.ofReal (A / (L : ℝ) ^ (m - 3)) * N m +
                  ENNReal.ofReal B * (N 2 + if m = 6 then N 4 else 0)

end SigmaModel



