module

public import SigmaModel.Defs.Drift.Map

/-!
# p.drift.map, L2334–2348

The derivatives of D₂ and D₄ are joint in the entries of K, F and G.
A line varies all three tensors. Bounds on the second and third derivatives
along every line give their mixed versions by polarization.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel

noncomputable section

/-- The affine segment between two input tensors. -/
def DriftTensors.mix {d : ℕ} {X : Type} (A B : DriftTensors d X) (u : ℝ) :
    DriftTensors d X where
  K x y := (1 - u) * A.K x y + u * B.K x y
  F I w := (1 - u) * A.F I w + u * B.F I w
  G I w := (1 - u) * A.G I w + u * B.G I w

/-- The plane corrections are limits of the finite Gaussian formulas at
a fixed list of lifted sites. For finite quotients the Gaussian law is
the one in `driftFiniteCorrections`. -/
def IsDriftPlaneCorrections {d : ℕ} (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (A : DriftTensors d Lattice) (m : ℕ)
    (D : Fin 2 → DriftTensor d Lattice m) : Prop :=
  ∀ (p : Fin 2) I w,
    Tendsto (fun s : ℕ =>
      let P := Periods.square (L * (s + 3)) (L * (s + 3))
      let P' := Periods.square (s + 3) (s + 3)
      let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
      let D' := driftFiniteCorrections Q (A.fold P) m
      (if p = 0 then D'.1 else D'.2) (fun a => P'.proj (I a)) w) atTop (𝓝 (D p I w))

/-- Derivatives along a segment have the power of the input distance
corresponding to their order. Include an explicit difference estimate
in the same output norm. -/
def DriftCorrectionLineBound {d m : ℕ} {X : Type} (dist : X → X → ℝ)
    (c C : ℝ) (δ : ℝ≥0∞) (D : ℝ → Fin 2 → DriftTensor d X m) : Prop :=
  ∀ p,
    (∀ I w, ContDiffOn ℝ 3 (fun u => D u p I w) (Set.Icc 0 1)) ∧
    (∀ j ≤ 3, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      driftTensorNorm dist c (fun I w => iteratedDeriv j (fun v => D v p I w) u) ≤
        ENNReal.ofReal C * δ ^ j) ∧
    driftTensorNorm dist c (fun I w => D 1 p I w - D 0 p I w) ≤ ENNReal.ofReal C * δ

/-- p.drift.map, L2341–2348. On the plane the scalar variation uses its
strip norm; the two higher variations use entry norms. On compatible quotients
one uses the folded input entry norms at the smaller rate. Positivity of
the folded precision comes from the free bound and a small neighbourhood. -/
def DriftMapRegularity.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ d : ℕ, 2 ≤ d →
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (κ κ' : Lattice → ℝ) (A A' : DriftTensors d Lattice),
          IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
          A.K = convKer κ → A'.K = convKer κ' →
          let dist := fun x y => euclNorm (y - x)
          (∀ m, m = 4 ∨ m = 6 →
            IsDriftTensor h (A.entry m) ∧ IsDriftTensor h (A'.entry m) ∧
            driftTensorNorm dist h (A.entry m) ≤ ENNReal.ofReal B ∧
            driftTensorNorm dist h (A'.entry m) ≤ ENNReal.ofReal B) →
          ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
            let δ := driftStripNorm (κ - κ') h +
              driftTensorNorm dist h (A.F - A'.F) + driftTensorNorm dist h (A.G - A'.G)
            (∃ (D : ℝ → Fin 2 → DriftTensor d Lattice m) (r : ℝ), 0 < r ∧
              (∀ u ∈ Set.Ioo (-r) (1 + r), IsDriftPlaneCorrections φ L
                (A.mix A' u) m (D u)) ∧
              DriftCorrectionLineBound dist c C δ D) ∧
            ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
              [DecidableEq X] [DecidableEq Y] (P : Periods X) (P' : Periods Y),
              Periods.IsCoarse (ordinaryGrid φ L) P P' →
              let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
              let V := A.fold P
              let V' := A'.fold P
              let δ' := ∑ j ∈ ({2, 4, 6} : Finset ℕ),
                driftTensorNorm P.dist (h / 2) (V.entry j - V'.entry j)
              DriftCorrectionLineBound P'.dist c C δ' (fun u p =>
                let D := driftFiniteCorrections Q (V.mix V' u) m
                if p = 0 then D.1 else D.2)

end

end SigmaModel

