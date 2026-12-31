module

public import SigmaModel.Proofs.Compact.Minimum.Core
public import SigmaModel.Proofs.Compact.Minimum.GridBounds
public import SigmaModel.Proofs.Compact.Minimum.Slice
public import SigmaModel.Statements.Compact.Kernels

/-!
# Uniform inverse and minimum estimates for CompactMinimum, P2:L1046–1051.
-/

public section

open scoped ENat Matrix

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

/-- Matrix of the derivatives of a coordinate energy, in force order. -/
@[expose] def fixedHessian {X : Type} [Fintype X] [DecidableEq X]
    (f : (X → ℝ) → ℝ) (z : X → ℝ) : Matrix X X ℝ :=
  fun x y => iteratedFDeriv ℝ 2 f z ![Pi.single y 1, Pi.single x 1]

/-- The constants and root data valid at every coarse configuration on one grid. -/
structure MinimumGridData {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ) (I : Incoming g n)
    (r E M c : ℝ) where
  domain : g.CoordinateDomain (n := n) φ I.K τ
  core : ∀ V ∈ chart (8 * τ), Nonempty (MinimumCore g φ b τ I V r E)
  inverse : ∀ V ∈ chart (8 * τ), ∀ T : Config g.X n,
    (∀ x, (T x : Amb n) = g.T φ I.K V x) →
    ∀ z : FineArray g n, (∀ x, ‖tangentArray T z x‖ ≤ τ / 32) →
      IsUnit (fixedHessian (fixedEnergy T (g.W φ b I.U V)) z) ∧
      ∀ i j, |(fixedHessian (fixedEnergy T (g.W φ b I.U V)) z)⁻¹ i j| ≤
        M * Real.exp (-c * siteDist (g.index i.1) (g.index j.1))

theorem reference_decay {n : ℕ} (g : Grid) (T : Config g.X n)
    (A : Matrix g.X g.X ℝ) {C a : ℝ}
    (hA : ∀ x y, |A x y| ≤ C * Real.exp (-a * siteDist (g.index x) (g.index y)))
    (i j : g.X × Fin n) :
    |referenceHessian T A i j| ≤ (C + 1) *
      Real.exp (-a * siteDist (g.index i.1) (g.index j.1)) := by
  apply (referenceHessian_abs T A i j).trans
  rw [add_mul, one_mul]
  apply add_le_add (hA _ _)
  by_cases h : i.1 = j.1
  · simp [h, siteDist]
  · simp [h, Real.exp_nonneg]

/-- Once the lattice mass and perturbation constants have been fixed, use the
weighted inverse theorem at the reference and at every perturbed Hessian. -/
theorem minimumGridData_of_inverse {n : ℕ} (hRoot : ImplicitBallRoot.Stmt)
    (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ) (I : Incoming g n)
    (hτ : 0 < τ) (hτ1 : τ < 1)
    (hUs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (normalizedExtension I.U) (ambientChart (chart τ)))
    (hdomain : g.CoordinateDomain (n := n) φ I.K τ)
    (A : Matrix g.X g.X ℝ) (hA : A.IsSymm) (γ r N ε D M c : ℝ)
    (hγ : γ ≤ 1) (hr : 0 < r) (hN : 0 < N) (hε : ε < γ)
    (hεN : ε ≤ 1 / (2 * N)) (hD : 0 ≤ D)
    (hrad : n * (2 * r) ≤ τ / 32) (hsmall : D ≤ r / (4 * N))
    (hcoerc : ∀ v, γ * ∑ x, v x ^ 2 ≤ quadratic A v)
    (w : g.X → g.X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hws : ∀ x y, w x y = w y x)
    (hrow : ∀ xi : g.X × Fin n, ∑ yj : g.X × Fin n, w xi.1 yj.1 ≤ ε)
    (hforce : ∀ V ∈ chart (8 * τ), ∀ T : Config g.X n,
      (∀ x, (T x : Amb n) = g.T φ I.K V x) →
      (∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
        |fderiv ℝ (g.W φ b I.U V) 0 (Pi.single x v)| ≤ D) ∧
      ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
        ∀ x y (v : Bg.SpinTangent (T x)) (u : Bg.SpinTangent (T y)),
          ‖v‖ ≤ 1 → ‖u‖ ≤ 1 →
          |iteratedFDeriv ℝ 2 (g.W φ b I.U V) z ![Pi.single x v, Pi.single y u] -
            A x y * inner ℝ (v : Amb n) (u : Amb n)| ≤ w x y)
    (hinv : ∀ T : Config g.X n, ∀ B : Matrix (g.X × Fin n) (g.X × Fin n) ℝ,
      (∀ i j, |B i j - referenceHessian T A i j| ≤ w i.1 j.1) →
      IsUnit B ∧ ∀ i j, |B⁻¹ i j| ≤ M * Real.exp (-c * siteDist
        (g.index i.1) (g.index j.1)))
    (hinvrow : ∀ i : g.X × Fin n, ∑ j : g.X × Fin n,
      M * Real.exp (-c * siteDist (g.index i.1) (g.index j.1)) ≤ N) :
    Nonempty (MinimumGridData g φ b τ I r (2 * N * D) M c) := by
  refine ⟨⟨hdomain, ?_, ?_⟩⟩
  · intro V hV
    let T : Config g.X n := fun x =>
      unitSpin (g.predict φ I.K V x) (by
        intro hz
        have h := (hdomain V hV).1 x
        norm_num [hz] at h)
    have hT : ∀ x, (T x : Amb n) = g.T φ I.K V x := fun _ => rfl
    obtain ⟨hF, hH⟩ := hforce V hV T hT
    obtain ⟨hunit, hdec⟩ := hinv T (referenceHessian T A) (fun i j => by simp [hw])
    exact minimumCore_exists hRoot g φ b τ I V hτ hτ1 hV hUs hdomain T hT r N γ ε D
      hr hN hε hεN hD hrad hsmall A hA hunit hcoerc hγ
      (fun i => (Finset.sum_le_sum fun j _ => hdec i j).trans (hinvrow i))
      w hw hws hrow hF hH
  · intro V hV T hT z hz
    obtain ⟨_, hH⟩ := hforce V hV T hT
    obtain ⟨q, hq, hc, hm⟩ := (hdomain V hV).2 T hT (tangentArray T z) hz
    have hs : ContDiffAt ℝ 2 (g.W φ b I.U V) (tangentArray T z) := by
      refine ContDiffAt.of_le ?_ (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      · apply tangentEnergy_smooth g φ b τ I.U V T hUs _
          (fun x => (hz x).trans_lt (by linarith)) q hq
        · intro e
          exact (hc e).trans (by linarith)
        · intro Y hzero
          have h := hm Y
          norm_num [hzero] at h
    apply hinv T
    intro i j
    have hsym := referenceHessian_symm T A hA
    have he : referenceHessian T A i j = referenceHessian T A j i :=
      congrFun (congrFun hsym j) i
    rw [fixedHessian, he, hws i.1 j.1]
    exact fixedHessian_bound T _ A z hs w (hH _ hz) j i

end

end SigmaModel.CompactMinimumTools

