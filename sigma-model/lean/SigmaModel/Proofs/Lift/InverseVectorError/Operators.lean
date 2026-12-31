module

public import SigmaModel.Proofs.Lift.InverseVectorError.Angle
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-!
# Finite inverse operators for LiftInverseVectorError
L3939–L3948, L3981. Transfer uniform growth and window estimates through
the contraction and inverse series, and remove the constant source.
-/

@[expose] public section

open Filter Finset MeasureTheory
namespace SigmaModel.LiftInverseVectorError.GaussianContext

open Bg Bg.Homotopy

noncomputable section

variable {G : GaussianContext}
local instance (x : G.X) : Fintype (G.I x) := G.finite x
local instance (x : G.X) : DecidableEq (G.I x) := G.dec x

variable {L : G.X → Type} {w F : G.Vector} {f : G.Scalar} {p q u v : ℝ}

/-- Contract the first label against a vector field. -/
def contract (w : G.Vector) (F : G.Family (fun x => G.I x × L x)) : G.Family L :=
  fun x z j => ∑ i, w x z i * F x z (i,j)

def scalarVector (f : G.Scalar) : G.Vector :=
  fun x z i => angle0 f x z (i, ())

def vecScalar (w F : G.Vector) : G.Scalar :=
  contract w (fun x z j => F x z j.1)

def T0 (w : G.Vector) (f : G.Scalar) : G.Scalar :=
  fun x z j => -contract w (angle0 f) x z j

def T1 (w : G.Vector) (F : G.Vector) : G.Vector :=
  fun x z j => -contract w (angle1 F) x z j

theorem Growth.contract {F : G.Family (fun x => G.I x × L x)}
    (hw : Growth w p) (hF : Growth F q) : Growth (contract w F) (p+q) :=
  ((hw.reindex (Q := fun x => G.I x × L x) fun _ j => j.1).mul hF).sum_coord

theorem Growth.scalarVector (hf : Growth f p) : Growth (scalarVector f) p :=
  hf.angle0.reindex fun _ i => (i, ())

theorem Growth.vecScalar (hw : Growth w p) (hF : Growth F q) :
    Growth (vecScalar w F) (p+q) :=
  hw.contract (hF.reindex (Q := fun x => G.I x × Unit) fun _ j => j.1)

theorem Growth.T0 (hw : Growth w (-1)) (hf : Growth f p) : Growth (T0 w f) (p-1) := by
  change Growth (fun x z j => -GaussianContext.contract w (GaussianContext.angle0 f) x z j) (p-1)
  rw [show p-1 = -1+p by ring]
  exact (hw.contract hf.angle0).neg

theorem Growth.T1 (hw : Growth w (-1)) (hF : Growth F p) : Growth (T1 w F) (p-1) := by
  change Growth (fun x z j => -GaussianContext.contract w (GaussianContext.angle1 F) x z j) (p-1)
  rw [show p-1 = -1+p by ring]
  exact (hw.contract hF.angle1).neg

theorem Growth.iterate0 (hw : Growth w (-1)) (hf : Growth f p) (h : ℕ) :
    Growth ((GaussianContext.T0 w)^[h] f) (p-h) := by
  induction h with
  | zero => simpa using hf
  | succ h ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← sub_sub]
    exact hw.T0 ih

theorem Growth.iterate1 (hw : Growth w (-1)) (hF : Growth F p) (h : ℕ) :
    Growth ((GaussianContext.T1 w)^[h] F) (p-h) := by
  induction h with
  | zero => simpa using hF
  | succ h ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← sub_sub]
    exact hw.T1 ih

theorem Window.contract {F : G.Family (fun x => G.I x × L x)}
    (hw : Window w u p) (hF : Window F u q) : Window (contract w F) u (p+q) :=
  ((hw.reindex (Q := fun x => G.I x × L x) fun _ j => j.1).mul hF).sum_coord

theorem Window.mono {f : G.Family L} (h : Window f u p) (hpq : p ≤ q) :
    Window f u q := by
  intro ε hε
  filter_upwards [h ε hε] with x hx z hz j
  exact (hx z hz j).trans (by gcongr; linarith [G.hs x])

theorem Window.iterate0 (hwin : LiftGaussianWindow.Stmt) (hw : Growth w (-1))
    (hf : Growth f p) (h : ℕ) (hsmall : Window f v q) (hu : 45 < u) (huv : u < v) :
    Window ((T0 w)^[h] f) u q := by
  induction h generalizing u with
  | zero =>
    intro ε hε
    filter_upwards [hsmall ε hε] with x hx z hz j
    exact hx z (hz.trans (Real.rpow_le_rpow_of_exponent_le (G.hs x) huv.le)) j
  | succ h ih =>
    let mid := (u+v)/2
    have hm : 45 < mid := by dsimp [mid]; linarith
    have hm' : mid < v := by dsimp [mid]; linarith
    have hm'' : u < mid := by dsimp [mid]; linarith
    have ha := (ih hm hm').angle0 hwin (hw.iterate0 hf h) hu hm''
    rw [Function.iterate_succ_apply']
    exact (((hw.window u).contract ha).neg).mono (by linarith)

theorem Window.scalarVector_iterate (hwin : LiftGaussianWindow.Stmt) (hw : Growth w (-1))
    (hf : Growth f p) (h : ℕ) (hs : Window f v q) (hu : 45 < u) (huv : u < v) :
    Window (scalarVector ((T0 w)^[h] f)) u q := by
  let mid := (u+v)/2
  have hm : 45 < mid := by dsimp [mid]; linarith
  have hm' : mid < v := by dsimp [mid]; linarith
  have hm'' : u < mid := by dsimp [mid]; linarith
  exact ((Window.iterate0 hwin hw hf h hs hm hm').angle0 hwin (hw.iterate0 hf h)
    hu hm'').reindex fun _ i => (i, ())

theorem T0_iterate_apply (W : (x : G.X) → (G.I x → ℝ) → ℝ)
    (hw : ∀ x z i, w x z i = coordDeriv i (W x) z) (h : ℕ) (x : G.X) :
    (fun z => ((T0 w)^[h] f) x z ()) =
      (spinInverseStep (G.P x) (G.m x) (W x))^[h] (fun z => f x z ()) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext z
    simp only [T0, contract, angle0, spinInverseStep, hw, ih]

theorem T1_iterate_apply (W : (x : G.X) → (G.I x → ℝ) → ℝ)
    (hw : ∀ x z i, w x z i = coordDeriv i (W x) z) (h : ℕ) (x : G.X) :
    ((T1 w)^[h] F) x = (liftInverseVectorStep (G.P x) (G.m x) (W x))^[h] (F x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext z j
    simp only [T1, contract, angle1, liftInverseVectorStep, hw, ih]

/-- The angle homotopy is invariant under addition of a constant to a scalar. -/
theorem gaussianG0_sub_const {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (f : (I → ℝ) → ℝ) (hf : HasPolynomialJets f) (c : ℝ) :
    gaussianG0 P m (fun z => f z - c) = gaussianG0 P m f := by
  funext z i
  have hf' := GaussianAngleDerivative.proof P m z f hP hf i
  have hg' := GaussianAngleDerivative.proof P m z (fun _ => c) hP (jets_const c) i
  simp only [gaussianG0, mul_sub]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  dsimp only
  rw [integral_sub (hf'.2 θ).1 (hg'.2 θ).1,
    integral_mul_const, integral_centered_coordinate, zero_mul, sub_zero]

theorem scalarVector_iterate_sub_const (f : G.Scalar) (c : G.X → ℝ)
    (hf : ∀ x, HasPolynomialJets (fun z => f x z ())) (h : ℕ) :
    scalarVector ((T0 w)^[h] (fun x z j => f x z j - c x)) =
      scalarVector ((T0 w)^[h] f) := by
  induction h with
  | zero =>
    funext x z i
    exact congrFun (congrFun (gaussianG0_sub_const (G.P x) (G.m x) (G.hP x)
      (fun z => f x z ()) (hf x) (c x)) z) i
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have he : T0 w ((T0 w)^[h] (fun x z j => f x z j - c x)) = T0 w ((T0 w)^[h] f) := by
      funext x z j
      cases j
      change -(∑ i, w x z i *
        scalarVector ((T0 w)^[h] (fun x z j => f x z j - c x)) x z i) =
        -(∑ i, w x z i * scalarVector ((T0 w)^[h] f) x z i)
      rw [ih]
    rw [he]

end
end SigmaModel.LiftInverseVectorError.GaussianContext
