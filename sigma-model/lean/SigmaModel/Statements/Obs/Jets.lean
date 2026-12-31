module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Statements.Bg.Gauss.JetNorm

/-!
# The printed norm of smooth errors and the spin jet (paper, L1074-L1079)

x.s45.smoothnorm. The printed norm takes mixed derivatives along rotations `exp(∑ z_j A_j)`; the
proofs use `Bg.spinJetNorm`, which moves the spins in ambient coordinates. The first two statements
compare them at the same spins, with constants that depend on the number of derivatives only.
The third says that the condition `smooth` of the class is
joint smoothness in ambient coordinates.
-/

@[expose] public section

namespace SigmaModel

/-- **The printed derivatives are bounded by the spin jet**. The rotated spin is `normalize (q_i +
w_i v_i(z))` with `v_i` smooth, and its `j`-th derivative is at most `C K^{j-1}`. Uses
`Bg.JetNormComp`. -/
def RotationDerivOfSpinJet.Stmt : Prop :=
  ∀ m r : ℕ, m ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ) (K : ℝ) (q : Config ι n) (f : (ι → Amb n) → ℝ)
      (A : Fin m → ι → Skew n), 1 ≤ K → (∀ i, 0 < w i ∧ w i ≤ K) →
      (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w i * ‖v‖) →
      ContDiffAt ℝ r (f ∘ Bg.moveSpins w q) 0 →
        let F := fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)
        ContDiffAt ℝ r F 0 ∧ |iteratedFDeriv ℝ m F 0 fun j => Pi.single j 1| ≤ C * K ^ m *
            Bg.spinJetNorm r w q f

/-- **The spin jet is bounded by the printed derivatives** through order `r`. `normalize (q_i + w_i
v_i)` is `exp(B_i(v)) q_i` with the generator `B_i` of the shortest rotation. With `w = u (1 +
dist)⁸` and `r = 8` the loss is a fixed power of `1 + h`, as at L1818. -/
def SpinJetOfRotationDeriv.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ) (K N : ℝ) (q : Config ι n) (f : (ι → Amb n) → ℝ),
      1 ≤ K → (∀ i, 0 < w i ∧ w i ≤ K) → ContDiffAt ℝ r (f ∘ Bg.moveSpins w q) 0 →
      (∀ m ≤ r, ∀ A : Fin m → ι → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w i * ‖v‖) →
        |iteratedFDeriv ℝ m (fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)) 0
          fun j => Pi.single j 1| ≤ N) →
      Bg.spinJetNorm r w q f ≤ C * K ^ r * N

/-- **Joint smoothness along rotations is smoothness in ambient coordinates**. This is the field
`smooth` of the two classes of densities (`SmoothFamily.IsRegular`, `TermFamily.IsRegular`). There
the number of parameters is free; a basis of `𝔰𝔬(n)` at each of the finitely many sites gives a
submersion onto the spins. The bounds `SmoothNormLe`, `Periods.JetLe` contain no smoothness. -/
def AmbientSmooth.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] {n : ℕ} (r : ℕ) (w : ι → ℝ) (q : Config ι n) (f : (ι → Amb n) → ℝ),
      (∀ i, 0 < w i) →
    (ContDiffAt ℝ r (f ∘ Bg.moveSpins w q) 0 ↔ ∀ (m : ℕ) (A : Fin m → ι → Skew n),
      ContDiffAt ℝ r (fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)) 0)

end SigmaModel
