module

public import YMFlow.M2.Proofs.ScalingAll.Four.Unique
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Field
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus06

/-!
# Point symmetries in Fourier space: phased signed permutation matrices

`sperm π u` is the matrix `e_a ↦ u_a e_{π a}`. For a point symmetry `σ` and a momentum `q`,
`Pm σ q = sperm σ.1 (a ↦ s_a e^{i(σq)·fl_a})`; it is unitary, and the symbol of a translation and
point-symmetry invariant kernel satisfies `Ŷ(q) = Pm(q)ᴴ Ŷ(σq) Pm(q)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

/-- The matrix `e_a ↦ u_a e_{π a}`. -/
def sperm (π : Equiv.Perm Dir) (u : Dir → ℂ) : Matrix Dir Dir ℂ :=
  Matrix.of fun b a => if b = π a then u a else 0

theorem sperm_apply (π : Equiv.Perm Dir) (u : Dir → ℂ) (b a : Dir) :
    sperm π u b a = if b = π a then u a else 0 := rfl

theorem ct_sperm_mul_mul (π : Equiv.Perm Dir) (u : Dir → ℂ) (M : Matrix Dir Dir ℂ) (i i' : Dir) :
    ((sperm π u)ᴴ * M * sperm π u) i i' = star (u i) * M (π i) (π i') * u i' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π i')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
    · simp [sperm_apply, conjTranspose_apply]
    · intro b _ hb
      simp [conjTranspose_apply, sperm_apply, hb]
    · simp
  · intro b _ hb
    simp [sperm_apply, hb]
  · simp

theorem sperm_mul_ct (π : Equiv.Perm Dir) (u : Dir → ℂ) (hu : ∀ a, u a * star (u a) = 1) :
    sperm π u * (sperm π u)ᴴ = 1 := by
  ext b b'
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm b)]
  · simp only [sperm_apply, conjTranspose_apply, Equiv.apply_symm_apply, if_true]
    by_cases h : b = b'
    · subst h; simpa using hu (π.symm b)
    · have : ¬ b' = b := Ne.symm h
      simp [this, h]
  · intro a _ ha
    have : ¬ b = π a := fun h => ha (by rw [h]; simp)
    simp [sperm_apply, this]
  · simp

theorem ct_mul_sperm (π : Equiv.Perm Dir) (u : Dir → ℂ) (hu : ∀ a, u a * star (u a) = 1) :
    (sperm π u)ᴴ * sperm π u = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Finset.sum_eq_single (π a)]
  · simp only [sperm_apply, conjTranspose_apply, if_true]
    by_cases h : a = a'
    · subst h; simp only [if_true, Matrix.one_apply_eq]; rw [mul_comm]; exact hu a
    · have : ¬ π a = π a' := fun h' => h (π.injective h')
      simp [this, h]
  · intro b _ hb
    simp [sperm_apply, hb]
  · simp

theorem sperm_mulVec (π : Equiv.Perm Dir) (u : Dir → ℂ) (v : Dir → ℂ) (b : Dir) :
    (sperm π u *ᵥ v) b = u (π.symm b) * v (π.symm b) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (π.symm b)]
  · simp [sperm_apply]
  · intro a _ ha
    have : ¬ b = π a := fun h => ha (by rw [h]; simp)
    simp [sperm_apply, this]
  · simp

/-- The phases of the point symmetry `σ` at the momentum `q`. -/
def phs (σ : PointSym) (q : Dir → ℝ) (a : Dir) : ℂ := ((Lib.LatticeSym.sg σ (0, a) : ℝ) : ℂ) * ewave (Lib.LatticeSym.ap σ q) (Lib.Resolvent.fl σ (σ.1 a))

/-- The matrix of the point symmetry `σ` at the momentum `q`. -/
def Pm (σ : PointSym) (q : Dir → ℝ) : Matrix Dir Dir ℂ := sperm σ.1 (phs σ q)

theorem phs_unit (σ : PointSym) (q : Dir → ℝ) (a : Dir) : phs σ q a * star (phs σ q a) = 1 := by
  unfold phs
  rw [star_mul', mul_mul_mul_comm, Lib.Torus.ewave_mul_star, mul_one, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Lib.LatticeSym.sg_sq]
  simp

theorem Pm_mul_ct (σ : PointSym) (q : Dir → ℝ) : Pm σ q * (Pm σ q)ᴴ = 1 :=
  sperm_mul_ct _ _ (phs_unit σ q)

theorem ct_mul_Pm (σ : PointSym) (q : Dir → ℝ) : (Pm σ q)ᴴ * Pm σ q = 1 :=
  ct_mul_sperm _ _ (phs_unit σ q)

/-- **Symbols of invariant kernels**: `Ŷ(q) = Pm(q)ᴴ Ŷ(σq) Pm(q)`. -/
theorem symbol_cov {Y : Kern} (hY : Y.TransInv) (hS : Y.SymInv) (σ : PointSym) (q : Dir → ℝ) :
    Y.symbolK q = (Pm σ q)ᴴ * Y.symbolK (Lib.LatticeSym.ap σ q) * Pm σ q := by
  ext i i'
  unfold Pm
  rw [ct_sperm_mul_mul]
  conv_lhs => rw [← hS σ]
  rw [Lib.Torus.symbolK_pull σ Y hY]
  unfold phs
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Lib.SUChart.star_ewave,
    sub_eq_add_neg, ewave_add]
  push_cast
  ring

/-- The same, solved for `Ŷ(σq)`. -/
theorem symbol_cov' {Y : Kern} (hY : Y.TransInv) (hS : Y.SymInv) (σ : PointSym) (q : Dir → ℝ) :
    Y.symbolK (Lib.LatticeSym.ap σ q) = Pm σ q * Y.symbolK q * (Pm σ q)ᴴ := by
  rw [symbol_cov hY hS σ q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Pm_mul_ct, Matrix.one_mul,
    Matrix.mul_assoc, Pm_mul_ct, Matrix.mul_one]

end YMFlow.M2.Proofs.ScalingAll
