module

public import YMFlow.M3.Proofs.TablePoint.Calc
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
public import YMFlow.Lib.Laplace.Laplace03

/-!
# x.table.point, helper: lines that are polynomials in `𝔷`

`IsZp X t F c`: on `U0`, `F = κ•Σ_{n<5} c_n•𝔷ⁿ` (`κ = (4π²)⁻¹`). Then `∂_iF = κ•Σ ∂_i c_n•𝔷ⁿ` (the chain rule along
`s ↦ y + s e_i`), and `D^{(1)}_i`, `D^{(2)}_i` multiply by `𝔷` and shift the coefficients (`c₄ = 0`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow Filter Topology

variable {N : ℕ}

/-- On `U0`, `F = κ•Σ_{n<5} c_n•𝔷ⁿ`. -/
def IsZp (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N) (c : ℕ → (Dir → ℝ) → ℝ) : Prop :=
  ∀ y ∈ U0, F y = Lib.Laplace.kap • ∑ n ∈ Finset.range 5, c n y • zfrak X t ^ n

/-- The coefficient of `𝔷ⁿ` after a multiplication by `𝔷`. -/
def shf (c : ℕ → (Dir → ℝ) → ℝ) : ℕ → (Dir → ℝ) → ℝ
  | 0 => fun _ => 0
  | n + 1 => c n

variable {X : Lie N} {t : ℝ} {F : (Dir → ℝ) → LieEnd N} {c : ℕ → (Dir → ℝ) → ℝ} {y : Dir → ℝ}

theorem hasDerivAt_line {n : ℕ} (hc : Sm (c n)) (hy : y ∈ U0) (i : Dir) :
    HasDerivAt (fun s : ℝ => c n (y + s • Pi.single i 1)) (Dd (Pi.single i 1) (c n) y) 0 := by
  have hl : HasDerivAt (fun s : ℝ => y + s • (Pi.single i 1 : Dir → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Dir → ℝ)).const_add y
  exact (hc.diff hy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem posDeriv_zp (hF : IsZp X t F c) (hc : ∀ n, Sm (c n)) (hy : y ∈ U0) (i : Dir) :
    posDeriv F i y = Lib.Laplace.kap • ∑ n ∈ Finset.range 5, Dd (Pi.single i 1) (c n) y • zfrak X t ^ n := by
  ext a b
  simp only [posDeriv]
  have hcont : Continuous (fun s : ℝ => y + s • (Pi.single i 1 : Dir → ℝ)) := by fun_prop
  have hU : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • (Pi.single i 1 : Dir → ℝ) ∈ U0 :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_U0.mem_nhds hy)
  have hev : (fun s : ℝ => F (y + s • Pi.single i 1) a b) =ᶠ[𝓝 0]
      fun s => Lib.Laplace.kap * ∑ n ∈ Finset.range 5, c n (y + s • Pi.single i 1) * (zfrak X t ^ n) a b := by
    filter_upwards [hU] with s hs
    rw [hF _ hs]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  rw [hev.deriv_eq]
  have hd := (HasDerivAt.fun_sum (u := Finset.range 5)
    (fun n _ => (hasDerivAt_line (hc n) hy i).mul_const ((zfrak X t ^ n) a b))).const_mul Lib.Laplace.kap
  rw [hd.deriv]
  simp [Matrix.sum_apply, Matrix.smul_apply]

theorem zmul_zp (hF : IsZp X t F c) (h4 : c 4 y = 0) (hy : y ∈ U0) :
    zfrak X t * F y = Lib.Laplace.kap • ∑ n ∈ Finset.range 5, shf c n y • zfrak X t ^ n := by
  rw [hF y hy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, shf, h4, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_smul, zero_smul, add_zero]
  simp only [← pow_succ']

theorem Dop1_zp (hF : IsZp X t F c) (hc : ∀ n, Sm (c n)) (h4 : c 4 y = 0) (hy : y ∈ U0) (i : Dir) :
    Dop1 X t F i y = Lib.Laplace.kap • ∑ n ∈ Finset.range 5,
      (Dd (Pi.single i 1) (c n) y - (1 / 2 : ℝ) * perpV y i * shf c n y) • zfrak X t ^ n := by
  rw [Dop1, posDeriv_zp hF hc hy, zmul_zp hF h4 hy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  module

theorem Dop2_zp (hF : IsZp X t F c) (hc : ∀ n, Sm (c n)) (h4 : c 4 y = 0) (hy : y ∈ U0) (i : Dir) :
    Dop2 X t F i y = Lib.Laplace.kap • ∑ n ∈ Finset.range 5,
      (-Dd (Pi.single i 1) (c n) y - (1 / 2 : ℝ) * perpV y i * shf c n y) • zfrak X t ^ n := by
  rw [Dop2, posDeriv_zp hF hc hy, zmul_zp hF h4 hy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  module

/-- The coefficients of `D^{(2)}_kF`. -/
def d2c (c : ℕ → (Dir → ℝ) → ℝ) (k : Dir) (n : ℕ) (y : Dir → ℝ) : ℝ :=
  -Dd (Pi.single k 1) (c n) y - (1 / 2 : ℝ) * perpV y k * shf c n y

theorem Dop2_isZp (hF : IsZp X t F c) (hc : ∀ n, Sm (c n)) (h4 : ∀ y ∈ U0, c 4 y = 0) (k : Dir) :
    IsZp X t (fun y => Dop2 X t F k y) (d2c c k) :=
  fun y hy => Dop2_zp hF hc (h4 y hy) hy k

end YMFlow.M3.Proofs.TablePoint
