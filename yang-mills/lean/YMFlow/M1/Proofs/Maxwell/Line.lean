module

public import YMFlow.M1.Proofs.Maxwell.Fubini
public import YMFlow.M1.Proofs.Maxwell.Gauss
public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import YMFlow.Lib.Gaussian.Gaussian07
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus01

/-!
# The functions of Steps 3-4 of Statement 4.18 on complex lines `w ↦ (y₀, y₁, y₂, w)`

`Gz = a₁ Ĝ₀₀ + a₀ Ĝ₁₁` (the integrand `I_m`), `Rz` (its regular part), `Sz = (a₁ L₀₀ + a₀ L₁₁)/𝒫_m`
(`L = ℓ_m² t_{m,0}`, the singular part), `Qz = (z₀²+z₁²)/q`, `Mz = Qz e^{-q}` (the model), as functions of
`z ∈ ℂ⁴` with real parameters `a₀, a₁` (the values of `|h₀|², |h₁|²`, which do not depend on `k₃`).
The entire functions are copied from the helper `Analytic/Holo.lean` of Statement 4.11.
-/

@[expose] public section

noncomputable section

open Matrix Set Metric

namespace YMFlow.M1.Maxwell

open YMFlow

/-! ## Entire functions (as in `Analytic/Holo.lean`) -/

theorem differentiable_tjz (b r j : ℕ) (z : Pt ℤ) (i i' : Dir) :
    Differentiable ℂ (fun k => tjz b r j z k i i') := by
  unfold tjz
  simp only [diagonal_apply]
  by_cases h : i = i'
  · subst h
    simp only [if_true]
    have h1 : Differentiable ℂ (fun k : Dir → ℂ => sigmaA (b ^ j) (z i) (k i)) :=
      (Lib.Torus.differentiable_sigmaA _ _).comp (differentiable_apply i)
    have h2 : Differentiable ℂ (fun k : Dir → ℂ => ∏ α, sigmaA (b ^ j) (z α) (k α) ^ (2 * r)) :=
      fun x => Lib.Misc.diffAt_prod _ fun α _ =>
        (((Lib.Torus.differentiable_sigmaA _ _).comp (differentiable_apply α)).pow _) x
    exact ((differentiable_const _).mul (h1.pow 2)).mul h2
  · simp only [h, if_false]
    exact differentiable_const _

theorem differentiable_qform : Differentiable ℂ qform := by
  unfold qform
  exact Differentiable.fun_sum fun i _ => (differentiable_apply i).pow 2

/-- `Ĝ_m` is holomorphic at the points of `𝒟_m`. -/
theorem differentiableAt_Ghat (b r m : ℕ) {z : Dir → ℂ} (hz : InDm b m z) (i i' : Dir) :
    DifferentiableAt ℂ (fun k => Ghat b r m k i i') z := by
  unfold Ghat
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.add ?_ ?_
  · refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun zz _ => ?_
    exact differentiable_tjz b r j zz i i' z
  · refine DifferentiableAt.fun_sum fun zz hzz => ?_
    exact ((Lib.Misc.differentiable_Dz b m zz z).inv (hz zz hzz)).mul (differentiable_tjz b r m zz i i' z)

theorem continuous_tjz (b r j : ℕ) (z : Pt ℤ) (i i' : Dir) :
    Continuous (fun k => tjz b r j z k i i') := (differentiable_tjz b r j z i i').continuous

/-! ## The line `w ↦ (y₀, y₁, y₂, w)` -/

/-- The point `(y₀, y₁, y₂, w)` of `ℂ⁴`. -/
def zpt (y : Fin 3 → ℝ) (w : ℂ) : Dir → ℂ := Fin.snoc (α := fun _ => ℂ) (fun j => (y j : ℂ)) w

@[simp] theorem zpt_castSucc (y : Fin 3 → ℝ) (w : ℂ) (j : Fin 3) : zpt y w j.castSucc = y j := by
  simp [zpt]

theorem zpt_last (y : Fin 3 → ℝ) (w : ℂ) : zpt y w (Fin.last 3) = w :=
  Fin.snoc_last (α := fun _ => ℂ) _ _

@[simp] theorem zpt_three (y : Fin 3 → ℝ) (w : ℂ) : zpt y w 3 = w := zpt_last y w

theorem zpt_zero (y : Fin 3 → ℝ) (w : ℂ) : zpt y w 0 = y 0 := zpt_castSucc y w 0

theorem zpt_one (y : Fin 3 → ℝ) (w : ℂ) : zpt y w 1 = y 1 := zpt_castSucc y w 1

theorem zpt_two (y : Fin 3 → ℝ) (w : ℂ) : zpt y w 2 = y 2 := zpt_castSucc y w 2

theorem realK_kpt (y : Fin 3 → ℝ) (x : ℝ) : realK (Lib.Laplace.kpt y x) = zpt y x := by
  funext α
  refine Fin.lastCases ?_ (fun j => ?_) α
  · simp [realK]
  · simp [realK]

theorem zpt_eq (y : Fin 3 → ℝ) (w : ℂ) : zpt y w = zpt y 0 + w • Pi.single 3 1 := by
  funext α
  refine Fin.lastCases ?_ (fun j => ?_) α
  · simp
  · have hne : j.castSucc ≠ (3 : Dir) := (Fin.castSucc_lt_last j).ne
    simp [hne]

theorem differentiable_zpt (y : Fin 3 → ℝ) : Differentiable ℂ (zpt y) := by
  have : zpt y = fun w => zpt y 0 + w • Pi.single 3 1 := funext (zpt_eq y)
  rw [this]
  fun_prop

theorem qform_zpt (y : Fin 3 → ℝ) (w : ℂ) :
    qform (zpt y w) = ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 : ℝ) : ℂ) + w ^ 2 := by
  unfold qform
  rw [Fin.sum_univ_four, zpt_zero, zpt_one, zpt_two, zpt_three]
  push_cast
  ring

theorem qr_kpt (y : Fin 3 → ℝ) (x : ℝ) : Lib.Misc.sqn (Lib.Laplace.kpt y x) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + x ^ 2 := by
  unfold Lib.Misc.sqn
  rw [Fin.sum_univ_four, Lib.Laplace.kpt_zero, Lib.Laplace.kpt_one, Lib.Laplace.kpt_two, Lib.Laplace.kpt_three]

/-! ## Norms -/

theorem norm_kpt_le {y : Fin 3 → ℝ} {x c : ℝ} (hx : |x| ≤ c) (hy : ∀ j, |y j| ≤ c) :
    ‖Lib.Laplace.kpt y x‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg x).trans hx)).2 fun α => ?_
  rw [Real.norm_eq_abs]
  refine Fin.lastCases ?_ (fun j => ?_) α
  · rw [Lib.Laplace.kpt_last]; exact hx
  · rw [Lib.Laplace.kpt_castSucc]; exact hy j

theorem norm_zpt_le {y : Fin 3 → ℝ} {x r : ℝ} {ζ : ℂ} (hζ : ‖ζ - x‖ ≤ r) :
    ‖zpt y ζ‖ ≤ ‖Lib.Laplace.kpt y x‖ + r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hζ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
  refine Fin.lastCases ?_ (fun j => ?_) α
  · rw [zpt_last]
    calc ‖ζ‖ = ‖(x : ℂ) + (ζ - x)‖ := by ring_nf
      _ ≤ ‖(x : ℂ)‖ + ‖ζ - x‖ := norm_add_le _ _
      _ ≤ ‖Lib.Laplace.kpt y x‖ + r := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (Lib.Laplace.abs_le_norm_kpt y x) hζ
  · rw [zpt_castSucc, Complex.norm_real, Real.norm_eq_abs]
    linarith [Lib.Laplace.abs_y_le_norm_kpt y x j]

theorem sq_norm_le_qr (k : Dir → ℝ) : ‖k‖ ^ 2 ≤ Lib.Misc.sqn k := by
  have h : ‖k‖ ≤ Real.sqrt (Lib.Misc.sqn k) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun α => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun β => k β ^ 2) (fun β _ => sq_nonneg (k β))
      (Finset.mem_univ α)
  calc ‖k‖ ^ 2 ≤ Real.sqrt (Lib.Misc.sqn k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = Lib.Misc.sqn k := Real.sq_sqrt (Lib.Misc.sqn_nonneg k)

theorem qr_le (k : Dir → ℝ) : Lib.Misc.sqn k ≤ 4 * ‖k‖ ^ 2 := by
  unfold Lib.Misc.sqn
  have h : ∀ α, k α ^ 2 ≤ ‖k‖ ^ 2 := fun α => by
    have := norm_le_pi_norm k α
    rw [Real.norm_eq_abs] at this
    calc k α ^ 2 = |k α| ^ 2 := (sq_abs _).symm
      _ ≤ ‖k‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

/-! ## The functions -/

/-- `L = ℓ_m² t_{m,0}`. -/
def Lz (b r m : ℕ) (z : Dir → ℂ) : Matrix Dir Dir ℂ := ellC b m ^ 2 • tjz b r m 0 z

/-- `a₁ L₀₀ + a₀ L₁₁`. -/
def Nz (b r m : ℕ) (a0 a1 : ℝ) (z : Dir → ℂ) : ℂ := (a1 : ℂ) * Lz b r m z 0 0 + (a0 : ℂ) * Lz b r m z 1 1

/-- The singular part `S = (a₁ L₀₀ + a₀ L₁₁)/𝒫_m`. -/
def Sz (b r m : ℕ) (a0 a1 : ℝ) (z : Dir → ℂ) : ℂ := Nz b r m a0 a1 z / Pm b m z

/-- `I_m = a₁ Ĝ₀₀ + a₀ Ĝ₁₁`. -/
def Gz (b r m : ℕ) (a0 a1 : ℝ) (z : Dir → ℂ) : ℂ :=
  (a1 : ℂ) * Ghat b r m z 0 0 + (a0 : ℂ) * Ghat b r m z 1 1

/-- The regular part `a₁ (Ĝ^r)₀₀ + a₀ (Ĝ^r)₁₁`. -/
def Rz (b r m : ℕ) (a0 a1 : ℝ) (z : Dir → ℂ) : ℂ :=
  (a1 : ℂ) * Greg b r m z 0 0 + (a0 : ℂ) * Greg b r m z 1 1

/-- `Q = (z₀² + z₁²)/q`. -/
def Qz (z : Dir → ℂ) : ℂ := (z 0 ^ 2 + z 1 ^ 2) / qform z

/-- The model `Q e^{-q}`. -/
def Mz (z : Dir → ℂ) : ℂ := Qz z * Complex.exp (-qform z)

theorem Gz_eq (b r m : ℕ) (hb : 1 ≤ b) (a0 a1 : ℝ) (z : Dir → ℂ) :
    Gz b r m a0 a1 z = Rz b r m a0 a1 z + Sz b r m a0 a1 z := by
  have hl : ellC b m ≠ 0 := by
    unfold ellC
    exact Nat.cast_ne_zero.2 (pow_pos (by omega) m).ne'
  have hG : Ghat b r m z = Greg b r m z + Gsing b r m z := by
    rw [Greg_eq b r m hb]; abel
  have h : ∀ i, Ghat b r m z i i = Greg b r m z i i + Lz b r m z i i / Pm b m z := by
    intro i
    rw [hG, Matrix.add_apply]
    congr 1
    unfold Gsing Lz Pm
    simp only [Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_ne (Dz b m 0 z) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold Gz Rz Sz Nz
  rw [h 0, h 1]
  ring

theorem Mz_zpt (y : Fin 3 → ℝ) (x : ℝ) : Mz (zpt y x) = (Lib.Gaussian.Imod (Lib.Laplace.kpt y x) : ℂ) := by
  unfold Mz Qz Lib.Gaussian.Imod
  rw [← realK_kpt]
  have hq : qform (realK (Lib.Laplace.kpt y x)) = (Lib.Misc.sqn (Lib.Laplace.kpt y x) : ℂ) := by
    unfold qform Lib.Misc.sqn realK
    push_cast
    rfl
  rw [hq]
  simp only [realK]
  push_cast
  ring

/-- `|h_i(k)|²` depends only on `k_i`. -/
def hsqc (t : ℝ) : ℝ := Complex.normSq (Complex.exp (Complex.I * t) - 1)

theorem differentiableAt_Sz (b r m : ℕ) (a0 a1 : ℝ) {z : Dir → ℂ} (hz : Pm b m z ≠ 0) :
    DifferentiableAt ℂ (Sz b r m a0 a1) z := by
  unfold Sz Nz Lz
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  refine DifferentiableAt.mul ?_ ((Lib.Misc.differentiable_Pm b m z).inv hz)
  exact ((differentiableAt_const _).mul ((differentiableAt_const _).mul
    (differentiable_tjz b r m 0 0 0 z))).add ((differentiableAt_const _).mul
    ((differentiableAt_const _).mul (differentiable_tjz b r m 0 1 1 z)))

theorem differentiableAt_Qz {z : Dir → ℂ} (hz : qform z ≠ 0) : DifferentiableAt ℂ Qz z := by
  unfold Qz
  simp only [div_eq_mul_inv]
  refine DifferentiableAt.mul ?_ ((differentiable_qform z).inv hz)
  exact ((differentiable_apply 0 z).pow 2).add ((differentiable_apply 1 z).pow 2)

theorem differentiableAt_Mz {z : Dir → ℂ} (hz : qform z ≠ 0) : DifferentiableAt ℂ Mz z :=
  (differentiableAt_Qz hz).mul (differentiable_qform z).neg.cexp

theorem differentiableAt_Gz (b r m : ℕ) (a0 a1 : ℝ) {z : Dir → ℂ} (hz : InDm b m z) :
    DifferentiableAt ℂ (Gz b r m a0 a1) z :=
  ((differentiableAt_const _).mul (differentiableAt_Ghat b r m hz 0 0)).add
    ((differentiableAt_const _).mul (differentiableAt_Ghat b r m hz 1 1))

end YMFlow.M1.Maxwell
