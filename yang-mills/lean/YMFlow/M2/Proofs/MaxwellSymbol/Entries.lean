module

public import YMFlow.M2.Proofs.MaxwellSymbol.Per
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import YMFlow.Lib.Misc.Misc11

/-!
# The entries of `Ĝ_m`, `Ĝ^r_m`, `Ĝ^s_m` and the functions `ȟ_i²`

The entries of `t_{j,z}` and the denominators `D_z` are entire (finite sums of exponentials), so the
entries of `Ĝ_m`, `Ĝ^r_m`, `Ĝ^s_m` are smooth where their denominators do not vanish. `ȟ_i² = 2 - 2cos`,
`|ȟ_i²| ≤ 8` for `|Im| ≤ 1`, `|ȟ_i² - z_i²| ≤ |z_i|⁴/9` for `|z_i| ≤ 1`. The complex extensions `IG`, `IGs`,
`IGr` of `𝓘_m` and of its two parts.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Matrix

namespace YMFlow.M2.Proofs.MaxwellSymbol

open YMFlow YMFlow.M2.MaxwellSymbol

/-! ## Smoothness -/

theorem contDiff_sigmaA (ℓ : ℕ) (z : ℤ) {n : WithTop ℕ∞} : ContDiff ℂ n (sigmaA ℓ z) := by
  unfold sigmaA dirichletAvg
  fun_prop

theorem contDiff_tjz_entry (b r j : ℕ) (z : Pt ℤ) (i i' : Dir) {n : WithTop ℕ∞} :
    ContDiff ℂ n fun k => tjz b r j z k i i' := by
  unfold tjz
  by_cases h : i = i'
  · subst h
    simp only [diagonal_apply_eq]
    have hs : ∀ α, ContDiff ℂ n fun k : Dir → ℂ => sigmaA (b ^ j) (z α) (k α) := fun α =>
      (contDiff_sigmaA _ _).comp (contDiff_apply ℂ ℂ α)
    exact (contDiff_const.mul ((hs i).pow 2)).mul (contDiff_prod fun α _ => (hs α).pow _)
  · simp only [diagonal_apply_ne _ h]
    exact contDiff_const

theorem contDiff_Dz (b m : ℕ) (z : Pt ℤ) {n : WithTop ℕ∞} : ContDiff ℂ n (Dz b m z) := by
  unfold Dz
  fun_prop

theorem Greg_apply (b r m : ℕ) (k : Dir → ℂ) (i i' : Dir) :
    Greg b r m k i i' = (∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ j), tjz b r j z k i i') +
      ∑ z ∈ (centredCube (b ^ m)).erase 0, (Dz b m z k)⁻¹ * tjz b r m z k i i' := by
  simp [Greg, Matrix.sum_apply]

theorem Ghat_apply (b r m : ℕ) (k : Dir → ℂ) (i i' : Dir) :
    Ghat b r m k i i' = (∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ j), tjz b r j z k i i') +
      ∑ z ∈ centredCube (b ^ m), (Dz b m z k)⁻¹ * tjz b r m z k i i' := by
  simp [Ghat, Matrix.sum_apply]

theorem Gsing_apply (b r m : ℕ) (k : Dir → ℂ) (i i' : Dir) :
    Gsing b r m k i i' = (Dz b m 0 k)⁻¹ * tjz b r m 0 k i i' := by
  simp [Gsing]

private lemma contDiffAt_fixed (b r m : ℕ) (i i' : Dir) (w : Dir → ℂ) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun k => ∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ j), tjz b r j z k i i') w :=
  ContDiffAt.sum fun j _ => ContDiffAt.sum fun z _ => (contDiff_tjz_entry b r j z i i').contDiffAt

theorem contDiffAt_Greg {b r m : ℕ} {w : Dir → ℂ} (i i' : Dir) {n : WithTop ℕ∞}
    (hz : ∀ z ∈ centredCube (b ^ m), z ≠ 0 → Dz b m z w ≠ 0) :
    ContDiffAt ℂ n (fun k => Greg b r m k i i') w := by
  simp_rw [Greg_apply]
  refine (contDiffAt_fixed b r m i i' w).add (ContDiffAt.sum fun z hz' => ?_)
  obtain ⟨h0, hz'⟩ := Finset.mem_erase.1 hz'
  exact ((contDiff_Dz b m z).contDiffAt.inv (hz z hz' h0)).mul
    (contDiff_tjz_entry b r m z i i').contDiffAt

theorem contDiffAt_Ghat {b r m : ℕ} {w : Dir → ℂ} (i i' : Dir) {n : WithTop ℕ∞}
    (hz : InDm b m w) : ContDiffAt ℂ n (fun k => Ghat b r m k i i') w := by
  simp_rw [Ghat_apply]
  refine (contDiffAt_fixed b r m i i' w).add (ContDiffAt.sum fun z hz' => ?_)
  exact ((contDiff_Dz b m z).contDiffAt.inv (hz z hz')).mul
    (contDiff_tjz_entry b r m z i i').contDiffAt

theorem contDiffAt_Gsing {b r m : ℕ} {w : Dir → ℂ} (i i' : Dir) {n : WithTop ℕ∞}
    (hz : Dz b m 0 w ≠ 0) : ContDiffAt ℂ n (fun k => Gsing b r m k i i') w := by
  simp_rw [Gsing_apply]
  exact ((contDiff_Dz b m 0).contDiffAt.inv hz).mul (contDiff_tjz_entry b r m 0 i i').contDiffAt

theorem contDiff_hcheck_sq (i : Dir) {n : WithTop ℕ∞} :
    ContDiff ℂ n fun w : Dir → ℂ => hcheck w i ^ 2 := by
  unfold hcheck
  fun_prop

/-! ## Bounds on `ȟ_i²` -/

theorem hcheck_sq (w : Dir → ℂ) (i : Dir) : hcheck w i ^ 2 = 2 - 2 * Complex.cos (w i) := by
  unfold hcheck
  have h1 := Complex.cos_two_mul (w i / 2)
  have h2 := Complex.sin_sq_add_cos_sq (w i / 2)
  rw [show 2 * (w i / 2) = w i by ring] at h1
  linear_combination 4 * h2 + 2 * h1

theorem norm_cos_le (u : ℂ) : ‖Complex.cos u‖ ≤ Real.exp |u.im| := by
  have h := Complex.two_cos u
  have e1 : ‖Complex.exp (u * Complex.I)‖ ≤ Real.exp |u.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs _
  have e2 : ‖Complex.exp (-u * Complex.I)‖ ≤ Real.exp |u.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_sub, neg_neg]
    exact le_abs_self _
  have : ‖2 * Complex.cos u‖ ≤ 2 * Real.exp |u.im| := by
    rw [h]
    exact (norm_add_le _ _).trans (by linarith)
  rw [norm_mul, Complex.norm_two] at this
  linarith

/-- `|ȟ_i²| ≤ 8` where `|Im w_i| ≤ 1`. -/
theorem norm_hcheck_sq_le (w : Dir → ℂ) (i : Dir) (h : |(w i).im| ≤ 1) :
    ‖hcheck w i ^ 2‖ ≤ 8 := by
  rw [hcheck_sq]
  have h1 := norm_cos_le (w i)
  have h2 : Real.exp |(w i).im| ≤ Real.exp 1 := Real.exp_le_exp.2 h
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc ‖2 - 2 * Complex.cos (w i)‖ ≤ ‖(2 : ℂ)‖ + ‖2 * Complex.cos (w i)‖ := norm_sub_le _ _
    _ ≤ 8 := by
      rw [norm_mul, Complex.norm_two]
      linarith

/-- `|ȟ_i² - w_i²| ≤ |w_i|⁴/9` and `|ȟ_i²| ≤ 2|w_i|²` for `|w_i| ≤ 1`. -/
theorem hcheck_sq_close (w : Dir → ℂ) (i : Dir) (h : ‖w i‖ ≤ 1) :
    ‖hcheck w i ^ 2 - w i ^ 2‖ ≤ ‖w i‖ ^ 4 / 9 ∧ ‖hcheck w i ^ 2‖ ≤ 2 * ‖w i‖ ^ 2 := by
  have hc := Complex.cos_bound h
  have e : hcheck w i ^ 2 - w i ^ 2 = -2 * (Complex.cos (w i) - (1 - w i ^ 2 / 2)) := by
    rw [hcheck_sq]; ring
  have h1 : ‖hcheck w i ^ 2 - w i ^ 2‖ ≤ ‖w i‖ ^ 4 / 9 := by
    rw [e, norm_mul, norm_neg, Complex.norm_two]
    have : 0 ≤ ‖w i‖ ^ 4 := by positivity
    linarith
  refine ⟨h1, ?_⟩
  have h2 : ‖w i ^ 2‖ = ‖w i‖ ^ 2 := norm_pow _ _
  have h3 : ‖w i‖ ^ 4 ≤ ‖w i‖ ^ 2 := by
    have : ‖w i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w i)]
    nlinarith [sq_nonneg (‖w i‖)]
  calc ‖hcheck w i ^ 2‖ = ‖(hcheck w i ^ 2 - w i ^ 2) + w i ^ 2‖ := by ring_nf
    _ ≤ ‖hcheck w i ^ 2 - w i ^ 2‖ + ‖w i ^ 2‖ := norm_add_le _ _
    _ ≤ 2 * ‖w i‖ ^ 2 := by
      have h4 : 0 ≤ ‖w i‖ ^ 2 := by positivity
      rw [h2]; linarith

/-! ## The complex extensions -/

/-- `𝓘_m(z) = ȟ_2²(Ĝ_m)_{11} + ȟ_1²(Ĝ_m)_{22}` for complex `z`. -/
def IG (b r m : ℕ) (z : Dir → ℂ) : ℂ :=
  hcheck z 1 ^ 2 * Ghat b r m z 0 0 + hcheck z 0 ^ 2 * Ghat b r m z 1 1

/-- The singular part, with `Ĝ^s_m`. -/
def IGs (b r m : ℕ) (z : Dir → ℂ) : ℂ :=
  hcheck z 1 ^ 2 * Gsing b r m z 0 0 + hcheck z 0 ^ 2 * Gsing b r m z 1 1

/-- The regular part, with `Ĝ^r_m`. -/
def IGr (b r m : ℕ) (z : Dir → ℂ) : ℂ :=
  hcheck z 1 ^ 2 * Greg b r m z 0 0 + hcheck z 0 ^ 2 * Greg b r m z 1 1

theorem IG_eq {b : ℕ} (hb : 1 ≤ b) (r m : ℕ) (z : Dir → ℂ) :
    IG b r m z = IGs b r m z + IGr b r m z := by
  have h := Greg_eq b r m hb z
  have h00 : Ghat b r m z 0 0 = Gsing b r m z 0 0 + Greg b r m z 0 0 := by
    rw [h, Matrix.sub_apply]; ring
  have h11 : Ghat b r m z 1 1 = Gsing b r m z 1 1 + Greg b r m z 1 1 := by
    rw [h, Matrix.sub_apply]; ring
  unfold IG IGs IGr
  rw [h00, h11]
  ring

theorem contDiffAt_IG {b r m : ℕ} {w : Dir → ℂ} {n : WithTop ℕ∞} (hw : InDm b m w) :
    ContDiffAt ℂ n (IG b r m) w :=
  ((contDiff_hcheck_sq 1).contDiffAt.mul (contDiffAt_Ghat 0 0 hw)).add
    ((contDiff_hcheck_sq 0).contDiffAt.mul (contDiffAt_Ghat 1 1 hw))

theorem contDiffAt_IGs {b r m : ℕ} {w : Dir → ℂ} {n : WithTop ℕ∞} (hw : Dz b m 0 w ≠ 0) :
    ContDiffAt ℂ n (IGs b r m) w :=
  ((contDiff_hcheck_sq 1).contDiffAt.mul (contDiffAt_Gsing 0 0 hw)).add
    ((contDiff_hcheck_sq 0).contDiffAt.mul (contDiffAt_Gsing 1 1 hw))

theorem contDiffAt_IGr {b r m : ℕ} {w : Dir → ℂ} {n : WithTop ℕ∞}
    (hw : ∀ z ∈ centredCube (b ^ m), z ≠ 0 → Dz b m z w ≠ 0) :
    ContDiffAt ℂ n (IGr b r m) w :=
  ((contDiff_hcheck_sq 1).contDiffAt.mul (contDiffAt_Greg 0 0 hw)).add
    ((contDiff_hcheck_sq 0).contDiffAt.mul (contDiffAt_Greg 1 1 hw))

/-- `|ȟ_2²G_{11} + ȟ_1²G_{22}| ≤ 16 |G|` where `|Im w_0|, |Im w_1| ≤ 1`. -/
theorem norm_hG_le (w : Dir → ℂ) (G : Matrix Dir Dir ℂ) (h0 : |(w 0).im| ≤ 1)
    (h1 : |(w 1).im| ≤ 1) :
    ‖hcheck w 1 ^ 2 * G 0 0 + hcheck w 0 ^ 2 * G 1 1‖ ≤ 16 * mnorm G := by
  have a := norm_hcheck_sq_le w 1 h1
  have c := norm_hcheck_sq_le w 0 h0
  have e0 := Lib.Misc.norm_entry_le_mnorm G 0 0
  have e1 := Lib.Misc.norm_entry_le_mnorm G 1 1
  calc ‖hcheck w 1 ^ 2 * G 0 0 + hcheck w 0 ^ 2 * G 1 1‖ ≤
      ‖hcheck w 1 ^ 2‖ * ‖G 0 0‖ + ‖hcheck w 0 ^ 2‖ * ‖G 1 1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ 8 * mnorm G + 8 * mnorm G := by gcongr
    _ = 16 * mnorm G := by ring

end YMFlow.M2.Proofs.MaxwellSymbol
