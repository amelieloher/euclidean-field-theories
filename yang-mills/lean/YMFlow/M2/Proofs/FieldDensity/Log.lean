module

public import YMFlow.Defs.Group
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Misc.XU1

/-!
# A smooth local logarithm of `SU(N)` (x.fielddensity, helper)

`logMat` is Mathlib's local inverse of `exp` at `0` on the `N × N` matrices (inverse function theorem). For
`V ∈ SU(N)` near `1`, `logMat V` lies in the Lie algebra: `exp((log V)*) = V* = V⁻¹ = exp(-log V)` gives
`(log V)* = -log V`, and `det V = exp(tr log V) = 1` gives `tr log V = 0` for `log V` small. With `π` a
continuous linear left inverse of `Lie.mat`, `logL = π ∘ logMat` is `C^∞` at `1` and `exp (logL V) = V`
near `1` in `SU(N)`. No fact on `SU(N)` is assumed (the statement has no hypothesis).
-/

public section

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.FieldDensity

variable {N : ℕ}

/-- The projection `Mat → 𝔰𝔲(N)`, a left inverse of `Lie.mat`. -/
@[expose] noncomputable def projL (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Lie N :=
  Classical.choose (Lib.Misc.exists_proj_Lowest N)

theorem projL_mat (Y : Lie N) : projL N Y.mat = Y := Classical.choose_spec (Lib.Misc.exists_proj_Lowest N) Y

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_exp_refl :
    HasFDerivAt (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ) 0 := by
  have h := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)
  rw [ContinuousLinearEquiv.coe_refl]
  exact h

/-- The local inverse of `exp` at `0` on the matrices. -/
@[expose] noncomputable def logMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
  (Lib.SUChart.contDiff_exp_mat_Lowest (N := N)).contDiffAt.localInverse hasFDerivAt_exp_refl Lib.SUChart.exp_top_ne

theorem logMat_eq : logMat N = (Lib.Misc.hasStrictFDerivAt_expM (N := N)).localInverse _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem logMat_exp : ∀ᶠ X in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), logMat N (exp X) = X := by
  rw [logMat_eq]
  exact (Lib.Misc.hasStrictFDerivAt_expM (N := N)).eventually_left_inverse

set_option backward.isDefEq.respectTransparency false in
theorem exp_logMat : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), exp (logMat N V) = V := by
  rw [logMat_eq]
  have h := (Lib.Misc.hasStrictFDerivAt_expM (N := N)).eventually_right_inverse
  rwa [NormedSpace.exp_zero] at h

set_option backward.isDefEq.respectTransparency false in
theorem logMat_one : logMat N 1 = 0 := by
  rw [logMat_eq]
  have h := (Lib.Misc.hasStrictFDerivAt_expM (N := N)).localInverse_apply_image
  rwa [NormedSpace.exp_zero] at h

set_option backward.isDefEq.respectTransparency false in
theorem logMat_tendsto : Tendsto (logMat N) (𝓝 1) (𝓝 0) := by
  rw [logMat_eq]
  have h := (Lib.Misc.hasStrictFDerivAt_expM (N := N)).localInverse_tendsto
  rwa [NormedSpace.exp_zero] at h

set_option backward.isDefEq.respectTransparency false in
theorem logMat_smooth : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logMat N) 1 := by
  have h := (Lib.SUChart.contDiff_exp_mat_Lowest (N := N)).contDiffAt.to_localInverse hasFDerivAt_exp_refl Lib.SUChart.exp_top_ne
  rwa [NormedSpace.exp_zero] at h

/-! ## The logarithm of a special unitary matrix near `1` lies in the Lie algebra -/

theorem star_eq_inv_of_unitary {V : Matrix (Fin N) (Fin N) ℂ}
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) : star V = V⁻¹ := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp hV).1
  have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem h
  exact (Matrix.inv_eq_right_inv h1).symm

set_option backward.isDefEq.respectTransparency false in
/-- `det (exp Z) = exp (tr Z)`, from the traceless case (Core `det_exp_smul`). -/
theorem det_exp_eq (Z : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp Z).det = Complex.exp Z.trace := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [Matrix.trace]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set c : ℂ := Z.trace / N with hc
  set Z0 : Matrix (Fin N) (Fin N) ℂ := Z - c • 1 with hZ0
  have htr : Z0.trace = 0 := by
    simp only [hZ0, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hc]
    field_simp
    ring
  have hcomm : Commute Z0 (c • 1) := (Commute.one_right Z0).smul_right c
  have hsplit : NormedSpace.exp Z =
      NormedSpace.exp Z0 * NormedSpace.exp (c • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, hZ0, sub_add_cancel]
  have hdiag : c • (1 : Matrix (Fin N) (Fin N) ℂ) = diagonal fun _ => c := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hscal : (NormedSpace.exp (c • (1 : Matrix (Fin N) (Fin N) ℂ))).det = Complex.exp c ^ N := by
    rw [hdiag, Matrix.exp_diagonal, det_diagonal]
    simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have h0 : (NormedSpace.exp Z0).det = 1 := by
    simpa using det_exp_smul Z0 htr 1
  rw [hsplit, det_mul, h0, hscal, one_mul, ← Complex.exp_nat_mul, hc]
  congr 1
  field_simp

/-- A complex number `w` with `exp w = 1` and `|w| < 2π` is `0`. -/
theorem eq_zero_of_exp_eq_one {w : ℂ} (h : Complex.exp w = 1) (hw : ‖w‖ < 2 * Real.pi) : w = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have h2 : ‖w‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      simp
    have hpi := Real.pi_pos
    nlinarith
  rw [hn, hn0]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem continuous_star_mat :
    Continuous (star : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := continuous_star

set_option backward.isDefEq.respectTransparency false in
theorem continuous_trace_mat :
    Continuous (fun Z : Matrix (Fin N) (Fin N) ℂ => Z.trace) :=
  (Matrix.traceLinearMap (Fin N) ℂ ℂ).continuous_of_finiteDimensional

set_option backward.isDefEq.respectTransparency false in
/-- Near `1`, the logarithm of a special unitary matrix lies in the Lie algebra. -/
theorem logMat_mem :
    ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ →
      logMat N V ∈ lieSub N := by
  have hL := logMat_tendsto (N := N)
  have h1 : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), logMat N (exp (logMat N V)) = logMat N V :=
    hL.eventually logMat_exp
  have h2 : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), logMat N (exp (star (logMat N V))) =
      star (logMat N V) := by
    have ht : Tendsto (fun V => star (logMat N V)) (𝓝 1) (𝓝 0) := by
      have := ((continuous_star_mat (N := N)).tendsto 0).comp hL
      rw [star_zero] at this
      exact this
    exact ht.eventually logMat_exp
  have h3 : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), logMat N (exp (-logMat N V)) =
      -logMat N V := by
    have ht : Tendsto (fun V => -logMat N V) (𝓝 1) (𝓝 0) := by
      have := ((continuous_neg (G := Matrix (Fin N) (Fin N) ℂ)).tendsto 0).comp hL
      rw [neg_zero] at this
      exact this
    exact ht.eventually logMat_exp
  have h4 : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), ‖(logMat N V).trace‖ < 2 * Real.pi := by
    have ht : Tendsto (fun V => (logMat N V).trace) (𝓝 1) (𝓝 0) := by
      have := ((continuous_trace_mat (N := N)).tendsto 0).comp hL
      rw [trace_zero] at this
      exact this
    have hpi : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; linarith
    exact (ht.eventually (Metric.ball_mem_nhds 0 hpi)).mono fun V hV => by simpa using hV
  filter_upwards [exp_logMat (N := N), h2, h3, h4] with V he hs hn ht hV
  set Z := logMat N V
  refine ⟨?_, ?_⟩
  · have hst : exp (star Z) = exp (-Z) := by
      calc exp (star Z) = star (exp Z) := Matrix.exp_conjTranspose Z
        _ = V⁻¹ := by rw [he]; exact star_eq_inv_of_unitary hV
        _ = (exp Z)⁻¹ := by rw [he]
        _ = exp (-Z) := (Matrix.exp_neg Z).symm
    rw [← hs, hst, hn]
  · apply eq_zero_of_exp_eq_one _ ht
    rw [← det_exp_eq, he]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp hV).2

/-! ## The logarithm with values in the Lie algebra -/

/-- `log V ∈ 𝔰𝔲(N)`, defined for every matrix; the logarithm for `V ∈ SU(N)` near `1`. -/
@[expose] noncomputable def logL (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) : Lie N :=
  projL N (logMat N V)

theorem logL_one : logL N 1 = 0 := by
  simp [logL, logMat_one]

theorem logL_smooth : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logL N) 1 :=
  (projL N).contDiff.contDiffAt.comp 1 logMat_smooth

set_option backward.isDefEq.respectTransparency false in
/-- Near `1` in `SU(N)`, `exp (log V) = V`. -/
theorem expSU_logL_eventually :
    ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), ∀ hV : V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (logL N V) = ⟨V, hV⟩ := by
  filter_upwards [exp_logMat (N := N), logMat_mem (N := N)] with V he hm hV
  have hmat : (logL N V).mat = logMat N V := by
    let Y : Lie N := (⟨logMat N V, hm hV⟩ : ↥(lieSub N))
    have hY : Y.mat = logMat N V := rfl
    have := projL_mat Y
    unfold logL
    rw [← hY, this]
  apply Subtype.ext
  show exp (logL N V).mat = V
  rw [hmat, he]

/-- `exp ∘ log ∘ P = P` near `p` for a map `P` into `SU(N)`, continuous at `p` with `P p = 1`. -/
theorem expSU_logL {E : Type} [TopologicalSpace E] {P : E → SU N} {p : E}
    (hP : ContinuousAt (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) p) (h1 : P p = 1) :
    ∀ᶠ z in 𝓝 p, expSU (logL N (P z : Matrix (Fin N) (Fin N) ℂ)) = P z := by
  have ht : Tendsto (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) (𝓝 p) (𝓝 1) := by
    have := hP.tendsto
    rwa [h1] at this
  filter_upwards [ht.eventually expSU_logL_eventually] with z hz
  exact hz (P z).2

set_option backward.isDefEq.respectTransparency false in
/-- `log (exp X) = X` for `X` near `0` in the Lie algebra. -/
theorem logL_expSU : ∀ᶠ X in 𝓝 (0 : Lie N), logL N (expSU X : Matrix (Fin N) (Fin N) ℂ) = X := by
  have ht : Tendsto (fun X : Lie N => X.mat) (𝓝 0) (𝓝 0) := by
    have := (Lib.Haar.continuous_mat (N := N)).tendsto 0
    have h0 : (0 : Lie N).mat = 0 := rfl
    rw [h0] at this
    exact this
  filter_upwards [ht.eventually logMat_exp] with X hX
  show projL N (logMat N (exp X.mat)) = X
  rw [hX, projL_mat]

set_option backward.isDefEq.respectTransparency false in
/-- `D log(1)[Y] = Y` on the Lie algebra. -/
theorem fderiv_logL_one (Y : Lie N) : fderiv ℝ (logL N) 1 Y.mat = Y := by
  have hd : HasFDerivAt (logMat N) (fderiv ℝ (logMat N) 1) (exp (0 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [NormedSpace.exp_zero]
    exact (logMat_smooth.differentiableAt (by simp)).hasFDerivAt
  have h3 := hd.comp 0 (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ))
  have h4 : HasFDerivAt (logMat N ∘ exp) (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) ℂ)) 0 :=
    (hasFDerivAt_id (0 : Matrix (Fin N) (Fin N) ℂ)).congr_of_eventuallyEq logMat_exp
  have hid : fderiv ℝ (logMat N) 1 Y.mat = Y.mat := by
    have := congrArg (fun L => L Y.mat) (h3.unique h4)
    simpa using this
  have hc : HasFDerivAt (logL N) ((projL N).comp (fderiv ℝ (logMat N) 1)) 1 :=
    (projL N).hasFDerivAt.comp 1 (logMat_smooth.differentiableAt (by simp)).hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hid, projL_mat]

end YMFlow.M2.Proofs.FieldDensity
