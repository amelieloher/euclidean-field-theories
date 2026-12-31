module

public import YMFlow.M1.Proofs.Taylor.QSmooth
public import YMFlow.M1.Proofs.Taylor.Quad
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus06

/-!
# The functions `φ_{i,j}` of the likelihood (for Statement 6.5)

`Ψ_i(c, b) = exp(b) - q_i(exp(c))` (matrix entries); `φ_{i,(s,t,σ)}` its real and imaginary parts.
They are `C²` on the ball `|c| < δ₀/4`, vanish at `0`, and have first and second derivatives bounded on
the closed ball of radius `δ₀/8` (compactness; the constants depend on the construction only).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

/-- The space of the reduced variables `(c, b)`. -/
abbrev Wp (K : Construction N ε) : Type := Lib.Taylor.Cc K × Lie N

/-- `Ψ_i(c, b) = exp(b) - q_i(exp(c))` (entries). -/
def Psi (K : Construction N ε) (i : Dir) (w : Wp K) : Fin N → Fin N → ℂ :=
  fun s t => (expSU w.2 : Matrix (Fin N) (Fin N) ℂ) s t - Lib.Taylor.qhat K i w.1 s t

/-- The real and imaginary parts of the entries of `Ψ_i`. -/
def phi (K : Construction N ε) (i : Dir) (j : Lib.Misc.Idx N) (w : Wp K) : ℝ :=
  if j.2.2 then (Psi K i w j.1 j.2.1).im else (Psi K i w j.1 j.2.1).re

theorem phi_zero (K : Construction N ε) (i : Dir) (j : Lib.Misc.Idx N) : phi K i j 0 = 0 := by
  have h0 : (expSU (0 : Lie N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [Lib.SUChart.expSU_zero']; rfl
  unfold phi Psi
  simp only [Prod.fst_zero, Prod.snd_zero, Lib.Taylor.qhat_zero, h0, sub_self]
  split_ifs <;> simp

theorem psi_contDiffAt (K : Construction N ε) (hSU : Facts.SU.Stmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (i : Dir) {w : Wp K} (hw : ‖w.1‖ < K.δ₀ / 4) :
    ContDiffAt ℝ 2 (Psi K i) w := by
  have h1 : ContDiffAt ℝ 2 (fun w : Wp K => (fun s t => (expSU w.2 : Matrix (Fin N) (Fin N) ℂ) s t :
      Fin N → Fin N → ℂ)) w :=
    (Lib.Taylor.contDiff_expEntries.contDiffAt.comp (g := fun X : Lie N => (fun s t => (expSU X : Matrix (Fin N) (Fin N) ℂ) s t : Fin N → Fin N → ℂ))
      (f := Prod.snd) w contDiffAt_snd).of_le (WithTop.coe_le_coe.2 (by exact le_top))
  have h2 : ContDiffAt ℝ 2 (fun w : Wp K => Lib.Taylor.qhat K i w.1) w :=
    ContDiffAt.comp (g := Lib.Taylor.qhat K i) (f := Prod.fst) w (qhat_contDiffAt K hSU hEB i hw) contDiffAt_fst
  exact h1.sub h2

theorem phi_contDiffAt (K : Construction N ε) (hSU : Facts.SU.Stmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (i : Dir) (j : Lib.Misc.Idx N) {w : Wp K} (hw : ‖w.1‖ < K.δ₀ / 4) :
    ContDiffAt ℝ 2 (phi K i j) w := by
  have h := psi_contDiffAt K hSU hEB i hw
  have h1 : ContDiffAt ℝ 2 (fun w => Psi K i w j.1) w := contDiffAt_pi.1 h j.1
  have h2 : ContDiffAt ℝ 2 (fun w => Psi K i w j.1 j.2.1) w := contDiffAt_pi.1 h1 j.2.1
  unfold phi
  by_cases hb : j.2.2
  · simp only [hb, if_true]
    exact (Complex.imCLM.contDiff.contDiffAt).comp w h2
  · simp only [hb]
    exact (Complex.reCLM.contDiff.contDiffAt).comp w h2

theorem exists_bounds {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) {R : ℝ}
    (hd : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 (φ j) x) :
    ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ ∀ j, Bounded2 (φ j) R M1 M2 := by
  have hc : IsCompact (Metric.closedBall (0 : W) R) := isCompact_closedBall _ _
  have h1 : ∀ j, ∃ C, ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (φ j) x‖ ≤ C := fun j =>
    hc.exists_bound_of_continuousOn (fun x hx =>
      (((hd j x hx).fderiv_right (m := 1) (by norm_num)).continuousAt).continuousWithinAt)
  have h2 : ∀ j, ∃ C, ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (fderiv ℝ (φ j)) x‖ ≤ C := fun j =>
    hc.exists_bound_of_continuousOn (fun x hx =>
      ((((hd j x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt).continuousWithinAt)
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  refine ⟨∑ j, |C1 j|, ∑ j, |C2 j|, Finset.sum_nonneg fun j _ => abs_nonneg _,
    Finset.sum_nonneg fun j _ => abs_nonneg _, fun j x hx => ⟨?_, ?_⟩⟩
  · exact (hC1 j x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C1 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
  · exact (hC2 j x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C2 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))

theorem phi_bounds_exist (K : Construction N ε) (hSU : Facts.SU.Stmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) :
    ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ ∀ (i : Dir) (j : Lib.Misc.Idx N), Bounded2 (phi K i j) (K.δ₀ / 8) M1 M2 := by
  obtain ⟨M1, M2, h1, h2, h⟩ := exists_bounds (W := Wp K) (ι := Dir × Lib.Misc.Idx N)
    (fun p => phi K p.1 p.2) (R := K.δ₀ / 8) (fun p x hx =>
      phi_contDiffAt K hSU hEB p.1 p.2 (by
        have : ‖x.1‖ ≤ K.δ₀ / 8 := (norm_fst_le x).trans (by simpa using hx)
        linarith [K.δ₀_pos]))
  exact ⟨M1, M2, h1, h2, fun i j => h (i, j)⟩

/-- The derivative of `q̂_i` at `0` is `T̄` of the extension by zero (Axiom a.average(iv)). -/
theorem fderiv_qhat_zero (K : Construction N ε) (hSU : Facts.SU.Stmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (i : Dir) (c : Lib.Taylor.Cc K) :
    fderiv ℝ (Lib.Taylor.qhat K i) 0 c = fun s u =>
      (Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) c) ((0 : Pt ℤ), i)).mat s u := by
  have h0 : DifferentiableAt ℝ (Lib.Taylor.qhat K i) 0 :=
    (qhat_contDiffAt K hSU hEB i (by simpa using div_pos K.δ₀_pos (by norm_num : (0 : ℝ) < 4))).differentiableAt
      (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => Lib.Taylor.qhat K i (t • c)) (fderiv ℝ (Lib.Taylor.qhat K i) 0 c) 0 := by
    have hf : HasDerivAt (fun t : ℝ => t • c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
    have hl : HasFDerivAt (Lib.Taylor.qhat K i) (fderiv ℝ (Lib.Taylor.qhat K i) 0) ((fun t : ℝ => t • c) 0) := by
      simpa using h0.hasFDerivAt
    exact hl.comp_hasDerivAt (0 : ℝ) hf
  have hfun : (fun t : ℝ => Lib.Taylor.qhat K i (t • c)) = fun t : ℝ => fun s u =>
      ((K.q i (expField (t • extendZero (Lib.Taylor.XB K) c)) : SU N) : Matrix (Fin N) (Fin N) ℂ) s u := by
    funext t
    have : expMul (extendZero (Lib.Taylor.XB K) (t • c)) (1 : Field ℤ (SU N)) =
        expField (t • extendZero (Lib.Taylor.XB K) c) := by
      funext e; simp [expMul, expField, Lib.Torus.extendZero_smul_Taylor]
    unfold Lib.Taylor.qhat chartSU
    rw [this]
  rw [hfun] at hline
  exact hline.unique (K.q_deriv i (extendZero (Lib.Taylor.XB K) c))

end YMFlow.M1.Taylor
