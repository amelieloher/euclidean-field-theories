module

public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Proofs.Scaling.Pull
public import YMFlow.M1.Proofs.Scaling.Kernel
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03

/-!
# Statement 4.17 (Scaling), `YMFlow.Scaling.Stmt`

Step 1 (`Scaling.Kernel`): `Σ_f |J_m(e,f)| wt(e,f) ≤ C_4` for the weight `wt = exp(ν''max(0,|f|-|e|))`
(Statement 4.14), submultiplicative for the composition, so `J_{m,j}` has weighted norm `≤ C_4^j` and
`S_{ν''}(J^*F) ≤ C_4^{jl}`. Step 2 (`Scaling.Pull`, `Scaling.Vanish`): by Statement 4.16 (i), (ii),
`J^*F(f_1..f_l) = F(A_{f_1}, …, A_{f_l})` (`F` vanishes on a gradient of linear growth and bounded
fields, by truncation and dominated convergence). Step 3 (`Scaling.Interp`, `Scaling.Numeric`):
interpolation between the sup bound and `S_{ν''}`, with `c = ½ log b`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Scaling

open YMFlow

/-- The core of the proof, for the block parameters `p` with `3 ≤ b` and the constants of
Statements 4.14 and 4.16. -/
theorem scaling_core {N : ℕ} (p : BlockParams) (hb : 3 ≤ p.b) {c0 C0 cL CL : ℝ} (hc0 : 0 < c0)
    (hC0 : 0 < C0) (hcL : 0 < cL) (hCL : 0 < CL)
    (hJU : ∀ (m : ℕ) (e f : Link ℤ),
      |Jseq p m e f| ≤ C0 * Real.exp (-(c0 * (pdist e.1 (coarseZ p.b f.1) : ℝ))))
    (hLift : ∀ m j : ℕ, Lift.Body p cL CL m j) (l : ℕ) (hl : 1 ≤ l) (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ScalingConst N p l ν c := by
  have hb1 : 1 ≤ p.b := by omega
  have hb0 : (1 : ℝ) < p.b := by exact_mod_cast (by omega : 1 < p.b)
  have hlam : 0 < Real.log p.b := Real.log_pos hb0
  set ν'' : ℝ := min ν (c0 / 2) with hν''
  have hν''0 : 0 < ν'' := lt_min hν (by positivity)
  have hν''ν : ν'' ≤ ν := min_le_left _ _
  have hν''c : ν'' ≤ c0 / 2 := min_le_right _ _
  -- Step 1: the constant `C4`
  have hT1 := Lib.Series.tsum_pt_exp_ne_top (κ := c0 / 2) (by positivity)
  set Q : ℝ≥0∞ := ENNReal.ofReal C0 *
    (4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-((c0 / 2) * (pdist x 0 : ℝ))))) with hQ
  have hQtop : Q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) hT1)
  set C4 : ℝ := max 1 Q.toReal with hC4
  have hC41 : 1 ≤ C4 := le_max_left _ _
  have hQC4 : Q ≤ ENNReal.ofReal C4 := by
    rw [← ENNReal.ofReal_toReal hQtop]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hkw1 : ∀ (m : ℕ) (g : Link ℤ), Lib.Resolvent.kw ν'' (Jseq p m) g ≤ ENNReal.ofReal C4 := fun m g =>
    (kw_Jseq_le hb1 m hν''0.le hν''c hC0.le (hJU m) g).trans hQC4
  have hkw : ∀ (m j : ℕ) (e : Link ℤ), Lib.Resolvent.kw ν'' (Jmulti p m j) e ≤ ENNReal.ofReal C4 ^ j :=
    fun m j e => kw_Jmulti hν''0.le p _ hkw1 m j e
  -- Step 3: the exponent
  obtain ⟨θ, hθ0, hθ4, hθL⟩ := Lib.Misc.exists_theta hlam (Real.log_nonneg hC41)
  have hν'0 : 0 < ν'' * θ / 2 := by positivity
  have hTn := Lib.Series.tsum_tuple_exp_ne_top (l := l) hl hν'0
  set Tn : ℝ≥0∞ := ∑' fs : Fin l → Link ℤ,
    ENNReal.ofReal (Real.exp (-((ν'' * θ / 2) * (tupleRadius fs : ℝ)))) with hTn_def
  set K1 : ℝ := Real.exp (l * max 0 (Real.log CL)) with hK1
  have hK1pos : 0 < K1 := Real.exp_pos _
  set C : ℝ := CL ^ l + K1 * Tn.toReal with hCdef
  refine ⟨Real.log p.b / 2, by positivity, ν'' * θ / 2, C, hν'0, fun m j F => ⟨fun hF fs => ?_,
    fun hv hF1 => ⟨fun fs => ?_, ?_⟩⟩⟩
  · exact Lib.Series.summable_norm_smul F hν.le hF (fun s e => Jmulti p m j e (fs s))
      (fun s e => jmulti_abs_le (hLift m j) hcL hCL e (fs s))
  · refine (pullJ_norm_le (hLift m j) hcL hCL hν F hF1 hv fs).trans ?_
    rw [mul_pow, ← pow_mul]
    have : 0 ≤ K1 * Tn.toReal := by positivity
    have h2 : 0 ≤ ((p.b : ℝ)⁻¹) ^ (j * l) := by positivity
    rw [mul_comm j l] at h2 ⊢
    nlinarith
  · have hF : F.onorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF1
    set G : Form N l := F.pullJ p m j with hG
    set s0 : ℝ := (CL * ((p.b : ℝ)⁻¹) ^ j) ^ l with hs0
    set S0 : ℝ := C4 ^ (j * l) with hS0
    have hGs : ∀ fs, ‖G fs‖ ≤ s0 := fun fs => pullJ_norm_le (hLift m j) hcL hCL hν F hF1 hv fs
    have hFmono : F.onorm ν'' ≤ F.onorm ν := by
      unfold Form.onorm
      refine ENNReal.tsum_le_tsum fun es => mul_le_mul_left ?_ _
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right hν''ν (Nat.cast_nonneg _)))
    have hGo : G.onorm ν'' ≤ ENNReal.ofReal S0 := by
      refine (onorm_pullJ_le hν''0.le p m j l _ (hkw m j) F).trans ?_
      calc (ENNReal.ofReal C4 ^ j) ^ l * F.onorm ν'' ≤ (ENNReal.ofReal C4 ^ j) ^ l * 1 :=
            mul_le_mul_right (hFmono.trans hF1) _
        _ = ENNReal.ofReal S0 := by
            rw [mul_one, ← pow_mul, ← ENNReal.ofReal_pow (by linarith)]
    have hS00 : 0 ≤ S0 := by positivity
    have h1 := Lib.Poly.onorm_interp G hθ0 (by linarith) hS00 hGs hGo
    have h2 := Lib.Misc.numeric_bound hl (a := Real.log CL) (lam := Real.log p.b) (L := Real.log C4)
      hlam hθ0 hθ4 hθL j
    rw [Real.exp_log hCL, Real.exp_log (by linarith), Real.exp_log (show 0 < C4 by linarith)] at h2
    calc G.onorm (ν'' * θ / 2) ≤ ENNReal.ofReal (s0 ^ (1 - θ) * S0 ^ θ) * Tn := h1
      _ ≤ ENNReal.ofReal (K1 * Real.exp (-(Real.log p.b / 2 * j))) * Tn :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
      _ = ENNReal.ofReal (K1 * Real.exp (-(Real.log p.b / 2 * j)) * Tn.toReal) := by
          rw [ENNReal.ofReal_mul (p := K1 * Real.exp (-(Real.log p.b / 2 * j))) (q := Tn.toReal)
            (by positivity), ENNReal.ofReal_toReal hTn]
      _ ≤ ENNReal.ofReal (C * Real.exp (-(Real.log p.b / 2 * j))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.exp_pos (-(Real.log p.b / 2 * j))
          have h3 : 0 ≤ CL ^ l := by positivity
          rw [hCdef]
          nlinarith

/-- **Statement 4.17** for the construction. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Uniform.Stmt N ε K) → (_root_.YMFlow.Lift.Stmt N ε K) →
    _root_.YMFlow.Scaling.Stmt N ε K := by
  intro N ε K hU hL l hl ν hν
  obtain ⟨c0, C0, hc0, hC0, hU⟩ := hU
  obtain ⟨cL, CL, hcL, hCL, hL⟩ := hL
  exact scaling_core K.params K.three_le_b hc0 hC0 hcL hCL (fun m => (hU m).2.1) hL l hl ν hν

end YMFlow.M1.Scaling

end
