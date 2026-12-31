module

public import YMFlow.M2.Proofs.ScalingAll.Pull
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03

/-!
# l.scaling (iii): the core (generalisation of M1 `Scaling.scaling_core`)

The proof of M1 Statement 4.17 uses only the uniform decay of the single steps and the conclusions of
l.lift for the composed kernels. Here the composed kernels are any families `jm i` built from single
steps `Js i` (`jm i 0 = 1`, `jm i (j+1) = jm i j ∘ Js i j`), so that both `J_{m,j}` (finite `m`) and
`J_∞^j` are covered with the same constants.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem core3_C4 {p : BlockParams} (hb1 : 1 ≤ p.b) {ι : Type} (Js jm : ι → ℕ → Kern)
    (h0 : ∀ i, jm i 0 = Kern.idK) (hs : ∀ i j, jm i (j + 1) = (jm i j).comp (Js i j))
    {c0 C0 ν'' : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hJU : ∀ (i : ι) (n : ℕ) (e f : Link ℤ),
      |Js i n e f| ≤ C0 * Real.exp (-(c0 * (pdist e.1 (coarseZ p.b f.1) : ℝ))))
    (hν''0 : 0 < ν'') (hν''c : ν'' ≤ c0 / 2) :
    ∃ C4 : ℝ, 1 ≤ C4 ∧ ∀ (i : ι) (j : ℕ) (e : Link ℤ), Lib.Resolvent.kw ν'' (jm i j) e ≤ ENNReal.ofReal C4 ^ j := by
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
  have hkw1 : ∀ (i : ι) (n : ℕ) (g : Link ℤ), Lib.Resolvent.kw ν'' (Js i n) g ≤ ENNReal.ofReal C4 := fun i n g =>
    (kw_Jseq_le hb1 (Js i n) hν''0.le hν''c hC0.le (hJU i n) g).trans hQC4
  have hkw : ∀ (i : ι) (j : ℕ) (e : Link ℤ), Lib.Resolvent.kw ν'' (jm i j) e ≤ ENNReal.ofReal C4 ^ j :=
    fun i j e => kw_rec hν''0.le (Js i) (jm i) (h0 i) (hs i) _ (hkw1 i) j e
  exact ⟨C4, hC41, hkw⟩

theorem core3_decay {N l : ℕ} (hl : 1 ≤ l) {p : BlockParams} (hb0 : (1 : ℝ) < p.b)
    {J Km Kmj : Kern} {j : ℕ} {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    (hB : YMFlow.M2.LiftAll.BodyOf p cL CL Km Kmj J j) {ν ν'' θ C4 : ℝ} (hν : 0 < ν)
    (hν''0 : 0 < ν'') (hν''ν : ν'' ≤ ν) (hC41 : 1 ≤ C4)
    (hkw : ∀ e, Lib.Resolvent.kw ν'' J e ≤ ENNReal.ofReal C4 ^ j) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hθL : θ * Real.log C4 ≤ Real.log p.b / 4) {F : Form N l} (hv : F.VanishesOnGrad)
    (hF1 : F.onorm ν ≤ 1) :
    (formPullK J F).onorm (ν'' * θ / 2) ≤
      ENNReal.ofReal (Real.exp (l * max 0 (Real.log CL)) * Real.exp (-(Real.log p.b / 2 * j))) *
        ∑' fs : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (-((ν'' * θ / 2) * (tupleRadius fs : ℝ)))) := by
  have hlam := Real.log_pos hb0
  have hF : F.onorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF1
  set G : Form N l := formPullK J F with hG
  set s0 : ℝ := (CL * ((p.b : ℝ)⁻¹) ^ j) ^ l with hs0
  set S0 : ℝ := C4 ^ (j * l) with hS0
  have hGs : ∀ fs, ‖G fs‖ ≤ s0 := fun fs => pullJ_norm_le hB hcL hCL hν F hF1 hv fs
  have hFmono : F.onorm ν'' ≤ F.onorm ν := by
    unfold Form.onorm
    refine ENNReal.tsum_le_tsum fun es => mul_le_mul_left ?_ _
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hν''ν (Nat.cast_nonneg _)))
  have hGo : G.onorm ν'' ≤ ENNReal.ofReal S0 := by
    refine (onorm_pullJ_le hν''0.le J l _ hkw F).trans ?_
    calc (ENNReal.ofReal C4 ^ j) ^ l * F.onorm ν'' ≤ (ENNReal.ofReal C4 ^ j) ^ l * 1 :=
          mul_le_mul_right (hFmono.trans hF1) _
      _ = ENNReal.ofReal S0 := by
          rw [mul_one, ← pow_mul, ← ENNReal.ofReal_pow (by linarith)]
  have hS00 : 0 ≤ S0 := by positivity
  have h1 := Lib.Poly.onorm_interp G hθ0 (by linarith) hS00 hGs hGo
  have h2 := Lib.Misc.numeric_bound hl (a := Real.log CL) (lam := Real.log p.b) (L := Real.log C4)
    hlam hθ0 hθ4 hθL j
  rw [Real.exp_log hCL, Real.exp_log (by linarith), Real.exp_log (show 0 < C4 by linarith)] at h2
  calc G.onorm (ν'' * θ / 2) ≤ ENNReal.ofReal (s0 ^ (1 - θ) * S0 ^ θ) * _ := h1
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _

/-- The core of l.scaling (iii) for families of composed kernels. -/
theorem core3 {N : ℕ} (p : BlockParams) (hb : 3 ≤ p.b) {ι : Type} (Js jm : ι → ℕ → Kern)
    (h0 : ∀ i, jm i 0 = Kern.idK) (hs : ∀ i j, jm i (j + 1) = (jm i j).comp (Js i j))
    {c0 C0 cL CL : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0) (hcL : 0 < cL) (hCL : 0 < CL)
    (hJU : ∀ (i : ι) (n : ℕ) (e f : Link ℤ),
      |Js i n e f| ≤ C0 * Real.exp (-(c0 * (pdist e.1 (coarseZ p.b f.1) : ℝ))))
    (hLift : ∀ (i : ι) (j : ℕ), ∃ Km Kmj : Kern, YMFlow.M2.LiftAll.BodyOf p cL CL Km Kmj (jm i j) j)
    (l : ℕ) (hl : 1 ≤ l) (ν : ℝ) (hν : 0 < ν) :
    ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 < C ∧ ∀ (i : ι) (j : ℕ) (F : Form N l),
      (F.onorm ν ≠ ⊤ → ∀ fs : Fin l → Link ℤ,
        Summable fun es : Fin l → Link ℤ => ‖(∏ s, jm i j (es s) (fs s)) • F es‖) ∧
      (F.VanishesOnGrad → F.onorm ν ≤ 1 →
        (∀ fs, ‖formPullK (jm i j) F fs‖ ≤ C * ((p.b : ℝ)⁻¹) ^ (j * l)) ∧
          (formPullK (jm i j) F).onorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j)))) := by
  have hb1 : 1 ≤ p.b := by omega
  have hb0 : (1 : ℝ) < p.b := by exact_mod_cast (by omega : 1 < p.b)
  have hlam : 0 < Real.log p.b := Real.log_pos hb0
  set ν'' : ℝ := min ν (c0 / 2) with hν''
  have hν''0 : 0 < ν'' := lt_min hν (by positivity)
  have hν''ν : ν'' ≤ ν := min_le_left _ _
  have hν''c : ν'' ≤ c0 / 2 := min_le_right _ _
  obtain ⟨C4, hC41, hkw⟩ := core3_C4 hb1 Js jm h0 hs hc0 hC0 hJU hν''0 hν''c
  obtain ⟨θ, hθ0, hθ4, hθL⟩ := Lib.Misc.exists_theta hlam (Real.log_nonneg hC41)
  have hν'0 : 0 < ν'' * θ / 2 := by positivity
  have hTn := Lib.Series.tsum_tuple_exp_ne_top (l := l) hl hν'0
  set Tn : ℝ≥0∞ := ∑' fs : Fin l → Link ℤ,
    ENNReal.ofReal (Real.exp (-((ν'' * θ / 2) * (tupleRadius fs : ℝ)))) with hTn_def
  set K1 : ℝ := Real.exp (l * max 0 (Real.log CL)) with hK1
  have hK1pos : 0 < K1 := Real.exp_pos _
  set C : ℝ := CL ^ l + K1 * Tn.toReal with hCdef
  have hCpos : 0 < C := by
    have : 0 ≤ K1 * Tn.toReal := by positivity
    have : 0 < CL ^ l := by positivity
    linarith
  refine ⟨Real.log p.b / 2, ν'' * θ / 2, C, by positivity, hν'0, hCpos,
    fun i j F => ⟨fun hF fs => ?_, fun hv hF1 => ⟨fun fs => ?_, ?_⟩⟩⟩
  · obtain ⟨Km, Kmj, hB⟩ := hLift i j
    exact Lib.Series.summable_norm_smul F hν.le hF (fun s e => jm i j e (fs s))
      (fun s e => jmulti_abs_le hB hcL hCL e (fs s))
  · obtain ⟨Km, Kmj, hB⟩ := hLift i j
    refine (pullJ_norm_le hB hcL hCL hν F hF1 hv fs).trans ?_
    rw [mul_pow, ← pow_mul]
    have : 0 ≤ K1 * Tn.toReal := by positivity
    have h2 : 0 ≤ ((p.b : ℝ)⁻¹) ^ (j * l) := by positivity
    rw [mul_comm j l] at h2 ⊢
    nlinarith
  · obtain ⟨Km, Kmj, hB⟩ := hLift i j
    calc (formPullK (jm i j) F).onorm (ν'' * θ / 2)
        ≤ ENNReal.ofReal (K1 * Real.exp (-(Real.log p.b / 2 * j))) * Tn :=
          core3_decay hl hb0 hcL hCL hB hν hν''0 hν''ν hC41 (hkw i j) hθ0 hθ4 hθL hv hF1
      _ = ENNReal.ofReal (K1 * Real.exp (-(Real.log p.b / 2 * j)) * Tn.toReal) := by
          rw [ENNReal.ofReal_mul (p := K1 * Real.exp (-(Real.log p.b / 2 * j))) (q := Tn.toReal)
            (by positivity), ENNReal.ofReal_toReal hTn]
      _ ≤ ENNReal.ofReal (C * Real.exp (-(Real.log p.b / 2 * j))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.exp_pos (-(Real.log p.b / 2 * j))
          have h3 : 0 ≤ CL ^ l := by positivity
          rw [hCdef]
          nlinarith

end YMFlow.M2.Proofs.ScalingAll
