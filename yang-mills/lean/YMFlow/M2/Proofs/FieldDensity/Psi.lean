module

public import YMFlow.M2.Proofs.FieldDensity.Log
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor01

/-!
# The local coordinate `ψ(b, x) = log(exp(b + x) exp(-b))` (x.fielddensity, helper)

`ψ` is `C^∞` at `(0, 0)`, `ψ(b, 0) = 0`, `exp ψ(b, x) · exp b = exp(b + x)` for `b`, `x` small, and for every
order `j` the derivatives `D^i_x ψ(b, ·)(0)`, `i ≤ j`, are bounded uniformly for `b` small (continuity of
`D^iψ` at `(0, 0)`). This replaces the bounds of M1's `Calc.ExpBoundsStmt` (a hypothesis there), which are
needed here only near the flat field.
-/

public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.FieldDensity

variable {N : ℕ}

/-- `ψ(b, x) = log(exp(b + x) exp(-b))`. -/
@[expose] noncomputable def psiL (N : ℕ) (p : Lie N × Lie N) : Lie N :=
  logL N (((expSU (p.1 + p.2) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
    ((expSU (-p.1) : SU N) : Matrix (Fin N) (Fin N) ℂ))

theorem psiL_zero_right (b : Lie N) : psiL N (b, 0) = 0 := by
  have h : ((expSU (b + 0) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      ((expSU (-b) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [add_zero]
    have := congrArg (fun V : SU N => (V : Matrix (Fin N) (Fin N) ℂ)) (Lib.SUChart.expSU_mul_neg b)
    simpa using this
  simp only [psiL]
  rw [h, logL_one]

theorem psiL_mat_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : Lie N × Lie N => ((expSU (p.1 + p.2) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      ((expSU (-p.1) : SU N) : Matrix (Fin N) (Fin N) ℂ)) :=
  (Lib.SUChart.contDiff_expSU_mat (contDiff_fst.add contDiff_snd)).mul (Lib.SUChart.contDiff_expSU_mat contDiff_fst.neg)

theorem psiL_mat_zero : ((expSU ((0 : Lie N × Lie N).1 + (0 : Lie N × Lie N).2) : SU N) :
    Matrix (Fin N) (Fin N) ℂ) * ((expSU (-(0 : Lie N × Lie N).1) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  have := congrArg (fun V : SU N => (V : Matrix (Fin N) (Fin N) ℂ)) (Lib.SUChart.expSU_mul_neg (0 : Lie N))
  simpa using this

theorem psiL_smooth : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psiL N) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logL N)
      (((expSU ((0 : Lie N × Lie N).1 + (0 : Lie N × Lie N).2) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU (-(0 : Lie N × Lie N).1) : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [psiL_mat_zero]
    exact logL_smooth
  exact h1.comp (0 : Lie N × Lie N) psiL_mat_contDiff.contDiffAt

/-- `exp ψ(b, x) · exp b = exp(b + x)` for `|b|, |x| < δ`. -/
theorem psiL_exp : ∃ δ : ℝ, 0 < δ ∧ ∀ b x : Lie N, ‖b‖ < δ → ‖x‖ < δ →
    expSU (psiL N (b, x)) * expSU b = expSU (b + x) := by
  have hc : ContinuousAt (fun p : Lie N × Lie N =>
      ((expSU (p.1 + p.2) * expSU (-p.1) : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
    psiL_mat_contDiff.continuous.continuousAt
  have h1 : (fun p : Lie N × Lie N => expSU (p.1 + p.2) * expSU (-p.1)) 0 = 1 := by
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, neg_zero, Lib.SUChart.expSU_zero', mul_one]
  have hev := expSU_logL hc h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun b x hb hx => ?_⟩
  have hd : dist (b, x) (0 : Lie N × Lie N) < δ := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt hb hx
  have h := hball hd
  have h2 : expSU (psiL N (b, x)) = expSU (b + x) * expSU (-b) := h
  rw [h2, mul_assoc, Lib.SUChart.expSU_neg, inv_mul_cancel, mul_one]

theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℝ (Lie N) (Lie N)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp [Prod.norm_def]

/-- Uniform bounds of the derivatives of `x ↦ ψ(b, x)` at `0` for `b` small, up to the order `j`. -/
theorem psiL_bound (j : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Lie N, ‖b‖ < δ →
    ContDiffAt ℝ j (fun x => psiL N (b, x)) 0 ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun x => psiL N (b, x)) 0‖ ≤ C := by
  have hF : ContDiffAt ℝ j (psiL N) 0 := psiL_smooth.of_le (by exact_mod_cast le_top)
  have hev : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), ContDiffAt ℝ j (psiL N) p := hF.eventually (by simp)
  set M : Fin (j + 1) → ℝ := fun i => ‖iteratedFDeriv ℝ i (psiL N) 0‖ + 1
  have hbd : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), ∀ i : Fin (j + 1),
      ‖iteratedFDeriv ℝ i (psiL N) p‖ < M i := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc := hF.continuousAt_iteratedFDeriv (k := i) (by exact_mod_cast Nat.lt_succ_iff.mp i.2)
    exact (continuous_norm.continuousAt.comp hc).eventually_lt continuousAt_const (by simp [M])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hbd)
  refine ⟨δ, hδ, 1 + ∑ i, M i, ?_, fun b hb => ?_⟩
  · have : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hd : dist ((b, 0) : Lie N × Lie N) 0 < δ := by
    rw [dist_zero_right, Prod.norm_def, norm_zero]
    exact max_lt hb hδ
  obtain ⟨hcd, hM⟩ := hball hd
  set L := ContinuousLinearMap.inr ℝ (Lie N) (Lie N)
  set F' : Lie N × Lie N → Lie N := fun y => psiL N ((b, 0) + y)
  have hg : (fun x => psiL N (b, x)) = F' ∘ L := by
    funext x
    simp [F', L]
  have hF' : ContDiffAt ℝ j F' (L 0) := by
    have h0 : (b, (0 : Lie N)) + L 0 = (b, 0) := by simp [L]
    have hcd' : ContDiffAt ℝ j (psiL N) ((b, (0 : Lie N)) + L 0) := by rw [h0]; exact hcd
    have ha : ContDiffAt ℝ j (fun y : Lie N × Lie N => (b, (0 : Lie N)) + y) (L 0) :=
      contDiffAt_const.add contDiffAt_id
    exact hcd'.comp (L 0) ha
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hg]
    exact hF'.comp 0 L.contDiff.contDiffAt
  rw [hg, Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt L hF' hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin i, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
    (fun _ _ => norm_inr_le_one)
  have hD : iteratedFDeriv ℝ i F' (L 0) = iteratedFDeriv ℝ i (psiL N) (b, 0) := by
    rw [iteratedFDeriv_comp_add_left (f := psiL N)]
    simp [L]
  rw [hD]
  have h1 : ‖iteratedFDeriv ℝ i (psiL N) (b, 0)‖ ≤ M ⟨i, Nat.lt_succ_of_le hi⟩ :=
    (hM ⟨i, Nat.lt_succ_of_le hi⟩).le
  have h2 : M ⟨i, Nat.lt_succ_of_le hi⟩ ≤ ∑ i, M i :=
    Finset.single_le_sum (f := M) (fun i _ => by positivity) (Finset.mem_univ _)
  calc ‖iteratedFDeriv ℝ i (psiL N) (b, 0)‖ * ∏ _i : Fin i, ‖L‖
      ≤ ‖iteratedFDeriv ℝ i (psiL N) (b, 0)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ 1 + ∑ i, M i := by linarith

end YMFlow.M2.Proofs.FieldDensity
