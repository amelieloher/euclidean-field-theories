module

public import YMFlow.M2.Proofs.LaplaceAsymp.Hyp4
public import YMFlow.M2.Proofs.LaplaceAsymp.FInt
public import YMFlow.Paper.Defs.Formal
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series06
import YMFlow.Lib.Torus.Torus03

/-!
# The Laplace coefficients are Gaussian moments

`∫ e^{-Y₀(emb y,B)} P_m(y) dy = e^{-P₀(B)} κ₀⁻¹ μ_m(B)`, with `μ_m` the coefficient of `s^m` of
`E[exp(-Σ_j s^j Y_j(JB + Z, B))]` (`muC`): shift `y` by the coordinates of `JB` and use `gaussExpT_eq`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory ProbabilityTheory Finset Matrix

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem exists_emb_eq {b : ℕ} {L : ℕ+} (V : Field (Torus L) (Lie N)) (hV : ∀ e, inTreeT b e → V e = 0) :
    ∃ y : EuclideanSpace ℝ (FreeT b L × LieIdx N), emb y = V := by
  refine ⟨(Lib.SUChart.coordE (FreeT b L) N).symm (fun f => V f.1), funext fun e => ?_⟩
  by_cases he : inTreeT b e
  · rw [emb_tree _ e he, hV e he]
  · rw [emb_free _ ⟨e, he⟩, MeasurableEquiv.apply_symm_apply]

theorem emb_add {b : ℕ} {L : ℕ+} (x y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    (emb (x + y) : Field (Torus L) (Lie N)) = emb x + emb y := by
  funext e
  by_cases he : inTreeT b e
  · simp [emb, he]
  · simp only [emb, he, dif_neg, not_false_eq_true, Pi.add_apply, PiLp.add_apply, add_smul,
      sum_add_distrib]

theorem polyP_congr {E E' : Type} {Y : ℕ → E → ℝ} {Y' : ℕ → E' → ℝ} {y : E} {y' : E'}
    (h : ∀ j, Y j y = Y' j y') (n m : ℕ) : Lib.Laplace.polyP Y n m y = Lib.Laplace.polyP Y' n m y' := by
  simp only [Lib.Laplace.polyP, Lib.Torus.compSum, h]

/-- **Linearity.** The Gaussian expectation of `P_m` is the moment coefficient `μ_m`. -/
theorem gauss_polyP {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (Yt : ℕ → Field (Torus L) (Lie N) → ℝ) (n m : ℕ) (hm : m ≤ n)
    (hint : ∀ v ≤ n, ∀ js : Fin v → ℕ, (∀ i, 1 ≤ js i) → ∑ i, js i ≤ n →
      Integrable (fun x => ∏ i, Yt (js i) (fieldOfCoord x)) (multivariateGaussian 0 (covMatT (N := N) Γ))) :
    gaussExpT (N := N) Γ (Lib.Laplace.polyP Yt n m) = Lib.Series.muC (gaussExpT (N := N) Γ) Yt m := by
  rw [Lib.Series.muC_eq _ _ m n hm, Fin.sum_univ_eq_sum_range (fun t => ((-1) ^ t / (t.factorial : ℝ)) *
    Lib.Series.momC (gaussExpT (N := N) Γ) Yt n m t)]
  unfold gaussExpT
  simp only [Lib.Laplace.polyP, Lib.Torus.compSum]
  have hI : ∀ v ∈ range (n + 1), ∀ js ∈ Lib.Torus.PF (Fin v) n,
      Integrable (fun x => if (∀ b, 1 ≤ js b) ∧ ∑ b, js b = m then ∏ i, Yt (js i) (fieldOfCoord x) else 0)
        (multivariateGaussian 0 (covMatT (N := N) Γ)) := fun v hv js _ => by
    split_ifs with h
    · exact hint v (Nat.lt_succ_iff.1 (mem_range.1 hv)) js h.1 (h.2.trans_le hm)
    · exact integrable_zero _ _ _
  rw [integral_finsetSum _ fun v hv => (integrable_finsetSum _ (hI v hv)).const_mul _]
  refine sum_congr rfl fun v hv => ?_
  simp only [Lib.Series.momC, Lib.Torus.compSum]
  rw [integral_const_mul, integral_finsetSum _ (hI v hv)]
  congr 1
  refine sum_congr rfl fun js _ => ?_
  split_ifs
  · rfl
  · exact integral_zero _ _

theorem muC_zero {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (Yt : ℕ → Field (Torus L) (Lie N) → ℝ) : Lib.Series.muC (gaussExpT (N := N) Γ) Yt 0 = 1 := by
  simp [Lib.Series.muC, sumCompositions, gaussExpT]

/-- **The Laplace coefficients are Gaussian moments.** -/
theorem coeff_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+)
    (hsq : ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) (W 0).kernel *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel *ᵥ
              (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) (W 0).kernel) *ᵥ B))
    {κ₀ : ℝ} (hκ : ∀ h : Field (Torus (K.fineSide Lc)) (Lie N) → ℝ, Continuous h →
      gaussExpT (N := N) (torusGamma K (W 0) Lc (K.fineSide Lc)) h =
        κ₀ * ∫ x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
          Real.exp (-(1 / 2) * qForm (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel) (emb x)) *
            h (emb x))
    (hκ0 : 0 < κ₀) (B : Field (Torus Lc) (Lie N)) (n m : ℕ) (hm : m ≤ n) :
    ∫ y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
        Real.exp (-torusYj K W G 0 (emb y) B) * Lib.Laplace.polyP (fun j y => torusYj K W G j (emb y) B) n m y =
      Real.exp (-torusPj K W G (K.fineSide Lc) 0 B) * κ₀⁻¹ *
        Lib.Series.muC (gaussExpT (N := N) (torusGamma K (W 0) Lc (K.fineSide Lc)))
          (fun j V => torusYj K W G j (torusJB K (W 0) (K.fineSide Lc) B + V) B) m := by
  set JB := torusJB K (W 0) (K.fineSide Lc) B with hJB
  set Yt : ℕ → Field (Torus (K.fineSide Lc)) (Lie N) → ℝ := fun j V => torusYj K W G j (JB + V) B
  set M := stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel
  obtain ⟨yB, hyB⟩ := exists_emb_eq (b := K.b) JB (fun e he => Lib.Gaussian.torusJB_tree K (W 0) _ B he)
  have hcY : ∀ j, Continuous (Yt j) := fun j => by
    obtain ⟨-, -, hc, -⟩ := torusYj_cont_bound K W G Lc j
    have hf : Continuous fun V : Field (Torus (K.fineSide Lc)) (Lie N) =>
        ((JB + V, B) : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) :=
      (continuous_const.add continuous_id).prodMk continuous_const
    have h := Continuous.comp (g := fun p : Field (Torus (K.fineSide Lc)) (Lie N) ×
      Field (Torus Lc) (Lie N) => torusYj K W G j p.1 p.2) hc hf
    exact h.congr fun x => rfl
  have hpt : ∀ x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
      Real.exp (-torusYj K W G 0 (emb (x + yB)) B) *
        Lib.Laplace.polyP (fun j y => torusYj K W G j (emb y) B) n m (x + yB) =
      Real.exp (-torusPj K W G (K.fineSide Lc) 0 B) *
        (Real.exp (-(1 / 2) * qForm M (emb x)) * Lib.Laplace.polyP Yt n m (emb x)) := by
    intro x
    have hA : (emb (x + yB) : Field (Torus (K.fineSide Lc)) (Lie N)) = JB + emb x := by
      rw [emb_add, hyB, add_comm]
    rw [Y0_eq K W G Lc hsq _ (fun e he => emb_tree _ e he) B, hA, add_sub_cancel_left,
      polyP_congr (Y' := Yt) (y' := emb x) (fun j => by simp only [Yt, hA]) n m]
    rw [show -((1 / 2) * qForm M (emb x) + torusPj K W G (K.fineSide Lc) 0 B) =
      -torusPj K W G (K.fineSide Lc) 0 B + -(1 / 2) * qForm M (emb x) by ring, Real.exp_add]
    ring
  have hsh := integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ
    (FreeT K.b (K.fineSide Lc) × LieIdx N)))) (fun y => Real.exp (-torusYj K W G 0 (emb y) B) *
      Lib.Laplace.polyP (fun j y => torusYj K W G j (emb y) B) n m y) yB
  rw [← hsh]
  simp only [hpt]
  rw [integral_const_mul]
  have hg := hκ (Lib.Laplace.polyP Yt n m) (Lib.Laplace.continuous_polyP (fun j _ _ => hcY j) m)
  have hI : ∫ x : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
      Real.exp (-(1 / 2) * qForm M (emb x)) * Lib.Laplace.polyP Yt n m (emb x) =
      κ₀⁻¹ * gaussExpT (N := N) (torusGamma K (W 0) Lc (K.fineSide Lc)) (Lib.Laplace.polyP Yt n m) := by
    rw [hg, ← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul]
  rw [hI, gauss_polyP _ Yt n m hm fun v hv js h1 h2 =>
    (formalIntegrable_torus K W G Lc n B v hv js h1 h2).2]
  ring

end YMFlow.M2.Proofs.LaplaceAsymp
