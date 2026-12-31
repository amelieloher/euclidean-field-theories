module

public import YMFlow.M2.Proofs.ScalingAll.Kernel
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Resolvent.XU2

/-!
# Scaling, Step 2: the coefficients of `J^*F` (Statement 4.17)

By Statement 4.16 (i), (ii), `J_{m,j}(·,f) = A_f + ∇ψ_f` with `A_f` bounded by `C b^{-j}`; `F` vanishes
as soon as one argument is a gradient `∇ψ_f` (of linear growth) and the others are bounded, so
`J^*F(f_1..f_l)[X] = Σ F(e_1..e_l)[X] ∏ A_{f_s}(e_s)`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

local instance (N l : ℕ) : NormSMulClass ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :=
  Lib.Resolvent.normSMulCML N l

theorem lift_single {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ} (hB : YMFlow.M2.LiftAll.BodyOf p c C Km Kmj J j)
    (f : Link ℤ) :
    ∃ (A : Link ℤ → ℝ) (ψ : Pt ℤ → ℝ), (∀ e, J e f = A e + grad ψ e) ∧
      ∀ e, |A e| ≤ C * ((p.b : ℝ)⁻¹) ^ j := by
  obtain ⟨A, ψ, -, -, hact, -, -, hA, -⟩ := hB.1 (Finsupp.single f 1)
  refine ⟨A, ψ, fun e => ?_, fun e => ?_⟩
  · have := congrFun hact e
    have h1 : Kern.act (J) (⇑(Finsupp.single f (1 : ℝ))) e = J e f := by
      unfold Kern.act
      rw [tsum_eq_single f]
      · simp
      · intro f' hf'
        simp [Ne.symm hf']
    rw [h1] at this
    simpa using this
  · have := hA e
    simpa using this

theorem pullJ_apply {N l : ℕ} (J : Kern) (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν)
    (hF : F.onorm ν ≠ ⊤) {B : ℝ} (hB : ∀ e f, |J e f| ≤ B) (fs : Fin l → Link ℤ)
    (X : Fin l → Lie N) :
    formPullK J F fs X = ∑' es : Fin l → Link ℤ, (∏ s, J (es s) (fs s)) * F es X := by
  have hs := Lib.Series.summable_norm_smul F hν hF (fun s e => J e (fs s)) (fun s e => hB _ _)
  have hs' : Summable fun es : Fin l → Link ℤ => (∏ s, J (es s) (fs s)) • F es :=
    Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) hs
  have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Lie N) ℝ X).map_tsum hs'
  simpa [formPullK] using this

theorem jmulti_abs_le {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ} (hB : YMFlow.M2.LiftAll.BodyOf p c C Km Kmj J j)
    (hc : 0 < c) (hC : 0 < C) (e f : Link ℤ) : |J e f| ≤ C ^ j := by
  refine (hB.2 e f).trans ?_
  have h1 : Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / (p.b : ℝ) ^ j)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  have h0 : 0 ≤ C ^ j := by positivity
  calc C ^ j * _ ≤ C ^ j * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = C ^ j := mul_one _

/-- Step 2: `J^*F(f_1..f_l)[X] = Σ F(e_1..e_l)[X] ∏ A_{f_s}(e_s)` with `|A_f| ≤ C b^{-j}`. -/
theorem pullJ_eq {N l : ℕ} {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ} (hB : YMFlow.M2.LiftAll.BodyOf p c C Km Kmj J j)
    (hc : 0 < c) (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) (F : Form N l) (hF : F.onorm ν ≠ ⊤)
    (hv : F.VanishesOnGrad) (fs : Fin l → Link ℤ) :
    ∃ A : Fin l → Link ℤ → ℝ, (∀ s e, |A s e| ≤ C * ((p.b : ℝ)⁻¹) ^ j) ∧
      ∀ X : Fin l → Lie N,
        formPullK J F fs X = ∑' es : Fin l → Link ℤ, (∏ s, A s (es s)) * F es X := by
  classical
  choose A ψ hAψ hAb using fun s => lift_single hB (fs s)
  refine ⟨A, hAb, fun X => ?_⟩
  rw [pullJ_apply J F hν.le hF (jmulti_abs_le hB hc hC) fs X]
  set M : ℝ := C ^ j + C * ((p.b : ℝ)⁻¹) ^ j with hM
  have hb0 : 0 ≤ ((p.b : ℝ)⁻¹) ^ j := by positivity
  have hC0 : 0 ≤ C ^ j := by positivity
  have hg : ∀ s e, |grad (ψ s) e| ≤ M := by
    intro s e
    have h1 := hAψ s e
    have h2 : grad (ψ s) e = J e (fs s) - A s e := by linarith
    rw [h2]
    calc |J e (fs s) - A s e| ≤ |J e (fs s)| + |A s e| := abs_sub _ _
      _ ≤ C ^ j + C * ((p.b : ℝ)⁻¹) ^ j := add_le_add (jmulti_abs_le hB hc hC _ _) (hAb s e)
  have hA : ∀ s e, |A s e| ≤ M := fun s e =>
    (hAb s e).trans (by rw [hM]; linarith)
  let u : Finset (Fin l) → Fin l → Link ℤ → ℝ := fun S t e =>
    if t ∈ S then grad (ψ t) e else A t e
  have hu : ∀ S t e, |u S t e| ≤ M := fun S t e => by
    simp only [u]; split_ifs
    · exact hg t e
    · exact hA t e
  have hprod : ∀ es : Fin l → Link ℤ, ∏ s, J (es s) (fs s) =
      ∑ S ∈ Finset.univ.powerset, ∏ t, u S t (es t) := by
    intro es
    have : ∏ s, J (es s) (fs s) = ∏ s, (grad (ψ s) (es s) + A s (es s)) :=
      Finset.prod_congr rfl fun s _ => by rw [hAψ s (es s), add_comm]
    rw [this, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [u]
    rw [Finset.prod_ite]
    congr 1
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  simp_rw [hprod, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun S _ => Lib.Series.summable_term F hν.le hF (u S) (hu S) X]
  rw [Finset.sum_eq_single ∅]
  · simp [u]
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    refine Lib.Taylor.vanish F hν hF hv i (ψ i) (u S) (hu S) ?_ X
    funext e
    simp [u, hi]
  · intro h
    exact absurd (Finset.mem_powerset.2 (Finset.empty_subset _)) h

/-- Step 2: the sup bound `|J^*F(f_1..f_l)| ≤ (C b^{-j})^l`. -/
theorem pullJ_norm_le {N l : ℕ} {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ} (hB : YMFlow.M2.LiftAll.BodyOf p c C Km Kmj J j)
    (hc : 0 < c) (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) (F : Form N l) (hF1 : F.onorm ν ≤ 1)
    (hv : F.VanishesOnGrad) (fs : Fin l → Link ℤ) :
    ‖formPullK J F fs‖ ≤ (C * ((p.b : ℝ)⁻¹) ^ j) ^ l := by
  have hF : F.onorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF1
  obtain ⟨A, hAb, hAeq⟩ := pullJ_eq hB hc hC hν F hF hv fs
  exact Lib.Resolvent.norm_le_pow_of_tsum hν.le F hF1 (by positivity) hAb _ hAeq

end YMFlow.M2.Proofs.ScalingAll

end
