module

public import SigmaModel.Proofs.Drift.JetDefects.Coordinates
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Time coefficients of the pinned polynomial defects

L2238–2244 and L2424–2440: the two coefficients use exactly the five
indicated time and field orders.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftJetDefects

noncomputable section

/-- Time coefficient of a diagonal slot sum, with an arbitrary fixed scalar prefactor. -/
def defectPolynomial {s d m : ℕ} [NeZero s] (j : ℕ) (b : ℝ)
    (D : ℝ → DriftTensor d (Site s s) m) : MvPolynomial (DriftFinitePin s d) ℝ :=
  slotPolynomialWith (fun I => b * iteratedDeriv j (fun t => slotEntry (D t) I) 0)
    pinnedCoordinate

theorem defectPolynomial_degree {s d m : ℕ} [NeZero s] (j : ℕ) (b : ℝ)
    (D : ℝ → DriftTensor d (Site s s) m) :
    (defectPolynomial j b D).totalDegree ≤ m :=
  slotPolynomialWith_degree _ _ pinnedCoordinate_degree

theorem defectPolynomial_norm {s d m : ℕ} [NeZero s] (j : ℕ) (b : ℝ)
    (D : ℝ → DriftTensor d (Site s s) m) {B : ℝ} (_hB : 0 ≤ B)
    (hb : |b| ≤ 1) (hD : ∀ I, |iteratedDeriv j (fun t => slotEntry (D t) I) 0| ≤ B) :
    driftPolynomialNorm (defectPolynomial j b D) ≤
      (Fintype.card (Site s s × Fin d) : ℝ) ^ m * B := by
  apply slotPolynomialWith_norm _ _ pinnedCoordinate_norm
  intro I
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (by simpa using hD I)

theorem eval_defectPolynomial {s d m : ℕ} [NeZero s] (j : ℕ) (b : ℝ)
    (D : ℝ → DriftTensor d (Site s s) m) (z : DriftFinitePin s d → ℝ)
    (hD : ∀ I, ContDiffAt ℝ j (fun t => slotEntry (D t) I) 0) :
    (defectPolynomial j b D).eval z = b *
      iteratedDeriv j (fun t => ∑ I : Fin m → Site s s × Fin d,
        slotEntry (D t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2) 0 := by
  unfold defectPolynomial
  rw [eval_slotPolynomialWith, iteratedDeriv_fun_sum
    (fun I _ => (hD I).mul contDiffAt_const), Finset.mul_sum]
  simp_rw [pinnedCoordinate_eval]
  apply Finset.sum_congr rfl
  intro I _
  rw [show (fun t => slotEntry (D t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2) =
    (fun t => (∏ i, driftFiniteUnpin z (I i).1 (I i).2) * slotEntry (D t) I) by
      funext t; ring, iteratedDeriv_const_mul _ (hD I)]
  ring

/-- The first two time derivatives of a quadratic truncation with smooth coefficients. -/
theorem time_coefficients {f g h : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0) :
    driftFiniteCoeff 1 (fun t => f t + t * g t + t ^ 2 * h t) =
      iteratedDeriv 1 f 0 + g 0 ∧
    driftFiniteCoeff 2 (fun t => f t + t * g t + t ^ 2 * h t) =
      iteratedDeriv 2 f 0 / 2 + iteratedDeriv 1 g 0 + h 0 := by
  have hi (n : ℕ) : ContDiffAt ℝ n (fun t : ℝ => t) 0 := contDiffAt_id
  have hp (n : ℕ) : ContDiffAt ℝ n (fun t : ℝ => t ^ 2) 0 := (hi n).pow 2
  constructor
  · unfold driftFiniteCoeff
    have hf' : ContDiffAt ℝ 1 f 0 := hf.of_le (by decide)
    have hg' : ContDiffAt ℝ 1 g 0 := hg.of_le (by decide)
    have hh' : ContDiffAt ℝ 1 h 0 := hh.of_le (by decide)
    rw [iteratedDeriv_fun_add (hf'.add ((hi 1).mul hg')) ((hp 1).mul hh'),
      iteratedDeriv_fun_add hf' ((hi 1).mul hg'), iteratedDeriv_fun_mul (hi 1) hg',
      iteratedDeriv_fun_mul (hp 1) hh']
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_fun_id, iteratedDeriv_pow, Nat.descFactorial]
  · unfold driftFiniteCoeff
    rw [iteratedDeriv_fun_add (hf.add ((hi 2).mul hg)) ((hp 2).mul hh),
      iteratedDeriv_fun_add hf ((hi 2).mul hg), iteratedDeriv_fun_mul (hi 2) hg,
      iteratedDeriv_fun_mul (hp 2) hh]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_fun_id, iteratedDeriv_pow, Nat.descFactorial]
    ring

/-- A difference of finite actions whose slot paths are smooth has the stated
five time-coefficient polynomials. -/
theorem action_difference_coefficients {s d : ℕ} [NeZero s]
    (D₂ : ℝ → DriftTensor d (Site s s) 2)
    (D₄ : ℝ → DriftTensor d (Site s s) 4)
    (D₆ : ℝ → DriftTensor d (Site s s) 6)
    (h₂ : ∀ I, ContDiffAt ℝ 2 (fun t => slotEntry (D₂ t) I) 0)
    (h₄ : ∀ I, ContDiffAt ℝ 2 (fun t => slotEntry (D₄ t) I) 0)
    (h₆ : ∀ I, ContDiffAt ℝ 2 (fun t => slotEntry (D₆ t) I) 0)
    (z : DriftFinitePin s d → ℝ) (A B : ℝ → ℝ)
    (he : (fun t => A t - B t) =ᶠ[𝓝 0] fun t =>
      (∑ I : Fin 2 → Site s s × Fin d,
        slotEntry (D₂ t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2) / 2 +
      t * (∑ I : Fin 4 → Site s s × Fin d,
        slotEntry (D₄ t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2) / 24 +
      t ^ 2 * (∑ I : Fin 6 → Site s s × Fin d,
        slotEntry (D₆ t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2) / 720)
    (hA : ContDiffAt ℝ 2 A 0) (hB : ContDiffAt ℝ 2 B 0) :
    driftFiniteCoeff 1 A = driftFiniteCoeff 1 B +
      (defectPolynomial 1 (1 / 2) D₂ + defectPolynomial 0 (1 / 24) D₄).eval z ∧
    driftFiniteCoeff 2 A = driftFiniteCoeff 2 B +
      (defectPolynomial 2 (1 / 4) D₂ + defectPolynomial 1 (1 / 24) D₄ +
        defectPolynomial 0 (1 / 720) D₆).eval z := by
  let a (t : ℝ) := ∑ I : Fin 2 → Site s s × Fin d,
    slotEntry (D₂ t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2
  let b (t : ℝ) := ∑ I : Fin 4 → Site s s × Fin d,
    slotEntry (D₄ t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2
  let c (t : ℝ) := ∑ I : Fin 6 → Site s s × Fin d,
    slotEntry (D₆ t) I * ∏ i, driftFiniteUnpin z (I i).1 (I i).2
  have ha : ContDiffAt ℝ 2 a 0 :=
    ContDiffAt.sum fun I _ => (h₂ I).mul contDiffAt_const
  have hb : ContDiffAt ℝ 2 b 0 :=
    ContDiffAt.sum fun I _ => (h₄ I).mul contDiffAt_const
  have hc : ContDiffAt ℝ 2 c 0 :=
    ContDiffAt.sum fun I _ => (h₆ I).mul contDiffAt_const
  have he' : (fun t => A t - B t) =ᶠ[𝓝 0]
      fun t => (1 / 2 : ℝ) * a t + t * ((1 / 24 : ℝ) * b t) +
        t ^ 2 * ((1 / 720 : ℝ) * c t) := by
    filter_upwards [he] with t ht
    change A t - B t = a t / 2 + t * b t / 24 + t ^ 2 * c t / 720 at ht
    rw [ht]
    ring
  have h := time_coefficients ((contDiffAt_const (c := (1/2 : ℝ))).mul ha)
    ((contDiffAt_const (c := (1/24 : ℝ))).mul hb)
    ((contDiffAt_const (c := (1/720 : ℝ))).mul hc)
  have h₁ := he'.iteratedDeriv_eq 1
  have h₂' := he'.iteratedDeriv_eq 2
  simp only [iteratedDeriv_fun_sub (hA.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
    (hB.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))] at h₁
  rw [iteratedDeriv_fun_sub hA hB] at h₂'
  have h₁' := h.1
  have h₂'' := h.2
  unfold driftFiniteCoeff at h₁' h₂''
  rw [← h₁] at h₁'
  rw [← h₂'] at h₂''
  simp only [iteratedDeriv_const_mul _ ha,
    iteratedDeriv_const_mul _ (ha.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)),
    iteratedDeriv_const_mul _ (hb.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))] at h₁' h₂''
  constructor
  · rw [MvPolynomial.eval_add, eval_defectPolynomial _ _ _ _ (fun I => (h₂ I).of_le (by decide)),
      eval_defectPolynomial _ _ _ _ (fun I => (h₄ I).of_le (by decide))]
    change driftFiniteCoeff 1 A = driftFiniteCoeff 1 B +
      ((1 / 2) * iteratedDeriv 1 a 0 + (1 / 24) * iteratedDeriv 0 b 0)
    unfold driftFiniteCoeff
    norm_num [iteratedDeriv_zero] at h₁' ⊢
    linarith
  · rw [MvPolynomial.eval_add, MvPolynomial.eval_add, eval_defectPolynomial _ _ _ _ h₂,
      eval_defectPolynomial _ _ _ _ (fun I => (h₄ I).of_le (by decide)),
      eval_defectPolynomial _ _ _ _ (fun I => (h₆ I).of_le (by decide))]
    change driftFiniteCoeff 2 A = driftFiniteCoeff 2 B +
      ((1 / 4) * iteratedDeriv 2 a 0 + (1 / 24) * iteratedDeriv 1 b 0 +
      (1 / 720) * iteratedDeriv 0 c 0)
    unfold driftFiniteCoeff
    norm_num [iteratedDeriv_zero] at h₂'' ⊢
    linarith

end

end SigmaModel.DriftJetDefects
